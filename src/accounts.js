// ゲーム共通のアカウント：作成、ログイン、Googleログイン、記録の同期、削除
// どのゲームでも同じこのファイルと、同じデータベースを使う。記録はゲームごとに分かれる。つなげ方は「アカウントの使いまわし方.md」
// 保存するのは、ID、パスワードを変換した値、Googleの利用者番号、ゲームの記録だけ。メールアドレスや本名は受け取らない。
import { friendCode, friendDo, friendList, friendPoll, friendWipe } from "./friends.js";
const DAY = 86400000, LIFE = 180 * DAY, SID = "__Host-account", GID = "__Host-account-g";
const enc = new TextEncoder();
const hex = b => [...new Uint8Array(b)].map(v => v.toString(16).padStart(2, "0")).join("");
const rand = n => hex(crypto.getRandomValues(new Uint8Array(n)));
const sha = async s => hex(await crypto.subtle.digest("SHA-256", enc.encode(s)));
const same = (a, b) => { if (typeof a !== "string" || typeof b !== "string" || a.length !== b.length) return false; let d = 0; for (let i = 0; i < a.length; i++) d |= a.charCodeAt(i) ^ b.charCodeAt(i); return d === 0; };
const cookie = (k, v, sec) => `${k}=${v}; Path=/; Max-Age=${sec}; HttpOnly; Secure; SameSite=Lax`;
const readCookie = (rq, k) => (rq.headers.get("Cookie") || "").split(/;\s*/).find(c => c.startsWith(k + "="))?.slice(k.length + 1) || "";
function reply(o, status = 200, cookies = []) {
  const h = new Headers({ "content-type": "application/json", "cache-control": "no-store" });
  for (const c of cookies) h.append("Set-Cookie", c);
  return new Response(JSON.stringify(o), { status, headers: h });
}
const bad = (error, status = 400, more) => reply({ error, ...more }, status);

// 端末では、IDとパスワードから時間のかかる計算（PBKDF2 60万回）で64けたの鍵を作って送る。ここではそれをさらに変換して保存する
const isLogin = s => typeof s === "string" && /^[a-z0-9_]{4,20}$/.test(s), isKey = s => typeof s === "string" && /^[0-9a-f]{64}$/.test(s);
const lockUp = (salt, key) => sha(salt + ":" + key);
const LETTERS = "ABCDEFGHJKMNPQRSTUVWXYZ23456789"; // 見分けにくい文字は使わない
function newCode() { let s = ""; while (s.length < 20) for (const v of crypto.getRandomValues(new Uint8Array(32))) if (v < 248 && s.length < 20) s += LETTERS[v % 31]; return s; }
const tidy = s => String(s || "").toUpperCase().replace(/[^A-Z0-9]/g, "");

async function session(db, user) {
  const id = rand(32), now = Date.now();
  await db.batch([db.prepare("DELETE FROM sessions WHERE exp<?").bind(now), db.prepare("INSERT INTO sessions(hash,user,exp) VALUES(?,?,?)").bind(await sha(id), user, now + LIFE)]);
  return cookie(SID, id, LIFE / 1000);
}
async function whoIs(rq, db) {
  const id = readCookie(rq, SID); if (!/^[0-9a-f]{64}$/.test(id)) return null;
  const hash = await sha(id), u = await db.prepare("SELECT u.id,u.login,u.salt,u.hash,u.google,s.exp FROM sessions s JOIN users u ON u.id=s.user WHERE s.hash=? AND s.exp>?").bind(hash, Date.now()).first();
  return u && { ...u, sid: id, sess: hash };
}
const face = u => ({ id: u.id, login: u.login || "", google: !!u.google });

function rows(db, user, game, d) { // ランキングに載せる値
  const e = game.entries(d);
  return Object.entries(e.vals).map(([b, v]) => db.prepare("INSERT INTO scores(user,game,board,val,name,title) SELECT user,game,?,?,?,? FROM saves WHERE user=? AND game=? AND pub=1 ON CONFLICT(user,game,board) DO UPDATE SET val=excluded.val,name=excluded.name,title=excluded.title").bind(b, v, e.name, e.title, user, game.id));
}
async function sync(db, user, game, mine) {
  for (let i = 0; i < 4; i++) {
    const row = await db.prepare("SELECT ver,data,pub FROM saves WHERE user=? AND game=?").bind(user, game.id).first(), old = row ? JSON.parse(row.data) : game.clean(null), next = game.merge(old, mine), text = JSON.stringify(next);
    if (text.length > 900000) return null;
    if (row && text === row.data) return next;
    const r = row ? await db.prepare("UPDATE saves SET ver=ver+1,data=? WHERE user=? AND game=? AND ver=?").bind(text, user, game.id, row.ver).run()
      : await db.prepare("INSERT INTO saves(user,game,ver,data) SELECT id,?,1,? FROM users WHERE id=? ON CONFLICT DO NOTHING").bind(game.id, text, user).run();
    if (r.meta.changes) { const l = row?.pub && game.entries ? rows(db, user, game, next) : []; if (l.length) await db.batch(l); return next; } // ほかの端末と同時に保存したときは、読み直してもう一度合わせる
  }
  return null;
}

/* Google：受け取った証明書が、本物で、このゲームあてで、この端末が始めたログインのものかを確かめる */
let certs = { at: 0, keys: [] };
async function googleKey(kid) {
  if (Date.now() - certs.at > 3600000 || (!certs.keys.some(k => k.kid === kid) && Date.now() - certs.at > 60000)) {
    const r = await fetch("https://www.googleapis.com/oauth2/v3/certs"); if (!r.ok) throw Error("certs"); certs = { at: Date.now(), keys: (await r.json()).keys };
  }
  return certs.keys.find(k => k.kid === kid);
}
const b64 = s => Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/")), c => c.charCodeAt(0));
export async function googleSub(token, clientId, nonce) {
  try {
    const p = String(token).split("."); if (p.length !== 3 || token.length > 6000) return null;
    const dec = new TextDecoder(), h = JSON.parse(dec.decode(b64(p[0]))), c = JSON.parse(dec.decode(b64(p[1]))), now = Date.now() / 1000;
    if (h.alg !== "RS256") return null;
    const jwk = await googleKey(h.kid); if (!jwk) return null;
    const key = await crypto.subtle.importKey("jwk", { kty: jwk.kty, n: jwk.n, e: jwk.e }, { name: "RSASSA-PKCS1-v1_5", hash: "SHA-256" }, false, ["verify"]);
    if (!await crypto.subtle.verify("RSASSA-PKCS1-v1_5", key, b64(p[2]), enc.encode(p[0] + "." + p[1]))) return null;
    if (!["https://accounts.google.com", "accounts.google.com"].includes(c.iss) || c.aud !== clientId || !(c.exp > now - 30) || !(c.iat < now + 300) || !same(c.nonce, nonce)) return null;
    return typeof c.sub === "string" && /^\d{1,64}$/.test(c.sub) ? c.sub : null;
  } catch { return null; }
}

export const userOf = async (rq, db) => (await whoIs(rq, db))?.id ?? "";
/* 3位以内の人の「順位-ランキング」（例 1-10000）。いくつもあれば順位の良いほう、同じ順位なら game.boards で後ろのほう */
export async function topOf(db, users, game) {
  const l = (await db.prepare(`SELECT s.user, s.board, 1+(SELECT COUNT(*) FROM (SELECT 1 FROM scores t WHERE t.game=s.game AND t.board=s.board AND t.val<s.val LIMIT 3)) place FROM scores s WHERE s.game=? AND s.user IN (${users.map(() => "?").join()})`).bind(game.id, ...users).all()).results;
  const at = r => game.boards.indexOf(r.board), o = new Map();
  for (const r of l) { const b = o.get(r.user); if (r.place <= 3 && at(r) >= 0 && (!b || r.place < b.place || r.place === b.place && at(r) > at(b))) o.set(r.user, r); }
  return new Map([...o].map(([u, r]) => [u, r.place + "-" + r.board]));
}
export const isAccount = path => /^\/api\/(me|signup|login|reset|logout|sync|delete|rank|join|friends|friend|poll|google\/(start|finish))$/.test(path);
// game = { id: ゲームの名前, clean: 受け取った記録を確かめる関数, merge: 2つの記録を合わせる関数 }
// あれば使うもの：nick（記録から、フレンドに見せる名前を取り出す）、trim（返す量を減らす）、boards と entries（ランキング。値は小さいほうが上）
export async function account(rq, env, url, game) {
  const db = env.DB, path = url.pathname.slice(5), clientId = env.GOOGLE_CLIENT_ID || "";
  if (!db) return bad("off", 503);
  const limit = async (kind) => env.AUTH_LIMIT ? (await env.AUTH_LIMIT.limit({ key: kind + ":" + (rq.headers.get("CF-Connecting-IP") || "") })).success : true; // IPアドレスは数えるだけで、保存しない

  if (rq.method === "GET") {
    if (path === "me") {
      const u = await whoIs(rq, db); if (!u) return reply({ user: null, google: !!clientId });
      const more = []; if (u.exp - Date.now() < LIFE / 2) { await db.prepare("UPDATE sessions SET exp=? WHERE hash=?").bind(Date.now() + LIFE, u.sess).run(); more.push(cookie(SID, u.sid, LIFE / 1000)); }
      return reply({ user: face(u), google: !!clientId }, 200, more);
    }
    if (path === "friends" || path === "poll") { const u = await whoIs(rq, db); return u ? reply(path === "poll" ? await friendPoll(db, u.id, game.id) : await friendList(db, u.id)) : bad("login", 401); }
    if (path === "rank" && game.boards) {
      const b = url.searchParams.get("b"); if (!game.boards.includes(b)) return bad("form");
      const l = (await db.prepare("SELECT user,val,name,title FROM scores WHERE game=? AND board=? ORDER BY val LIMIT 10").bind(game.id, b).all()).results, u = await whoIs(rq, db); let me = null;
      const place = i => l.findIndex(r => r.val === l[i].val) + 1;
      if (u) {
        const j = await db.prepare("SELECT v.pub,s.val FROM saves v LEFT JOIN scores s ON s.user=v.user AND s.game=v.game AND s.board=? WHERE v.user=? AND v.game=?").bind(b, u.id, game.id).first(), i = l.findIndex(r => r.user === u.id);
        me = { in: !!j?.pub, val: j?.val ?? null, place: i >= 0 ? place(i) : j?.val ? 1 + (await db.prepare("SELECT COUNT(*) n FROM scores WHERE game=? AND board=? AND val<?").bind(game.id, b, j.val).first()).n : 0 };
      }
      return reply({ list: l.map((r, i) => ({ place: place(i), val: r.val, name: r.name, title: r.title, me: r.user === u?.id })), me });
    }
    if (path === "google/start" && clientId) {
      const secret = rand(32), q = new URLSearchParams({ client_id: clientId, redirect_uri: url.origin + "/", response_type: "id_token", scope: "openid", state: await sha("state:" + secret), nonce: await sha("nonce:" + secret), prompt: "select_account" });
      return new Response(null, { status: 302, headers: { Location: "https://accounts.google.com/o/oauth2/v2/auth?" + q, "cache-control": "no-store", "Set-Cookie": cookie(GID, secret + (url.searchParams.has("link") ? "l" : ""), 900) } });
    }
    return bad("not found", 404);
  }
  if (rq.method !== "POST") return bad("not found", 404);
  if (!rq.headers.get("Origin") || !(rq.headers.get("Content-Type") || "").startsWith("application/json")) return bad("origin", 403);
  const text = await rq.text(); if (text.length > 1000000) return bad("big", 413);
  let q; try { q = JSON.parse(text); } catch { return bad("form"); } if (!q || typeof q !== "object") return bad("form");

  if (path === "signup") {
    if (!isLogin(q.login) || !isKey(q.key)) return bad("form");
    if (!await limit("new")) return bad("slow", 429);
    const id = rand(16), salt = rand(16), code = newCode();
    const r = await db.prepare("INSERT INTO users(id,login,salt,hash,rec) VALUES(?,?,?,?,?) ON CONFLICT DO NOTHING").bind(id, q.login, salt, await lockUp(salt, q.key), await lockUp(salt, code)).run();
    if (!r.meta.changes) return bad("taken", 409);
    return reply({ user: { id, login: q.login, google: false }, code }, 200, [await session(db, id)]);
  }
  if (path === "login" || path === "reset") {
    const reset = path === "reset"; if (!isLogin(q.login) || !isKey(q.key)) return bad("wrong", 401);
    if (!await limit("in")) return bad("slow", 429);
    const u = await db.prepare("SELECT id,login,salt,hash,rec,google,fails,wait FROM users WHERE login=?").bind(q.login).first(), now = Date.now();
    if (u && u.wait > now) return bad("slow", 429);
    const h = await lockUp(u ? u.salt : "none", reset ? tidy(q.code) : q.key);
    if (!u || !same(h, reset ? u.rec : u.hash)) {
      if (u) await db.prepare("UPDATE users SET fails=fails+1,wait=CASE WHEN fails>=9 THEN ? ELSE 0 END WHERE id=?").bind(now + 60000, u.id).run(); // 10回まちがえたら、1回ごとに1分待つ
      return bad(reset ? "code" : "wrong", 401);
    }
    if (!reset) { if (u.fails) await db.prepare("UPDATE users SET fails=0,wait=0 WHERE id=?").bind(u.id).run(); return reply({ user: face(u) }, 200, [await session(db, u.id)]); }
    const salt = rand(16), code = newCode(), hash = await lockUp(salt, q.key);
    const r = await db.prepare("UPDATE users SET salt=?,hash=?,rec=?,fails=0,wait=0 WHERE id=? AND rec=?").bind(salt, hash, await lockUp(salt, code), u.id, u.rec).run(); if (!r.meta.changes) return bad("code", 401);
    await db.prepare("DELETE FROM sessions WHERE user=?").bind(u.id).run(); // ほかの端末のログインはすべて切る
    return reply({ user: face(u), code }, 200, [await session(db, u.id)]);
  }
  if (path === "google/finish") {
    const raw = readCookie(rq, GID), link = raw.endsWith("l"), secret = link ? raw.slice(0, -1) : raw, clear = cookie(GID, "", 0);
    if (!clientId || !/^[0-9a-f]{64}$/.test(secret) || !same(q.state, await sha("state:" + secret))) return reply({ error: "google" }, 401, [clear]);
    const sub = await googleSub(q.token, clientId, await sha("nonce:" + secret)); if (!sub) return reply({ error: "google" }, 401, [clear]);
    let u = await db.prepare("SELECT id,login,google FROM users WHERE google=?").bind(sub).first();
    if (link) {
      const me = await whoIs(rq, db); if (!me) return reply({ error: "login" }, 401, [clear]);
      if (u ? u.id !== me.id : me.google) return reply({ error: "linked" }, 409, [clear]);
      if (!u) await db.prepare("UPDATE users SET google=? WHERE id=? AND google IS NULL").bind(sub, me.id).run();
      return reply({ user: { ...face(me), google: true }, linked: true }, 200, [clear]);
    }
    if (!u) {
      await db.prepare("INSERT INTO users(id,google) VALUES(?,?) ON CONFLICT DO NOTHING").bind(rand(16), sub).run();
      u = await db.prepare("SELECT id,login,google FROM users WHERE google=?").bind(sub).first();
    }
    return reply({ user: face(u) }, 200, [clear, await session(db, u.id)]);
  }

  // ここから先は、ログインしている人だけ
  const u = await whoIs(rq, db); if (!u) return bad("login", 401);
  if (path === "logout") { await db.prepare("DELETE FROM sessions WHERE hash=?").bind(u.sess).run(); return reply({ ok: 1 }, 200, [cookie(SID, "", 0)]); }
  if (path === "sync") { if (q.id !== u.id) return bad("login", 401); const d = await sync(db, u.id, game, game.clean(q.data)), n = d && game.nick?.(d); if (n) await db.prepare("UPDATE users SET name=? WHERE id=? AND name<>?").bind(n, u.id, n).run(); return d ? reply(game.trim ? game.trim(d, q.have) : { data: d }) : bad("busy", 503); }
  if (path === "friend") { // フレンドコードの相手に、申請、承認、断る、外す
    if (q.do === "ask" && env.AUTH_LIMIT && !(await env.AUTH_LIMIT.limit({ key: "friend:" + u.id })).success) return bad("slow", 429);
    const o = await friendCode(db, q.code); if (!o) return bad("nocode", 404);
    return reply({ s: (await friendDo(db, u.id, o, q.do)).s });
  }
  if (path === "join" && game.boards) { // ランキングへの参加と、取りやめ
    if (q.on !== true) { await db.batch([db.prepare("UPDATE saves SET pub=0 WHERE user=? AND game=?").bind(u.id, game.id), db.prepare("DELETE FROM scores WHERE user=? AND game=?").bind(u.id, game.id)]); return reply({ in: false }); }
    const r = await db.prepare("UPDATE saves SET pub=1 WHERE user=? AND game=? RETURNING data").bind(u.id, game.id).first(); if (!r) return bad("busy", 503);
    const l = rows(db, u.id, game, game.merge(game.clean(null), JSON.parse(r.data))); if (l.length) await db.batch(l); return reply({ in: true });
  }
  if (path === "delete") {
    if (u.hash) { if (!await limit("in")) return bad("slow", 429); if (!isKey(q.key) || !same(await lockUp(u.salt, q.key), u.hash)) return bad("wrong", 401); }
    await db.batch(["DELETE FROM scores WHERE user=?", "DELETE FROM saves WHERE user=?", "DELETE FROM sessions WHERE user=?", "DELETE FROM users WHERE id=?"].map(s => db.prepare(s).bind(u.id)).concat(friendWipe(db, u.id)));
    return reply({ ok: 1 }, 200, [cookie(SID, "", 0)]);
  }
  return bad("not found", 404);
}
