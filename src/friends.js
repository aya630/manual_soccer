// ゲーム共通のフレンド：申請、承認、断る、外す、部屋への招待。accounts.js と部屋（room.js）の両方から使う
// 相手の本当の番号は外に出さず、画面とのやりとりにはフレンドコード（8けた）を使う
const DAY = 86400000, MAX = 100; // 1人のフレンドと申請の合計の上限
const QUIET = 30 * DAY; // 断られた人からの申請を、相手に知らせない期間
const ONLINE = 100000;  // 最後の確認からこの時間（ミリ秒）までは、オンラインと見なす
const INVITE = 300000;  // 招待が有効な時間
const pair = (x, y) => x < y ? [x, y] : [y, x];

/* what：ask 申請、yes 承認、no 断る、drop 外す。返す s は、me から見た今の関係（friend、sent、none）か、できなかった理由（self、full、gone）。
   fresh が true のときだけ、相手に知らせてよい */
export async function friendDo(db, me, other, what) {
  if (me === other) return { s: "self" };
  const [a, b] = pair(me, other), now = Date.now();
  const run = async (q, ...v) => (await db.prepare(q).bind(...v).run()).meta.changes > 0;
  if (what === "yes") return await run("UPDATE friends SET state=1,at=? WHERE a=? AND b=? AND state=0 AND who=?", now, a, b, other) ? { s: "friend", fresh: true } : { s: "gone" };
  if (what === "no") { await run("UPDATE friends SET state=2,who=?,at=? WHERE a=? AND b=? AND state=0 AND who=?", me, now, a, b, other); return { s: "none" }; }
  if (what === "drop") { await run("DELETE FROM friends WHERE a=? AND b=? AND state=1", a, b); return { s: "none" }; }
  if (what !== "ask") return { s: "gone" };
  const r = await db.prepare("SELECT state,who,at FROM friends WHERE a=? AND b=?").bind(a, b).first();
  if (r?.state === 1) return { s: "friend" };
  if (r?.state === 0) return r.who === me ? { s: "sent" } : friendDo(db, me, other, "yes"); // おたがいに申請したら、そのままフレンド
  if (r && r.who !== me && now - r.at < QUIET) return { s: "sent" };
  for (const u of [me, other]) if ((await db.prepare("SELECT COUNT(*) n FROM friends WHERE (a=?1 OR b=?1) AND state<2").bind(u).first()).n >= MAX) return { s: "full" };
  const ok = r ? await run("UPDATE friends SET state=0,who=?,at=? WHERE a=? AND b=? AND state=2", me, now, a, b)
    : await run("INSERT INTO friends(a,b,state,who,at) SELECT ?,?,0,?,? WHERE EXISTS(SELECT 1 FROM users WHERE id=?) ON CONFLICT DO NOTHING", a, b, me, now, other);
  return ok ? { s: "sent", fresh: true } : { s: "sent" };
}
export async function friendCode(db, code) { // コードの持ち主
  const c = String(code || "").normalize("NFKC").toUpperCase().replace(/[^0-9A-Z]/g, ""); if (!/^[0-9A-F]{8}$/.test(c)) return "";
  return (await db.prepare("SELECT id FROM users WHERE code=?").bind(c).first())?.id || "";
}
export async function friendList(db, me) {
  await db.prepare("UPDATE users SET code=upper(hex(randomblob(4))) WHERE code IS NULL").run(); // まだコードのない人に付ける
  const now = Date.now(); await db.prepare("DELETE FROM played WHERE (a=?1 OR b=?1) AND at<?2").bind(me, now - 30 * DAY).run();
  const all = async (q, ...v) => (await db.prepare(q).bind(...v).all()).results;
  const my = await db.prepare("SELECT code,name FROM users WHERE id=?").bind(me).first();
  const l = await all("SELECT f.state,f.who,f.at,u.code,u.name,u.seen FROM friends f JOIN users u ON u.id=CASE WHEN f.a=?1 THEN f.b ELSE f.a END WHERE f.a=?1 OR f.b=?1 ORDER BY f.at DESC", me);
  const p = await all("SELECT u.code,u.name FROM played p JOIN users u ON u.id=CASE WHEN p.a=?1 THEN p.b ELSE p.a END WHERE p.a=?1 OR p.b=?1 ORDER BY p.at DESC LIMIT 30", me);
  const face = r => ({ code: r.code, name: r.name || "ゲスト" }), mine = r => r.who === me;
  const list = l.filter(r => r.state === 1), got = l.filter(r => r.state === 0 && !mine(r));
  const sent = l.filter(r => r.state === 0 && mine(r) || r.state === 2 && !mine(r) && now - r.at < QUIET); // 断られたことは、送った人には知らせない
  const seen = new Set([...sent, ...list, ...got].map(r => r.code));
  return { code: my.code, name: my.name, list: list.map(r => ({ ...face(r), on: now - r.seen < ONLINE })).sort((x, y) => y.on - x.on || x.name.localeCompare(y.name, "ja")), got: got.map(face), sent: sent.map(face), recent: p.filter(r => !seen.has(r.code)).map(face) };
}
/* ときどき呼ぶ確認：届いた申請の数と、部屋への招待。オンラインの印も付ける */
export async function friendPoll(db, me, game) {
  const now = Date.now(); await db.prepare("UPDATE users SET seen=?1 WHERE id=?2 AND seen<?1-60000").bind(now, me).run();
  const asks = (await db.prepare("SELECT COUNT(*) n FROM friends WHERE (a=?1 OR b=?1) AND state=0 AND who<>?1").bind(me).first()).n;
  const inv = (await db.prepare("SELECT room,name,at FROM invites WHERE user=? AND game=? AND at>? ORDER BY at DESC LIMIT 5").bind(me, game, now - INVITE).all()).results;
  return { asks, inv };
}
/* 部屋への招待。フレンドにだけ送れる。here は、もう部屋にいる人 */
export async function friendInvite(db, me, code, game, room, name, here) {
  const o = await friendCode(db, code); if (!o) return "gone"; if (here.includes(o)) return "here";
  const [a, b] = pair(me, o), now = Date.now(); if (!await db.prepare("SELECT 1 x FROM friends WHERE a=? AND b=? AND state=1").bind(a, b).first()) return "gone";
  await db.batch([db.prepare("DELETE FROM invites WHERE host=? AND at<?").bind(me, now - INVITE), db.prepare("INSERT INTO invites(user,host,game,room,name,at) VALUES(?,?,?,?,?,?) ON CONFLICT(user,host) DO UPDATE SET game=excluded.game,room=excluded.room,name=excluded.name,at=excluded.at").bind(o, me, game, room, name, now)]);
  return "ok";
}
/* その人たちの間の関係。[{a, b, s, code}]：a から見た b（friend、sent、got）。code はフレンドのときだけ */
export async function friendRels(db, users) {
  const m = users.map(() => "?").join(), l = (await db.prepare(`SELECT a,b,state,who,at,(SELECT code FROM users WHERE id=a) ca,(SELECT code FROM users WHERE id=b) cb FROM friends WHERE a IN (${m}) AND b IN (${m})`).bind(...users, ...users).all()).results, o = [];
  for (const r of l) for (const [x, y] of [[r.a, r.b], [r.b, r.a]]) {
    const s = r.state === 1 ? "friend" : r.state === 0 ? r.who === x ? "sent" : "got" : r.who !== x && Date.now() - r.at < QUIET ? "sent" : "";
    if (s) o.push({ a: x, b: y, s, code: s === "friend" ? y === r.a ? r.ca : r.cb : "" });
  }
  return o;
}
export async function friendPlayed(db, users) { // 一緒に遊んだ記録。同じ組は10分に1回まで
  const l = [...new Set(users)], q = [];
  for (let i = 0; i < l.length; i++) for (let j = i + 1; j < l.length; j++) q.push(db.prepare("INSERT INTO played(a,b,at) VALUES(?,?,?) ON CONFLICT(a,b) DO UPDATE SET at=excluded.at WHERE excluded.at>played.at+600000").bind(...pair(l[i], l[j]), Date.now()));
  if (q.length) await db.batch(q);
}
export const friendWipe = (db, me) => ["friends WHERE a=?1 OR b=?1", "played WHERE a=?1 OR b=?1", "invites WHERE user=?1 OR host=?1"].map(t => db.prepare("DELETE FROM " + t).bind(me)); // アカウントを消すとき
