// エキステ風サッカー オンライン対戦サーバー（サーバー計算版）
// Cloudflare Workers + Durable Objects（1部屋 = 1 Durable Object）
// ・試合の計算は Durable Object の中で行います（public/game.js を、画面なしで動かします）。
// ・クライアントは、入力を送り、約30回/秒で届く状態を描画するだけです。
import createGame from '../public/game.js';

export default {
  async fetch(req, env) {
    const url = new URL(req.url);
    if (url.pathname === '/ws') {
      const code = (url.searchParams.get('room') || '').replace(/\D/g, '').slice(0, 4);
      if (code.length !== 4) return new Response('bad room', { status: 400 });
      return env.ROOM.get(env.ROOM.idFromName(code)).fetch(req);
    }
    return new Response('Not found', { status: 404 });
  },
};

// game.js は画面・入力・通信のコードも含むため、画面なしで動かすときは、
// DOMの代わりに「何を呼んでも落ちない見かけだけのオブジェクト」を渡します。
function stub() {
  const f = function () {};
  return new Proxy(f, {
    get: (t, k) => {
      if (k === Symbol.toPrimitive) return () => 0;
      if (k === 'textContent' || k === 'value') return t[k] || '';
      if (k === 'then') return undefined;
      if (k in t) return t[k];
      return stub();
    },
    apply: () => stub(),
    set: (t, k, v) => { t[k] = v; return true; },
  });
}
function headlessEnv() {
  return {
    document: {
      getElementById: () => stub(),
      createElement: () => { const c = stub(); c.getContext = () => stub(); return c; },
      querySelectorAll: () => [],
      addEventListener() {},
      hidden: false,
    },
    window: { innerWidth: 800, innerHeight: 400, devicePixelRatio: 2, addEventListener() {} },
    location: { protocol: 'https:', host: 'x' },
    performance,
    WebSocket: function () {},
    requestAnimationFrame() {},
    addEventListener() {},
  };
}

const MAX_MEMBERS = 5; // ホスト + プレイヤー + 観戦者
const MAX_PLAYERS = 2; // プレイ人数の上限（3・4人は未対応）（プレイヤーか観戦かは、部屋の中で各自が選ぶ）
const STEP_MS = 1000 / 120; // 計算は120回/秒（物理の値は「1/60秒あたり」の基準で、DT倍して進めます）

export class Room {
  constructor() {
    this.created = false;
    this.code = '';
    this.m = []; // { ws, name, ready, host, role: 'host'|'player'|'spec', slot }
    this.phase = 'lobby';
    this.wall = true;
    this.lvl = 1;
    this.np = 2; // プレイ人数（部屋の中でホストが変更）
    this.mt = 0; // 試合時間（0:3分 1:5分 2:10分）
    this.xt = 1; // 延長戦・PK戦（1:あり）
    this.os = 0; // オフサイド（1:あり）
    this.g = null;
    this.timer = null;
  }

  now() { return Date.now(); }

  async fetch(req) {
    if (req.headers.get('Upgrade') !== 'websocket') {
      return new Response('Expected WebSocket', { status: 426 });
    }
    const url = new URL(req.url);
    const kind = url.searchParams.get('mode');
    const spec = url.searchParams.get('spec') === '1';
    const name = (url.searchParams.get('name') || 'プレイヤー').slice(0, 12);
    const code = (url.searchParams.get('room') || '').replace(/\D/g, '').slice(0, 4);
    const [client, server] = Object.values(new WebSocketPair());
    server.accept();
    this.attach(server, kind, name, code, spec);
    return new Response(null, { status: 101, webSocket: client });
  }

  send(ws, o) { try { ws.send(typeof o === 'string' ? o : JSON.stringify(o)); } catch (e) {} }
  bc(o) {
    const s = typeof o === 'string' ? o : JSON.stringify(o);
    for (const p of this.m) { try { p.ws.send(s); } catch (e) {} }
  }

  players() { return this.m.filter((p) => p.role === 'player'); }
  note(p, text) { this.send(p.ws, { t: 'chat', n: 'システム', m: text }); }

  room() {
    const pl = this.m.map((p) => ({ n: p.name, r: p.ready, h: p.host, role: p.role, slot: p.slot }));
    this.m.forEach((p, i) => {
      this.send(p.ws, { t: 'room', code: this.code, you: i, pl, ph: this.phase, wall: this.wall, lvl: this.lvl, np: this.np, mt: this.mt, xt: this.xt ? 1 : 0, os: this.os ? 1 : 0 });
    });
  }

  attach(ws, kind, name, code, spec) {
    const fail = (msg, extra) => {
      this.send(ws, Object.assign({ t: 'err', m: msg }, extra || {}));
      try { ws.close(1000, 'x'); } catch (e) {}
    };
    let role = 'spec', slot = -1, host = false;
    if (kind === 'create') {
      if (this.created) return fail('その部屋番号は使用中です', { retry: true });
      this.created = true; this.code = code; this.m = []; this.phase = 'lobby';
      this.wall = true; this.lvl = 1; this.np = 2; this.mt = 0; this.xt = 1; this.os = 0; host = true; role = 'player'; slot = 0;
    } else if (kind === 'join') {
      if (!this.created) return fail('部屋が見つかりません');
      if (this.m.length >= MAX_MEMBERS) return fail('部屋が満員です（最大5人）');
      const used = new Set(this.players().map((p) => p.slot));
      if (!spec && this.phase === 'lobby' && used.size < this.np) {
        role = 'player';
        slot = [0, 1].find((s) => s < this.np && !used.has(s));
      }
    } else {
      return fail('不正な要求です');
    }
    const p = { ws, name, ready: false, host, role, slot };
    this.m.push(p);
    this.room();
    if (this.phase === 'play' && this.g) { // 試合中に入った観戦者へ、途中参加の案内と現在の状態を送る
      this.send(ws, this.startMsg());
      this.send(ws, this.g.snap());
    }
    ws.addEventListener('message', (ev) => this.onMsg(p, ev.data));
    const drop = () => this.drop(p);
    ws.addEventListener('close', drop);
    ws.addEventListener('error', drop);
  }

  startMsg() {
    return { t: 'start', wall: this.wall, lvl: this.lvl, two: this.np >= 2, mt: this.mt, xt: this.xt ? 1 : 0, os: this.os ? 1 : 0 };
  }

  onMsg(p, d) {
    if (typeof d !== 'string') return;
    if (d.charCodeAt(1) === 124) { // 'i|<ボタンのビット>'（プレイヤー → サーバー）
      if (d[0] === 'i' && p.role === 'player' && this.g) this.g.srvIn(p.slot, parseInt(d.slice(2), 10) || 0);
      return;
    }
    if (d === 'k') return; // keep-alive
    let m;
    try { m = JSON.parse(d); } catch (e) { return; }
    switch (m.t) {
      case 'chat': {
        const s = String(m.m || '').slice(0, 80);
        if (s) this.bc({ t: 'chat', n: p.name, m: s });
        break;
      }
      case 'ready':
        if (p.role === 'player' && this.phase === 'lobby') { p.ready = !!m.v; this.room(); }
        break;
      case 'role': { // 部屋の中で、プレイヤーと観戦者を切り替える（試合前のみ）
        if (this.phase !== 'lobby') break;
        const used = new Set(this.players().map((x) => x.slot));
        if (m.role === 'player' && p.role !== 'player') {
          if (used.size >= this.np) { this.send(p.ws, { t: 'chat', n: 'システム', m: 'プレイヤー枠が満員です' }); break; }
          p.role = 'player'; p.slot = [0, 1].find((s) => s < this.np && !used.has(s)); p.ready = false; this.room();
        } else if (m.role === 'spec' && p.role === 'player') {
          p.role = 'spec'; p.slot = -1; p.ready = false; this.room();
        }
        break;
      }
      case 'cfg':
        if (p.host && this.phase === 'lobby') {
          if ('wall' in m) this.wall = !!m.wall;
          if ('lvl' in m) this.lvl = Math.max(0, Math.min(2, m.lvl | 0));
          if ('mt' in m) this.mt = Math.max(0, Math.min(2, m.mt | 0));
          if ('xt' in m) this.xt = m.xt ? 1 : 0;
          if ('os' in m) this.os = m.os ? 1 : 0;
          if ('np' in m) {
            const n = m.np | 0;
            if (n >= 1 && n <= MAX_PLAYERS) {
              this.np = n;
              // 枠より多いプレイヤーは、観戦者にする
              this.m.forEach((x) => { if (x.slot >= n) { x.role = 'spec'; x.slot = -1; x.ready = false; } });
            } else this.note(p, '3・4人プレイは準備中です');
          }
          this.room();
        }
        break;
      case 'start': {
        const ps = this.players();
        if (p.host && this.phase === 'lobby' && ps.length === this.np && ps.every((x) => x.ready || x.host)) this.startMatch();
        break;
      }
      case 'tune': // 調整パネルの値（デバッグ用・ホストのみ）
        if (p.host && this.g && typeof m.k === 'string') this.g.setTune(m.k, m.v);
        break;
      case 'leave':
        this.drop(p);
        break;
    }
  }

  startMatch() {
    this.phase = 'play';
    this.g = createGame(headlessEnv());
    const msg = this.startMsg();
    this.g.srvStart({ wall: msg.wall, lvl: msg.lvl, two: msg.two, mt: msg.mt, xt: msg.xt, os: msg.os });
    this.bc(msg);
    this.acc = 0; this.last = this.now(); this.k = 0; this.endAt = 0;
    this.timer = setInterval(() => this.tick(), 8);
  }

  tick() {
    if (!this.g) return;
    const now = this.now();
    this.acc += Math.min(100, now - this.last);
    this.last = now;
    let n = 0;
    while (this.acc >= STEP_MS && n++ < 10) {
      this.g.step();
      this.acc -= STEP_MS;
      this.k++;
      // 送信は、位置だけの軽い状態を60回/秒、全情報の状態を30回/秒
      if (this.k % 4 === 0) this.bc(this.g.snap());
      else if (this.k % 2 === 0) this.bc(this.g.light());
    }
    if (this.g.mode() === 'end') {
      if (!this.endAt) this.endAt = now + 5000;
      else if (now > this.endAt) this.endMatch();
    }
  }

  endMatch() {
    if (this.timer) clearInterval(this.timer);
    this.timer = null; this.g = null; this.phase = 'lobby';
    this.m.forEach((x) => (x.ready = false));
    this.room();
  }

  drop(p) {
    const i = this.m.indexOf(p);
    if (i < 0) return;
    this.m.splice(i, 1);
    try { p.ws.close(); } catch (e) {}
    if (p.host) {
      this.bc({ t: 'left', m: 'ホストが退室しました' });
      for (const o of this.m) { try { o.ws.close(); } catch (e) {} }
      this.m = []; this.created = false; this.phase = 'lobby';
      if (this.timer) clearInterval(this.timer);
      this.timer = null; this.g = null;
      return;
    }
    if (p.role === 'player' && this.phase === 'play') {
      this.bc({ t: 'left', m: 'プレイヤーが退室したため試合を終了しました' });
      this.endMatch();
      return;
    }
    this.room();
  }
}
