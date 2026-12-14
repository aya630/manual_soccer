// エキステ風サッカー オンライン対戦サーバー（サーバー計算版）
// Cloudflare Workers + Durable Objects（1部屋 = 1 Durable Object）
// ・試合の計算は Durable Object の中で行います（public/game.js を、画面なしで動かします）。
// ・クライアントは、入力を送り、約30回/秒で届く状態を描画するだけです。
import game from '../public/game.js';
const { Sim } = game;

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

const MAX_MEMBERS = 5;
const MAX_PLAYERS = 2;
const STEP_MS = 1000 / 60;

export class Room {
  constructor() {
    this.created = false;
    this.code = '';
    this.m = []; // { ws, name, ready, host, role: 'host'|'player'|'spec', slot }
    this.phase = 'lobby';
    this.opt = { min: 3, lvl: 1, off: false, wall: true, extra: true };
    this.np = 2; // プレイ人数（部屋の中でホストが変更）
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
      this.send(p.ws, { t: 'room', code: this.code, you: i, pl, ph: this.phase, o: this.opt, np: this.np });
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
      this.opt = { min: 3, lvl: 1, off: false, wall: true, extra: true }; this.np = 2; host = true; role = 'player'; slot = 0;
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
      this.send(ws, { t: 'start', o: { ...this.opt, two: this.np >= 2 } });
      this.send(ws, { t: 's', s: this.g.snap() });
    }
    ws.addEventListener('message', (ev) => this.onMsg(p, ev.data));
    const drop = () => this.drop(p);
    ws.addEventListener('close', drop);
    ws.addEventListener('error', drop);
  }

  onMsg(p, d) {
    if (typeof d !== 'string') return;
    if (d.charCodeAt(1) === 124) { // 'i|<ボタンのビット>'（プレイヤー → サーバー）
      if (d[0] === 'i' && p.role === 'player' && this.g) {
        const q = this.q[p.slot];
        q.push(parseInt(d.slice(2), 10) || 0);
        if (q.length > 8) q.shift();
      }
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
          if ('wall' in m) this.opt.wall = !!m.wall;
          if ('extra' in m) this.opt.extra = !!m.extra;
          if ('off' in m) this.opt.off = !!m.off;
          if ([0, 1, 2].includes(m.lvl)) this.opt.lvl = m.lvl;
          if ([3, 5, 10].includes(m.min)) this.opt.min = m.min;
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
      case 'leave':
        this.drop(p);
        break;
    }
  }

  startMatch() {
    this.phase = 'play';
    const o = { ...this.opt, two: this.np >= 2, hum: [true, this.np >= 2] };
    this.g = Sim(o);
    this.bc({ t: 'start', o });
    this.q = [[], []]; this.in = [0, 0];
    this.acc = 0; this.last = this.now(); this.k = 0; this.endAt = 0;
    this.timer = setInterval(() => this.tick(), 8);
  }

  tick() {
    if (!this.g) return;
    const now = this.now();
    this.acc += Math.min(100, now - this.last);
    this.last = now;
    while (this.acc >= STEP_MS) {
      this.in = this.in.map((v, i) => (this.q[i].length ? this.q[i].shift() : v));
      this.g.step(this.in);
      this.acc -= STEP_MS;
      if (this.g.pk) this.m.forEach((p) => this.send(p.ws, { t: 's', s: this.g.snap(p.slot) }));
      else this.bc({ t: 's', s: this.g.snap() });
    }
    if (this.g.over) {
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
      this.g.hum(p.slot);
      this.q[p.slot] = []; this.in[p.slot] = 0;
      this.bc({ t: 'chat', n: 'システム', m: p.name + 'が退室したためCPUに交代しました' });
      return;
    }
    this.room();
  }
}
