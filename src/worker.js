// public/ のファイルを返し、/api/ ではゲーム共通のアカウントを受け持つ。
// accounts.js、friends.js、public/account-client.js はパウダーラッシュと共通のファイル。ここでは変えない。
// Room は以前のオンライン版で作成済みの Durable Object。消すとデプロイに失敗するため残し、
// 次のオンライン対戦の実装でここに試合の管理処理を入れる。
import { DurableObject } from 'cloudflare:workers';
import { account, isAccount } from './accounts.js';
import { soccer } from './soccer-save.js';

export class Room extends DurableObject {
  async fetch() {
    return new Response('オンライン対戦は準備中です', { status: 503, headers: { 'content-type': 'text/plain; charset=utf-8' } });
  }
}

const error = (name, status) => new Response(JSON.stringify({ error: name }), { status, headers: { 'content-type': 'application/json', 'cache-control': 'no-store' } });

export default {
  fetch(request, env) {
    const url = new URL(request.url);
    if (!url.pathname.startsWith('/api/')) return env.ASSETS.fetch(request);
    const from = request.headers.get('Origin'); // ほかのサイトからは使わせない
    if (from && (!URL.canParse(from) || new URL(from).host !== url.host)) return error('origin', 403);
    return isAccount(url.pathname) ? account(request, env, url, soccer) : error('not found', 404);
  },
};
