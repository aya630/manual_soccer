// 今はローカル版だけなので、public/ のファイルをそのまま返す。
// Room は以前のオンライン版で作成済みの Durable Object。消すとデプロイに失敗するため残し、
// 次のオンライン対戦の実装でここに試合の管理処理を入れる。
import { DurableObject } from 'cloudflare:workers';

export class Room extends DurableObject {
  async fetch() {
    return new Response('オンライン対戦は準備中です', { status: 503, headers: { 'content-type': 'text/plain; charset=utf-8' } });
  }
}

export default {
  fetch(request, env) {
    return env.ASSETS.fetch(request);
  },
};
