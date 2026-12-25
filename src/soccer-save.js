// このゲームでアカウントに保存する内容：受け取った値を確かめる（clean）、2つの記録を合わせる（merge）
// 今あるのは設定・クラブ・編成だけ。新しいほうを使う（at は最後に変えた時刻。0 は「まだ変えていない」）
// 項目の名前や選べる値はゲーム側（index.html の OPTIONS）だけで決める。ここでは形と大きさだけを確かめ、正しい値かどうかは受け取った画面で確かめる
const int = v => Number.isInteger(v) && Math.abs(v) < 1000;
const plain = v => typeof v === 'boolean' || typeof v === 'number' && Number.isFinite(v) && Math.abs(v) < 1000 || typeof v === 'string' && /^[A-Za-z0-9_-]{1,16}$/.test(v);
const pair = v => Array.isArray(v) && v.length === 2 && v.every(a => int(a) || Array.isArray(a) && a.length <= 32 && a.every(int)); // [自分, 相手]

export function clean(d) {
  const o = { set: {}, at: 0 };
  if (!d || typeof d !== 'object') return o;
  if (d.set && typeof d.set === 'object') for (const k of Object.keys(d.set).slice(0, 60)) if (/^[a-z][A-Za-z0-9]{0,15}$/.test(k) && (plain(d.set[k]) || pair(d.set[k]))) o.set[k] = d.set[k];
  if (Number.isFinite(d.at) && d.at > 0) o.at = Math.min(Math.floor(d.at), Date.now()); // 端末の時計が進んでいても、先の時刻にはしない
  return o;
}
export function merge(a, b) { // a はサーバー、b は今届いたもの
  a = { ...clean(null), ...a };
  return Object.keys(b.set).length && (b.at > a.at || !Object.keys(a.set).length) ? b : a;
}
export const soccer = { id: 'soccer', clean, merge }; // id は公開したあと変えない
