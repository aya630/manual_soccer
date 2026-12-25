/* ゲーム共通のアカウント（画面側）。どのゲームでも、このファイルを変えずに使う */
const GameAccount=(()=>{
const SALT="game-account:"; // 変えると、全員がログインできなくなる
const ERR={nocode:"そのフレンドコードの人は見つかりません。",wrong:"IDかパスワードが違います。",taken:"このIDはもう使われています。別のIDにしてください。",slow:"回数が多すぎます。1分ほど待ってから、もう一度試してください。",code:"IDか復旧コードが違います。",google:"Googleでログインできませんでした。もう一度試してください。",linked:"このGoogleアカウントは、ほかのアカウントで使われています。",login:"ログインが切れました。もう一度ログインしてください。",net:"サーバーにつながりません。電波を確かめて、もう一度試してください。"};
async function api(p,body){let r;try{r=await fetch("/api/"+p,body?{method:"POST",headers:{"content-type":"application/json"},body:JSON.stringify(body)}:{});}catch{throw Error("net");}let j={};try{j=await r.json();}catch{throw Error("net");}if(!r.ok)throw Error(j.error||"net");return j;}
// パスワードそのものは送らない。IDと合わせて60万回計算した値だけを送る
async function keyOf(login,pw){const e=new TextEncoder(),k=await crypto.subtle.importKey("raw",e.encode(pw.normalize("NFKC")),"PBKDF2",false,["deriveBits"]);return [...new Uint8Array(await crypto.subtle.deriveBits({name:"PBKDF2",hash:"SHA-256",salt:e.encode(SALT+login),iterations:600000},k,256))].map(v=>v.toString(16).padStart(2,"0")).join("");}
const badId=id=>/^[a-z0-9_]{4,20}$/.test(id)?"":"IDは、半角の英字、数字、_ で4〜20文字にしてください。";
const badPw=(id,pw)=>[...pw].length<8?"パスワードは8文字以上にしてください。":pw.toLowerCase()===id?"IDと同じパスワードは使えません。":"";
return{api,keyOf,ERR,badId,badPw};
})();
