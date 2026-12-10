function createGame(E){const {document,window,location,performance,requestAnimationFrame,addEventListener,WebSocket}=E;

const C=document.getElementById('c'),g=C.getContext('2d');
/* ===== SFC風：寸法（px）。ロジックは真上から見た2D長方形座標 =====
   ピッチ 1344x672（ゴールライン間 x タッチライン間）、外周余白96px → スタジアム 1536x864
   ペナルティエリア 奥行192 x 縦幅384（PD, PH=縦幅の半分）／ゴールエリア 奥行96 x 縦幅192（GA, GAH=縦幅の半分）
   ゴール幅(ポスト間)96、センターサークル半径56、ハーフライン〜ペナルティライン480
   仮想解像度 256x224（うちピッチ描画領域 256x184）、Y軸圧縮 0.70、台形補正 scaleX(t)=1-0.30t（下端t=0、上端t=1）*/
const W=1344,H=672,GY=336,GW=96,GH=81,PD=192,PH=192,GA=96,GAH=96,CR=56,GJ=2,WA=.0035,RS=1,VW=256,VH=224,M=96,HV=.5,TS=1/3,KP=1.5;
const YC=.7,PRT=40,PRH=184,PERSP=.30,STRIPE=24,RUN_BONUS=1;
/* CPU選手のAI調整値 */
const AI_SX=.5,AI_SY=.4,AI_ATK=140,AI_DEF=140,AI_SQ=.25,AI_LANE=.12,AI_NEAR=60,AI_STOP=5,AI_RELEASE=15,AI_SLOW=40,AI_ROLE_T=6,AI_LIM={d:[.04,.52],m:[.08,.95],f:[.45,.97]};
let roleT=0;
let bgmId=1,rpBuf=[],rpl=null,rpOn=false,rpF=0,rpS=0,rpAcc=0,jAn=-1;const RPN=120,RPS=.25,anB=()=>jAn>=0?(2048|(jAn<<12)):0,anaDir=b=>(b&2048)?((b>>12)&31)*(Math.PI/16):null;
let HALF=5400,EXT=3600,mlen=0,xt=1,gold=0,gg=0,pks=null;const HLS=[5400,9000,18000],MLN=['3分','5分','10分'],HL=()=>half>=2?EXT:HALF;
const G=.18*TS*TS,FG=Math.pow(.8,TS),FK=3*HV,FA=Math.pow(.997,TS),FS=Math.pow(.985,TS);
const TR=1,DT=1/TR,GD=G*DT*DT,FAd=Math.pow(FA,DT),FSd=Math.pow(FS,DT),K1=1-Math.pow(.8,DT),K2=1-Math.pow(.88,DT),C1=1-Math.pow(.9,DT),C2=1-Math.pow(.92,DT),dc=x=>x>DT?x-DT:0,rp=p=>1-Math.pow(1-p,DT);
let wind={x:0,y:0,tx:0,ty:0,t:0};
const FSL=.2,FTK=.3;
let pfk=null,EVQ=[];
function ev(t,a){if(EVQ.length<40)EVQ.push(a===undefined?[t]:[t,a])}
function drainEv(){const q=EVQ;EVQ=[];return q}
function newWind(){const a=Math.random()*6.283,s=Math.random();wind.tx=Math.cos(a)*s;wind.ty=Math.sin(a)*s;wind.t=1200+Math.random()*1800}
const K={u:1,d:2,l:4,r:8,A:16,B:32,X:64,Y:128,L:256,R:512,S:1024};
const keys=[{},{}],cm=[0,0],ed=[0,0],rl=[0,0];
const MAP=[{ArrowUp:'u',ArrowDown:'d',ArrowLeft:'l',ArrowRight:'r',z:'A',x:'B',s:'X',a:'Y',q:'L',w:'R',Enter:'S'},{i:'u',k:'d',j:'l',l:'r',n:'A',m:'B',g:'X',h:'Y',t:'L',y:'R',p:'S'}];
const NM=['ひろし','たかお','けんじ','まさと','りょう','しんご','ゆうた','だいき','こうじ','ともや','なおき','せいじ','かずま','しゅん','はると','そうた','れん','ゆうと','かいと','たいが','こうた','じん'],NO=[1,2,3,4,5,6,7,8,9,10,11];
const FX=[[.03,.5],[.2,.12],[.17,.38],[.17,.62],[.2,.88],[.42,.12],[.4,.38],[.4,.62],[.42,.88],[.64,.38],[.64,.62]];
const T=[{id:0,c:'#2f6bff',n:'あお',d:1,form:0},{id:1,c:'#ff8a1f',n:'オレンジ',d:-1,form:0}];
let mode='title',twoP=false,wall=true,tick=0,msg='',pause=0,half=0,clock=0,score=[0,0],pend=null,P=[],ball,ko=null,spc=null,gkw=null,lost=0,add=0,paused=false,lvl=1,cam={x:W/2,y:GY};
const D=(a,b)=>Math.hypot(a.x-b.x,a.y-b.y),mask=k=>{let m=0;for(const c in k)if(k[c])m|=K[c];return m};
const ZM=1,sy=y=>(y-cam.y)*YC+PRT+PRH/2,
 tPers=Y=>Math.max(0,Math.min(1,(PRT+PRH-Y)/PRH)),
 scaleX=t=>1-PERSP*t,                                   // 手前 t=0:1.00 / 中央 t=.5:.85 / 奥 t=1:.70
 sx=(x,y)=>VW/2+(x-cam.x)*scaleX(tPers(sy(y))),
 pj=(x,y)=>[sx(x,y),sy(y)];
function camClamp(){const hx=VW/2/.85,hy=PRH/2/YC;cam.x=Math.max(hx-M,Math.min(W-hx+M,cam.x));cam.y=Math.max(hy-M,Math.min(H+M-hy,cam.y))}
const inPA=(t,x,y)=>Math.abs(y-GY)<PH&&(t.d>0?x<PD:x>W-PD);
function gkHit(q,b){const dx=Math.abs(b.x-q.x),dy=Math.abs(b.y-q.y);if(q.jmp)return dx<34&&dy<16&&b.z<(q.jh||0)+36;if(q.stk=='rise'&&q.fr>15)return dx<30&&dy<14&&b.z<24;return dx<16&&dy<12&&b.z<56}
function touchCatch(){const h=ball.h;if(!h||!h.i)return;for(const t of T){const q=t.p[0];if(q.t===h.t||q.cd||(q.fr&&q.stk!='rise'))continue;if(inPA(t,h.x,h.y)&&gkHit(q,{x:h.x,y:h.y,z:0})){ball.h=q;ball.last=q;q.hold=0;h.cd=20;h.th=0;ev('c','catch');return}}}
function humanGK(q){const p=q.t.id,b=cm[p],e=ed[p],ix=((b&K.r)?1:0)-((b&K.l)?1:0),iy=((b&K.d)?1:0)-((b&K.u)?1:0),n=Math.hypot(ix,iy);
 if(q.fr)return move(q,0,0);
 if(ball.h===q){move(q,0,0);const gs=iy<0?-1:iy>0?1:0,gn=Math.hypot(1,.6*gs),dx=q.t.d/gn,dy=.6*gs/gn;q.gs=gs;
  q.hold+=DT;if(q.hold>25){if(e&K.A){kick(q,dx,dy,11,4.5,0,1);q.hold=0}else if(e&K.B){kick(q,dx,dy,14,.8,0,1);q.hold=0}else if(e&K.X){shoot(q,0,0,iy);q.hold=0}}if(q.hold>240){kick(q,dx,dy,14,.8,0,1);q.hold=0}return}
 q.hold=0;move(q,ix,iy);if((e&K.X)&&!ball.h&&!q.cd&&!q.sl&&!q.jmp&&!q.tk&&ball.z<14&&D(q,ball)<26){shoot(q,0,0,iy);return}
 if((e&(K.A|K.B))&&!q.sl&&!q.jmp&&!q.tk){const d=q.t.d;let dx=ix*d>0?ix:0,dy=iy;const an=anaDir(b);if(an!==null){let ax=Math.cos(an),ay=Math.sin(an);if(ax*d<0){ax=0;ay=ay>=0?1:-1}dx=ax;dy=ay}const m0=Math.hypot(dx,dy);if(m0){dx/=m0;dy/=m0;q.sl=14;q.dvf=1}else{dx=d;dy=0;q.up=1}
  
  q.fx=dx;q.fy=dy;q.turn=0;q.jmp=16;q.jt=(e&K.A)?'A':'B';q.tk=40;q.jh=Math.max(4,Math.min(60*GJ,ball.z))}}
function kickTo(q,ax,ay,vz,Lf){const dx=ax-q.x,dy=ay-q.y,H0=Math.hypot(dx,dy)||1,L=Lf||H0;kick(q,dx/H0,dy/H0,8,vz,0,1,Math.min(q.shotSpd*1.6,L*G/(2*vz*TS)/.94))}
function guide(){if(pause>0||rpOn)return;const o=ball.h;g.save();g.setLineDash([3,3]);g.lineWidth=1.5;const bx=sx(ball.x,ball.y),by=sy(ball.y)-4;g.font='8px DotGothic16,sans-serif';
 if(spc&&spc.q.t.hum&&spc.type!='PK'){const dx=spc.ax-ball.x,dy=spc.ay-ball.y,n=Math.hypot(dx,dy)||1;g.strokeStyle='#2f6bff';g.shadowColor='#2f6bff';g.shadowBlur=5;g.beginPath();g.moveTo(bx,by);g.lineTo(bx+dx/n*90,by+dy/n*45);g.stroke();g.shadowBlur=0;g.setLineDash([]);tx('十字:狙い  A:キック  B/Y:パス',VW/2,VH-12,'#fff','center')}
 else if(o&&!o.i&&o.t.hum&&o.t.ctl===o){for(const s of[-1,0,1]){const n=Math.hypot(1,.6*s);g.strokeStyle=s===(o.gs|0)?'#2f6bff':'rgba(255,255,255,.35)';g.shadowColor=g.strokeStyle;g.shadowBlur=s===(o.gs|0)?5:0;g.beginPath();g.moveTo(bx,by);g.lineTo(bx+o.t.d/n*90,by+.6*s/n*45);g.stroke()}g.shadowBlur=0;g.setLineDash([]);tx('十字上下:斜め上/中央/斜め下  A:ロング B:ショート X:クリア',VW/2,VH-12,'#fff','center')}
 if(spc&&spc.type=='PK'&&spc.q.t.hum)tx('PK  A/X:シュート  十字:コース',VW/2,VH-12,'#fff','center');
 g.restore()}
function isTouch(){try{return !!(window.matchMedia&&window.matchMedia('(pointer:coarse)').matches)}catch(e){return false}}
let UU=1.8;
function fit(){const pt=window.innerHeight>window.innerWidth&&isTouch(),w=pt?window.innerHeight:window.innerWidth,h=pt?window.innerWidth:window.innerHeight;try{const r=document.documentElement;r.classList.toggle('pt',pt);r.style.setProperty('--W',window.innerWidth+'px');r.style.setProperty('--H',window.innerHeight+'px')}catch(e){}const d=Math.min(window.devicePixelRatio||1,3),s=Math.min(w/VW,h/VH);C.style.width=VW*s+'px';C.style.height=VH*s+'px';C.width=Math.round(VW*s*d);C.height=Math.round(VH*s*d);UU=Math.max(1.3,Math.min(2.4,s));try{document.documentElement.style.setProperty('--u',UU+'px')}catch(e){}}
/* ===== 選手ステータス → 物理パラメータ（60fps・px/フレーム）===== */
const SR=(a,b)=>Math.round(a+Math.random()*(b-a));
function mkStats(i){const gk=i==0,df=i>=1&&i<=4,mf=i>=5&&i<=8;
 const RX=gk?SR(40,55):df?SR(55,75):mf?SR(60,80):SR(65,85),RA=SR(50,85),DX=gk?SR(30,45):df?SR(45,65):mf?SR(55,75):SR(60,80),DA=SR(45,80),
  S=gk||df?SR(35,55):mf?SR(45,70):SR(60,85),SQ=SR(35,80),P=gk?SR(40,60):df?SR(45,65):mf?SR(55,80):SR(45,65),PQ=SR(35,80),TT=gk?SR(50,70):SR(45,85),SL=SR(40,80);
 const runMax=.45+.02*RX,dribMax=.15+.02*DX;
 return{RX,RA,DX,DA,S,SQ,P,PQ,TT,SL,
  runMax,dribMax,                                   // 最高速度 maxRunSpeed / maxDribbleSpeed
  runAcc:runMax/(8+(100-RA)*.5),dribAcc:dribMax/(8+(100-DA)*.5), // accelPerFrame = maxSpeed / accelFrames
  shotSpd:2+.045*S,shotCr:SQ/100*.035,              // shotSpeed / shotCurveRate (rad/frame)
  passSpd:1.5+.04*P,passCr:PQ/100*.025,             // passSpeed / passCurveRate (rad/frame)
  trapR:6+.08*TT,                                   // trapRadius
  slideSpd:1.8+.025*SL,spd:runMax}}                 // slideSpeed
function mk(){P=[];for(const t of T){t.p=[];for(let i=0;i<11;i++){const q={t,i,x:0,y:0,vx:0,vy:0,a:0,na:0,fx:1,fy:0,turn:0,cd:0,tk:0,fr:0,sl:0,ch:0,cb:'A',th:0,hold:0,kick:1,tech:Math.random(),...mkStats(i),no:NO[i],nm:NM[t.id*11+i]};t.p.push(q);P.push(q)}}}
function resetBall(){ball={x:W/2,y:GY,z:0,vx:0,vy:0,vz:0,sp:0,h:null,last:null}}
function show(m,n){msg=m;pause=n;ev('m',m)}
function home(q,ko){const t=q.t;let fx=FX[q.i][0];
 if(q.i){if(t.form==1&&q.i<9)fx+=.14;if(t.form==2&&(q.i==1||q.i==4))fx+=.24}
 if(ko)fx=Math.min(fx,.43);
 let x=t.d>0?fx*W:W-fx*W;
 if(q.i&&!ko){x+=(ball.x-x)*.3;if(ball.h&&ball.h.t===t&&q.i>4)x+=t.d*80}
 return[x,FX[q.i][1]*H]}
function reset(kt){rpBuf.length=0;resetBall();for(const q of P){const[x,y]=home(q,1);Object.assign(q,{x,y,vx:0,vy:0,a:q.t.d>0?0:4,na:q.t.d>0?0:4,fx:q.t.d,fy:0,turn:0,cd:0,sl:0,fr:0,ch:0})}
 const q=kt.p[9],r2=kt.p[10];r2.x=W/2-kt.d*30;r2.y=GY+28;const r3=kt.p[8];r3.x=W/2-kt.d*30;r3.y=GY-28;r3.vx=r3.vy=0;q.p3=r3;q.pt=r2;q.x=W/2-kt.d*2;q.y=GY;ball.h=q;ball.last=q;q.th=0;ko=q;show('KICK OFF',50)}
function start(){bgmId=1+Math.floor(Math.random()*2);try{if(AU.bg){AU.bg.pause();AU.bg.currentTime=0;AU.bg=null}}catch(e){}rpBuf=[];rpl=null;rpOn=false;rpF=0;rpAcc=0;HALF=HLS[mlen]||5400;EXT=Math.round(HALF*2/3);gold=0;gg=0;pks=null;score=[0,0];half=0;clock=0;lost=0;add=0;newWind();wind.x=wind.tx;wind.y=wind.ty;pfk=null;T[0].d=1;T[1].d=-1;T.forEach(t=>t.form=0);pend=null;mk();reset(T[0]);mode='play'}
function halfEnd(){clock=0;lost=0;add=0;
 if(half>=2){startPK();return}
 half++;
 if(half==1){T.forEach(t=>t.d*=-1);pend=T[1];show('HALF TIME',120);return}
 if(xt&&score[0]==score[1]){pend=T[0];show('EXTRA TIME',120);return}
 mode='end';ev('m','FULL TIME')}
function move(q,dx,dy){
 if(q.fr||(spc&&(q===spc.q||(spc.type=='PK'&&q.i)||(spc.type=='FREE KICK'&&q.i&&q.t!==spc.q.t)))||(ko&&(q===ko||q===ko.pt||q===ko.p3||q.t!==ko.t))){q.vx=q.vy=0;return}
 let tx=0,ty=0;
 if(q.sl){if(q.i&&ball.h===q&&q.sl>3)q.sl=3;q.sl=dc(q.sl);tx=q.fx;ty=q.fy}
 else if(dx||dy){const a=Math.round(Math.atan2(dy,dx)/(Math.PI/4));if(a!==q.na){q.na=a;q.turn=4}tx=Math.cos(a*Math.PI/4);ty=Math.sin(a*Math.PI/4)}
 if(q.turn){q.turn=dc(q.turn);if(!q.turn){q.a=q.na;q.fx=Math.cos(q.a*Math.PI/4);q.fy=Math.sin(q.a*Math.PI/4)}}
 const hold=ball.h===q,m=wall?4:-40;
 if(q.sl){const vm=q.slideSpd*(q.slp?.6+.4*Math.min(1,q.sl/30):1)*(q.dvf?GJ:1)*DT;q.vx=tx*vm;q.vy=ty*vm}
 else{const vm=(hold?q.dribMax:q.runMax*RUN_BONUS)*(q.turn?.45:1)*(q.ms||1)*DT,ac=(hold?q.dribAcc:q.runAcc)*DT*DT,
   ex=tx*vm-q.vx,ey=ty*vm-q.vy,en=Math.hypot(ex,ey);if(en<=ac){q.vx=tx*vm;q.vy=ty*vm}else{q.vx+=ex/en*ac;q.vy+=ey/en*ac}}
 q.x=Math.max(wall?4:0,Math.min(W-(wall?4:0),q.x+q.vx));q.y=Math.max(m,Math.min(H-m,q.y+q.vy))}
function kick(q,dx,dy,pw,vz,sp,m=KP,av){ball.h=null;ball.hl=null;ball.clr=0;ev('k',pw>=10?3:pw>=6?2:1);ball.wf=vz>=8?.3:vz>=3?1:0;const sv=(av!==undefined?av:q.shotSpd*(pw*m)/(11.5*KP))*DT;ball.vx=dx*sv;ball.vy=dy*sv;ball.vz=vz*TS*DT;ball.sp=sp*DT;ball.last=q;q.cd=16;q.ch=0;q.kk=12;ball.nt=(!q.i&&vz>1)?q.t.id:null;if(q===ko)ko=null;if(spc&&q===spc.q)spc=null;if(q===gkw)gkw=null}
function curve(q,b,ix,iy){let s=((b&K.L)?1:0)-((b&K.R)?1:0);if(ix||iy){const o=ix*q.fy-iy*q.fx;if(Math.abs(o)>.3)s+=Math.sign(o)*.42}return s}
function pass(q,ix,iy,sp){let best=null,bs=-1e9;
 for(const m of q.t.p){if(m===q||!m.i||m.off)continue;const ex=m.x-q.x,ey=m.y-q.y,di=Math.hypot(ex,ey)||1,c=(ix||iy)?(ex*ix+ey*iy)/di:0;if((ix||iy)&&c<.5)continue;const s=(ix||iy)?c*200-di*.2:-di;if(s>bs){bs=s;best=m}}
 if(!best)for(const m of q.t.p){if(m===q||!m.i||m.off)continue;const s=-D(m,q);if(s>bs){bs=s;best=m}}
 if(ko===q&&q.pt)best=q.pt;if(!best)return;
 let dx=best.x+best.vx*10/DT-q.x,dy=best.y+best.vy*10/DT-q.y;const n=Math.hypot(dx,dy)||1;
 if(spc&&spc.q===q&&spc.type=='THROW IN'){kickTo(q,q.x+dx,q.y+dy,5,Math.min(n,380));return}
 {const er=q.t.hum?0:ER[lvl],ag=Math.atan2(dy,dx)+(Math.random()*2-1)*er;kick(q,Math.cos(ag),Math.sin(ag),6,0,sp,1,q.passSpd)}}
function shoot(q,sp,ix,iy){const d=q.t.d,gx=d>0?W:0,atk=(q.x-W/2)*d>0;ev('c',atk?'shot':'clear');
 const kk=q.i?1:2,ty=GY+(Math.abs(iy)>.3?iy*60*kk:(Math.random()-.5)*100*kk);let dx=gx-q.x,dy=ty-q.y;const n=Math.hypot(dx,dy)||1;dx/=n;dy/=n;if(atk&&!q.t.hum&&ER[lvl]){const ag=Math.atan2(dy,dx)+(Math.random()*2-1)*ER[lvl];dx=Math.cos(ag);dy=Math.sin(ag)}
 if(!atk){kick(q,dx,dy,10.5*3.5/9,9,sp,1);ball.clr=1}else if(ix*d<-.3)kick(q,dx,dy,5.5,5.5,sp);else kick(q,dx,dy,11.5,1.2,sp)}
function tackle(q,ty){const h=ball.h;if(!h||!h.i||(spc&&spc.q===h)||h.t===q.t||q.tk)return;q.tk=30;if(ty=='B'){q.sl=30;q.sk=1;q.slp=1;return}
 const reach=ty=='A'?20:24;if(D(q,h)>reach)return;
 const pr=(ty=='B'?.6:ty=='A'?.4:.65)*(.8+.4*q.tech),fl=ty=='A'?0:FTK;
 if(Math.random()<pr){if(Math.random()<fl&&Math.random()<.5){foulCall(q,h);return}ball.h=q;ball.last=q;h.cd=20;q.cd=0;q.th=0;if(ty=='Y'){h.fr=60;h.stm=60;h.stk='fall'}}}
function air(q,e,ix,iy){const z=ball.z,A=e&K.A,n=Math.hypot(ix,iy);let dx=q.t.d,dy=0,ty;if(n){dx=ix/n;dy=iy/n}
 let vz,pw;if(z<15){ty='volley';vz=A?1.5:4.5;pw=A?11:7}else if(z<33){if(A){ty='ovh';vz=2.5;pw=10.5}else{ty='dive';vz=1.5;pw=3.6}}else if(A){ty='slam';vz=-2.5;pw=3.2}else{ty='lob';vz=3.5;pw=2.5}
 if(D(q,ball)<22){if(ball.hl&&ball.hl.q.t!==q.t){ball.hl=null;ball.h=q;ball.last=q;q.th=0;q.cd=0}else{const zz=ball.z;kick(q,dx,dy,pw,vz,0);ball.z=zz}}else q.cd=14;q.ac={t:ty,n:22,d:dx};if(ty=='ovh'||ty=='dive')ev('c','skill');if(ty=='dive'){q.fx=dx;q.fy=dy;q.turn=0;q.sl=10}}
function human(q){const p=q.t.id,b=cm[p],e=ed[p],r=rl[p];
 const ix=((b&K.r)?1:0)-((b&K.l)?1:0),iy=((b&K.d)?1:0)-((b&K.u)?1:0),ni=Math.hypot(ix,iy)||1,ux=ix/ni,uy=iy/ni;
 move(q,ix,iy);if(!q.ch){q.cl=0;q.cr=0}if(q.ch>0){if(b&K.L)q.cl=1;if(b&K.R)q.cr=1}const sp=curve(q,b|(q.ch>0?((q.cl?K.L:0)|(q.cr?K.R:0)):0),ix,iy);
 if(spc&&spc.q===q){{const dx=spc.ax+ix*8*DT-ball.x,dy=spc.ay+iy*8*DT-ball.y,n=Math.hypot(dx,dy)||1;spc.ax=ball.x+dx/n*200;spc.ay=ball.y+dy/n*200}
  if(spc.type=='PK'){if(e&(K.A|K.X))shoot(q,sp*q.shotCr,ix,iy);return}
  if(spc.type=='THROW IN'){const lr=(b&K.L)&&(b&K.R);if((e&K.A)&&!spc.w)spc.w=4;if(lr&&(spc.w>0||(e&(K.L|K.R)))){kickTo(q,spc.ax,spc.ay,6,340);return}if(spc.w>0){spc.w-=DT;if(spc.w<=0){kickTo(q,spc.ax,spc.ay,5,190);return}}if(e&(K.B|K.Y))pass(q,ux,uy,0);return}
  if(e&K.A)kickTo(q,spc.ax,spc.ay,spc.type=='THROW IN'?3:5,spc.type=='CORNER KICK'?300:spc.type=='FREE KICK'?spc.L:190);else if((e&K.X)&&spc.type=='FREE KICK')shoot(q,sp*q.shotCr,ix,iy);else if(e&(K.B|K.Y))pass(q,ux,uy,0);return}
 if(ball.h===q){
  if(ko===q){if(e&K.Y)pass(q,ux,uy,sp*q.passCr);return}
   if(b&(K.A|K.B)){q.ch=Math.min(40,q.ch+DT);q.cb=(b&K.A)?'A':'B'}
  if((r&(K.A|K.B))&&q.ch){const c=q.ch,A=q.cb=='A';kick(q,q.fx,q.fy,A?11-c*.1:12-c*.06,A?1+c*.13:0,sp*q.passCr)}
  else if((b&K.L)&&(b&K.R)&&(e&(K.L|K.R))&&!q.hj)heelLift(q)
  else if(e&K.Y)pass(q,ux,uy,sp*q.passCr);
  else if(e&K.X)shoot(q,sp*q.shotCr,ix,iy)
 }else{q.ch=0;
  if((b&K.L)&&(b&K.R)&&(e&(K.L|K.R))&&!q.bj&&!q.sl){q.bj=40;return}
  if(ball.h){if(e&K.A)tackle(q,'A');if(e&K.B)tackle(q,'B');if(e&K.Y)tackle(q,'Y')}
  else if(ball.z>5&&ball.z<(ball.hl?90:54)&&(e&(K.A|K.B))&&!(ball.nt!=null&&q.t.id!==ball.nt))air(q,e,ix,iy);else if((e&K.B)&&!q.tk&&!q.sl)slideNB(q)}}
function aiHold(q){const t=q.t,d=t.d,gx=d>0?W:0,dg=Math.abs(gx-q.x);q.th+=DT;
 if(inPA(t,q.x,q.y)&&q.th>6)return shoot(q,(Math.random()-.5)*q.shotCr,0,0);
 if(ko===q&&q.th>25)return pass(q,0,0,0);
 if(spc&&spc.q===q){if(q.th>45){if(spc.type=='CORNER KICK')kickTo(q,spc.ax,spc.ay,5,300);else if(spc.type=='PK'||(spc.type=='FREE KICK'&&spc.L<420))shoot(q,0,0,0);else pass(q,0,0,0)}return}
 let o=null,od=1e9;for(const p of T[1-t.id].p){const k=D(p,q);if(k<od){od=k;o=p}}
 let dy=GY-q.y;if(od<50)dy+=(q.y>=o.y?1:-1)*80;move(q,gx-q.x,dy);
 if(dg<250&&q.th>15&&Math.random()<rp(.05))shoot(q,(Math.random()-.5)*q.shotCr,0,0);
 else if((od<32&&q.th>20&&Math.random()<rp(.1))||q.th>110)pass(q,0,0,(Math.random()-.5)*q.passCr)}
function homeB(q){const t=q.t;let fx=FX[q.i][0];if(q.i){if(t.form==1&&q.i<9)fx+=.14;if(t.form==2&&(q.i==1||q.i==4))fx+=.24}return[t.d>0?fx*W:W-fx*W,FX[q.i][1]*H]}
/* 縄張り：自陣ゴールからの進み具合(0〜1)で、DF・MF・FWごとにXを制限する（攻める向きに合わせて反転） */
function clampX(q,x){const t=q.t,d=t.d,g=d>0?0:W,L=q.i<=4?AI_LIM.d:q.i<=8?AI_LIM.m:AI_LIM.f,u=Math.max(L[0],Math.min(L[1],(x-g)*d/W));return g+d*u*W}
function segD(px,py,ax,ay,bx,by){const vx=bx-ax,vy=by-ay,l2=vx*vx+vy*vy||1,t=Math.max(0,Math.min(1,((px-ax)*vx+(py-ay)*vy)/l2));return Math.hypot(px-(ax+vx*t),py-(ay+vy*t))}
/* 2番目に近い選手の目標：保持者から一定距離を保ち、パスコースが開く位置（守備時は自陣ゴール側でコースを切る位置） */
function r2Target(t,q){const d=t.d,own=ball.h&&ball.h.t===t,R=W*AI_LANE,b=ball.h||ball,gx=d>0?0:W;
 if(!own){const vx=gx-b.x,vy=GY-b.y,n=Math.hypot(vx,vy)||1;return{x:b.x+vx/n*R,y:b.y+vy/n*R}}
 let best=null,bs=-1e9;const opp=T[1-t.id].p;
 for(let a=0;a<8;a++){const an=a*Math.PI/4,cx=clampX(q,Math.max(30,Math.min(W-30,b.x+Math.cos(an)*R))),cy=Math.max(40,Math.min(H-40,b.y+Math.sin(an)*R*.8));
  let md=1e9;for(const o of opp){if(!o.i||o.off)continue;md=Math.min(md,segD(o.x,o.y,b.x,b.y,cx,cy),Math.hypot(o.x-cx,o.y-cy)*.7)}
  const s=Math.min(md,300)+(cx-b.x)*d*.15-D(q,{x:cx,y:cy})*.15;if(s>bs){bs=s;best={x:cx,y:cy}}}
 return best}
/* 数フレームごとに、ボールに対する役割（1番目・2番目）を割り当てる。操作選手・GK・ボール保持者は除く */
function aiRoles(){if((roleT-=DT)>0)return;roleT=AI_ROLE_T;const rf=ball.land||ball;
 for(const t of T){t.r1=t.r2=null;t.r2t=null;const c=[];
  for(const q of t.p){if(!q.i||q.off||q===t.ctl||q===ball.h)continue;c.push([D(q,{x:clampX(q,rf.x),y:rf.y}),q])}
  c.sort((a,b)=>a[0]-b[0]);t.r1=c[0]?c[0][1]:null;t.r2=c[1]?c[1][1]:null;if(t.r2)t.r2t=r2Target(t,t.r2)}}
/* それ以外の選手：ホーム位置をボールに連動させてスライドし、攻守でオフセットを足す */
function aiPos(q,own,opp){const d=q.t.d,[hx,hy]=homeB(q);let x=hx+(ball.x-W/2)*AI_SX,y=hy+(ball.y-GY)*AI_SY;
 if(own)x+=d*AI_ATK;else if(opp){x-=d*AI_DEF;y+=(GY-y)*AI_SQ}
 return[x,y]}
/* 目標地点まで移動。近づいたら減速し、数ドット以内で止まる（ヒステリシスで小刻みな震えを防ぐ） */
function goTo(q,tx,ty,press){const dx=tx-q.x,dy=ty-q.y,di=Math.hypot(dx,dy);
 if(press){move(q,Math.abs(dx)>3?dx:0,Math.abs(dy)>3?dy:0);return}
 if(di<(q.arr?AI_RELEASE:AI_STOP)){q.arr=1;move(q,0,0);return}
 q.arr=0;q.ms=di<AI_SLOW?Math.max(.3,di/AI_SLOW):1;move(q,dx,dy);q.ms=1}
function ai(q){const t=q.t;if(ball.h===q)return aiHold(q);
 if(!t.hum&&!ball.h&&ball.z>5&&ball.z<(ball.hl?90:54)&&!q.cd&&D(q,ball)<20&&!(ball.nt!=null&&t.id!==ball.nt)&&Math.random()<rp(.12)){air(q,Math.random()<.5?K.A:K.B,0,0);return}
 if(!ball.h&&t.ln.includes(q)){const L=ball.land,dx=L.x-q.x,dy=L.y-q.y;return move(q,Math.abs(dx)>3?dx:0,Math.abs(dy)>3?dy:0)}
 const own=ball.h&&ball.h.t===t,opp=ball.h&&!own;let tx,ty,press=false;
 if(q===t.r1){
  if(own){const h=ball.h;tx=h.x+t.d*AI_NEAR;ty=h.y+(q.y>=h.y?1:-1)*AI_NEAR}
  else{press=true;const h=ball.h;
   if(h){tx=h.x+h.vx*8;ty=h.y+h.vy*8}else{const k=Math.min(40,D(q,ball)/(q.runMax*DT+.01)*.6);tx=ball.x+ball.vx*k;ty=ball.y+ball.vy*k}
   if(opp&&D(q,ball.h)<26&&Math.random()<rp(.03))tackle(q,Math.random()<.5?'A':'B')}}
 else if(q===t.r2&&t.r2t){tx=t.r2t.x;ty=t.r2t.y}
 else[tx,ty]=aiPos(q,own,opp);
 tx=clampX(q,tx);ty=Math.max(30,Math.min(H-30,ty));
 goTo(q,tx,ty,press)}
function gk(q){const t=q.t,d=t.d,gx=d>0?10:W-10;if(q.fr)return move(q,0,0);
 if(ball.h===q){if((q.hold+=DT)>50){const dy=[-.6,0,.6][Math.random()*3|0],n=Math.hypot(1,dy);kick(q,d/n,dy/n,9,4,0,1);q.hold=0}return move(q,0,0)}
 q.hold=0;
 if(inPA(t,ball.x,ball.y)&&!(ball.h&&ball.h.t===t)){const tg=ball.h||ball,dx=tg.x-q.x,dy=tg.y-q.y,di=Math.hypot(dx,dy);
  if(di<34*GJ&&!q.sl&&!q.jmp&&!q.tk&&!ball.h&&ball.z<60*GJ){const f0=dx*d>0?dx:0,m0=Math.hypot(f0,dy)||1;q.fx=f0/m0;q.fy=dy/m0;q.turn=0;q.sl=14;q.dvf=1;q.jmp=16;q.jt='A';q.tk=40;q.jh=Math.max(4,Math.min(60*GJ,ball.z))}
  return move(q,Math.abs(dx)>2?dx:0,Math.abs(dy)>2?dy:0)}
 let ty=ball.y;
 if(!ball.h&&ball.vx*d<-HV*DT){const tt=(gx-ball.x)/ball.vx;if(tt>0&&tt<240/DT)ty=ball.y+ball.vy*tt}
 ty=Math.max(GY-GW/2-6,Math.min(GY+GW/2+6,ty));
 const tx=gx+d*Math.min(30,Math.abs(ball.x-gx)*.1);const dx=tx-q.x,dy=ty-q.y;move(q,Math.abs(dx)>2?dx:0,Math.abs(dy)>2?dy:0)}
function restart(t,x,y,m,who){rpBuf.length=0;let q=null,bd=1e9;for(const p of t.p){if(!p.i||p.off)continue;const d=Math.hypot(p.x-x,p.y-y);if(d<bd){bd=d;q=p}}
 if(m=='GOAL KICK')q=t.p[0];
 if(who)q=who;
 const a=m=='THROW IN'?(y<GY?2:6):m=='CORNER KICK'?(x<W/2?(y<GY?1:7):(y<GY?3:5)):(m=='FREE KICK'||m=='PK'?(t.d>0?0:4):(x<W/2?0:4));
 q.x=x;q.y=y;q.vx=q.vy=0;q.cd=0;q.th=0;q.a=q.na=a;q.turn=0;q.fx=Math.cos(a*Math.PI/4);q.fy=Math.sin(a*Math.PI/4);
 const old=ball.h,ux0=W/2-x,uy0=GY-y,un=Math.hypot(ux0,uy0)||1;for(const p of P){if(p!==q&&(p===old||Math.hypot(p.x-x,p.y-y)<30)){p.x=x+ux0/un*50;p.y=y+uy0/un*50;p.vx=p.vy=0}}
 ball.h=q;ball.last=q;ball.vx=ball.vy=ball.vz=ball.z=0;spc=null;gkw=m=='GOAL KICK'?q:null;
 if(m=='THROW IN')spc={type:m,q,t:0,ax:Math.max(20,Math.min(W-20,x+t.d*80)),ay:y<GY?y+80:y-80};else if(m=='CORNER KICK')spc={type:m,q,t:0,ax:x<W/2?100:W-100,ay:GY};else if(m=='FREE KICK'){const gx=t.d>0?W:0;spc={type:m,q,t:0,ax:gx,ay:GY,L:Math.min(580,Math.hypot(gx-x,GY-y))}}else if(m=='PK')spc={type:m,q,t:0,ax:0,ay:0};
 show(m,50)}
function bounds(){const b=ball,lt=b.last?b.last.t:T[0];
 if(b.x<0||b.x>W){
  const left=b.x<0,def=T.find(t=>left?t.d>0:t.d<0),sc=T[1-def.id];
  const dy=Math.abs(b.y-GY);if(!b.h&&((Math.abs(dy-GW/2)<2.5&&b.z<GH)||(dy<GW/2&&b.z>=GH&&b.z<GH+5))){b.x=left?1:W-1;b.vx*=-.6;if(b.z>=GH)b.vz=-Math.abs(b.vz)*.5;b.vy*=.8;return}
  if(Math.abs(b.y-GY)<GW/2&&b.z<GH){score[sc.id]++;pend=def;ev('c','goal');show('GOAL!!',130);if(half>=2)gg=1;rpF=1;rpS=sc.id;b.vx=b.vy=0;return}
  if(wall){b.x=left?2:W-2;b.vx*=-.7}
  else if(lt===def)restart(sc,left?6:W-6,b.y<GY?6:H-6,'CORNER KICK');else restart(def,left?24:W-24,GY,'GOAL KICK')}
 else if(b.y<0||b.y>H){
  if(wall){b.y=b.y<0?2:H-2;b.vy*=-.7}else restart(T[1-lt.id],Math.max(10,Math.min(W-10,b.x)),b.y<0?6:H-6,'THROW IN')}}
function heelLift(q){ball.h=null;ball.last=q;ball.nt=null;ball.clr=0;ball.wf=0;ball.sp=0;ball.hl={q,f:0};
 ball.x=q.x+q.fx*9;ball.y=q.y+q.fy*6;ball.z=0;ball.vz=0;ball.vx=q.vx;ball.vy=q.vy;q.hj=30}
function ballStep(){const b=ball;
 if(b.hl&&!b.h){const h=b.hl,q=h.q,f0=h.f;h.f+=DT;
  /* 1フレーム目:動作開始 / 2フレーム目:かかとで蹴り上げ / 3〜29フレーム目:滞空・前進 / 30フレーム目:胸トラップでキャッチ */
  if(h.f<1){b.x=q.x+q.fx*9;b.y=q.y+q.fy*6;b.z=0;b.vx=q.vx;b.vy=q.vy}
  else{if(f0<1){b.x=q.x-q.fx*10;b.y=q.y-q.fy*6;b.vx=q.vx+q.fx*(26/27)*DT;b.vy=q.vy+q.fy*(16/27)*DT;q.kk=8}
   b.x+=b.vx;b.y+=b.vy;b.z=78*Math.sin(Math.PI*.85*Math.max(0,Math.min(1,(h.f-1)/28)))}
  if(D(q,b)>46){b.hl=null;b.vz=0}
  else if(h.f>=29){b.hl=null;b.vz=0;if(D(q,b)<24){b.z=0;b.h=q;b.last=q;q.th=0}}
  bounds();return}
 if(b.h){const h=b.h;b.hl=null;b.nt=null;b.clr=0;b.wf=0;b.x=h.x+h.fx*9;b.y=h.y+h.fy*6;b.z=0;b.vx=h.vx;b.vy=h.vy;b.vz=0;b.sp=0}
 else{
  if(b.sp){b.vx+=b.sp*b.vy;b.vy-=b.sp*b.vx;b.sp*=FSd;if(Math.abs(b.sp)<.0002*DT)b.sp=0}
  if(b.wf&&b.z>0){b.vx+=wind.x*WA*b.wf*DT*DT;b.vy+=wind.y*WA*b.wf*DT*DT}
  b.x+=b.vx;b.y+=b.vy;b.z+=b.vz;b.vz-=GD;
  if(b.z<=0){b.z=0;b.vz=Math.abs(b.vz)>1.2*TS*DT?-b.vz*.55:0}
  if(b.z){b.vx*=FAd;b.vy*=FAd}else{const v0=Math.hypot(b.vx,b.vy);if(v0>0){const ns=v0*Math.pow(.985,DT)-.02*DT*DT;if(ns<=0){b.vx=b.vy=0}else{const kf=ns/v0;b.vx*=kf;b.vy*=kf}}}if(b.z<=0){b.nt=null;b.clr=0;b.wf=0}}
 bounds()}
function pickup(){const b=ball;if(b.h)return;let best=null,bd=99;
 for(const q of P){if(q.cd||(q.fr&&!(q.stk=='rise'||q.slr))||(b.nt!=null&&q.t.id!==b.nt)||(b.hl&&!(!q.i&&q.jmp)))continue;const d=D(q,b);if((q.i?(b.z<13&&d<(q.trapR+(q.sl>0?6:0))):gkHit(q,b))&&d<bd){bd=d;best=q}}
 if(!best)return;const q=best,sp=Math.hypot(b.vx,b.vy),hum=q.t.hum&&q.t.ctl===q,bt=hum?cm[q.t.id]:0;
 if(q.i&&b.clr&&q!==b.last){q.fr=60;q.stm=60;q.stk='fall';q.cd=20;b.vx*=.05;b.vy*=.05;b.vz=4.2*TS*DT;b.clr=0;b.last=q}
 else if(q.i&&sp>12*HV*RS*DT&&q!==b.last){q.cd=12;b.vx*=.05;b.vy*=.05;b.vz=4.2*TS*DT;b.last=q}
 else if(hum&&q.i&&(bt&K.Y))kick(q,q.fx,q.fy,3.2,3,0);
 else if(hum&&q.i&&(bt&K.X))kick(q,q.fx,q.fy,5,0,0);
 else if(!q.i){if(q.jmp&&q.jt=='B'){kick(q,q.fx,q.fy,8,2.5,0,1);ev('c','punch')}else if(!q.jmp&&b.z<13&&((hum&&(bt&K.X))||(!hum&&sp<9*HV*RS*DT&&Math.random()<rp(.5)))){shoot(q,0,0,hum?((bt&K.d)?1:0)-((bt&K.u)?1:0):0)}else{b.h=q;b.last=q;q.hold=0;ev('c','catch')}}
 else if(sp<7.5*HV*RS*DT||Math.random()<rp(.2+q.tech*.3)){b.h=q;b.last=q;q.th=0}
 else{b.vx*=.35;b.vy*=.35;q.cd=8}}
function landing(){const b=ball;if(b.h||b.hl||b.z<3&&b.vz<.5*DT)return null;
 let x=b.x,y=b.y,z=b.z,vx=b.vx,vy=b.vy,vz=b.vz,sp=b.sp;
 for(let i=1;i<500*TR;i++){vx+=sp*vy;vy-=sp*vx;sp*=FSd;if(b.wf){vx+=wind.x*WA*b.wf*DT*DT;vy+=wind.y*WA*b.wf*DT*DT}x+=vx;y+=vy;z+=vz;vz-=GD;vx*=FAd;vy*=FAd;
  if(z<=0)return i>12*TR&&x>-20&&x<W+20&&y>-20&&y<H+20?{x,y}:null}
 return null}
function step(){if(NET.on&&NET.role=='view'){gstep();return}tick+=DT;
 for(let p=0;p<2;p++){const m=(NET.on&&NET.role=='server')?netIn(p):(mask(keys[p])|(p==0?padM|anB():0));ed[p]=m&~cm[p];rl[p]=cm[p]&~m;cm[p]=m}
 if(mode=='title'){if(LBopen)return;if(ed[0]&(K.S|K.A))start();else if(ed[0]&K.L)wall=!wall;else if(ed[0]&K.R)twoP=!twoP;return}
 if(mode=='end'){if(!NET.on&&(ed[0]&(K.S|K.A)))mode='title';return}
 if(mode=='pks'){pkStep();return}
 if(mode=='play'&&rpl){rplStep();return}
 if(mode=='play'){for(let p=0;p<(twoP?2:1);p++)if(ed[p]&K.S){const t=T[p];if(cm[p]&K.L)t.form=1;else if(cm[p]&K.R)t.form=2;else if(!NET.on)paused=!paused}if(paused)return}
 if(pause>0){if(msg!='HALF TIME'&&msg!='KICK OFF')lost+=DT;pause=Math.max(0,pause-DT);if(pause==0){if(rpF){rpF=0;if(startRpl())return}afterPause()}return}
 if(ko&&ball.h!==ko)ko=null;
 if(spc){if(ball.h!==spc.q)spc=null;else if((spc.t+=DT)>420){const q=spc.q;if(spc.type=='CORNER KICK')kickTo(q,spc.ax,spc.ay,5,300);else if(spc.type=='PK'||(spc.type=='FREE KICK'&&spc.L<420))shoot(q,0,0,0);else pass(q,0,0,0)}}if(gkw&&ball.h!==gkw)gkw=null;if(ko||spc||gkw)lost+=DT;else{const c0=clock;clock+=DT;if(half<2&&c0<HALF&&clock>=HALF){add=Math.max(1200,Math.min(1800,Math.round(lost*.6/60)*60));show('',80);return}if(clock>=HL()+add){halfEnd();return}}
 wind.t-=DT;if(wind.t<=0)newWind();wind.x+=(wind.tx-wind.x)*.003*DT;wind.y+=(wind.ty-wind.y)*.003*DT;
 ball.land=landing();const ref=ball.land||ball;
 for(const t of T){t.hum=t.id==0||twoP;
  t.ln=ball.land?t.p.filter(q=>q.i&&!q.off).sort((a,b)=>D(a,ball.land)-D(b,ball.land)).slice(0,3):[];
  if(t.hum){
   if(inPA(t,ball.x,ball.y))t.ctl=t.p[0];else if(ball.h&&ball.h.t===t&&ball.h.i)t.ctl=ball.h;else{let bd=1e9,bs=null;for(const q of t.p){if(!q.i||q.off)continue;const d=D(q,ref)-(q===t.ctl?15:0);if(d<bd){bd=d;bs=q}}t.ctl=bs}
   t.near=t.ctl.i?t.ctl:t.p.filter(q=>q.i&&!q.off).sort((a,b)=>D(a,ball)-D(b,ball))[0]}
  else{let bd=1e9;t.near=null;for(const q of t.p){if(!q.i||q.off)continue;const d=D(q,ball);if(d<bd){bd=d;t.near=q}}}}
 aiRoles();
 for(const q of P){if(q.off)continue;q.cd=dc(q.cd);q.tk=dc(q.tk);q.fr=dc(q.fr);q.slr=dc(q.slr);q.jmp=dc(q.jmp);if(q.ac)q.ac.n-=DT;q.kk=dc(q.kk);q.hj=dc(q.hj);q.bj=dc(q.bj);if(q.slp&&!q.sl){q.slp=0;q.fr=5;q.slr=5}
  if(q.bj>0&&!ball.h&&ball.z>5&&D(q,ball)<26&&ball.z<60+Math.sin((1-q.bj/40)*Math.PI)*26/.6){ball.hl=null;ball.h=q;ball.last=q;ball.clr=0;ball.nt=null;ball.wf=0;q.th=0}if(!q.fr){q.stn=0;q.stk=null}if(!q.i){if(q.jmp)q.jh=Math.max(4,Math.min(60*GJ,ball.z));else q.up=0;if(q.dvf&&q.sl<=0){q.dvf=0;q.fr=55;q.stm=55;q.stk='rise'}}
  if(q.sk){const h=ball.h;if(q.sk==2){if(q.sl>0||q.slr>0){const v=P.find(o=>o.i&&o.t!==q.t&&!(o.fr>0)&&!(o.hj>0||o.bj>0)&&D(q,o)<42);if(v){q.sk=0;slideStun(v)}}else q.sk=0}else if((q.sl>0||q.slr>0)&&h&&h.i&&h.t!==q.t&&!(spc&&spc.q===h)&&!(h.hj>0||h.bj>0)&&D(q,h)<42){q.sk=0;slideHit(q,h)}else if(!q.sl&&!q.slr)q.sk=0}
  if(!q.i)(q.t.hum&&q.t.ctl===q?humanGK(q):gk(q));else if(q.t.hum&&q.t.ctl===q){if(q.fr>0){q.ch=0;move(q,0,0)}else human(q)}else ai(q)}
 ballStep();touchCatch();pickup();rpRec();
 cam.x+=((ball.h?ball.h.x+ball.h.t.d*40:ball.x)-cam.x)*C1;cam.y+=(ball.y-cam.y)*C2;
 camClamp()}

/* ---- PK戦（延長でも決着しないとき）---- */
const pkHum=p=>p==0||twoP,pkSc=p=>pks?pks.res[p].filter(x=>x=='o').length:0,pkCl=v=>Math.max(-1,Math.min(1,v)),pkSel=()=>({c:0,r:0,ok:0,dl:0});
function pkBegin(){const s=pks;s.st=0;s.t=0;s.sel=[pkSel(),pkSel()];s.hid=[0,0];for(let p=0;p<2;p++)if(!pkHum(p))s.sel[p].dl=30+Math.random()*90;ev('m','PK')}
function startPK(){mode='pks';pks={st:0,t:0,n:[0,0],res:[[],[]],kt:0,sel:[],hid:[0,0],goal:0,win:-1,tl:900};pkBegin()}
function pkStep(){const s=pks;if(!s)return;
 if(s.st==0){s.t+=DT;
  for(let p=0;p<2;p++){const a=s.sel[p];
   if(pkHum(p)){const b=cm[p],e=ed[p];s.hid[p]=((b&K.L)&&(b&K.R))?1:0;
    if(!a.ok){a.c=pkCl(a.c+((e&K.r)?1:0)-((e&K.l)?1:0));a.r=pkCl(a.r+((e&K.d)?1:0)-((e&K.u)?1:0));if((e&K.A)&&!(b&(K.L|K.R)))a.ok=1}
    else if(e&K.B)a.ok=0}
   else if(!a.ok&&s.t>=a.dl){a.c=(Math.random()*3|0)-1;a.r=(Math.random()*3|0)-1;a.ok=1}}
  if(s.t>=s.tl)s.sel.forEach(a=>a.ok=1);
  if(s.sel[0].ok&&s.sel[1].ok){s.st=1;s.t=0;ev('k',3)}
  return}
 if(s.st==1){s.t+=DT;if(s.t>=36){const k=s.sel[s.kt],v=s.sel[1-s.kt],goal=!(k.c==v.c&&k.r==v.r);s.res[s.kt].push(goal?'o':'x');s.n[s.kt]++;s.goal=goal?1:0;s.st=2;s.t=0;ev('c',goal?'goal':'catch')}return}
 if(s.st==2){s.t+=DT;if(s.t>=110)pkNext();return}
 if(s.st==3){s.t+=DT;if(s.t>=150){mode='end';ev('m','FULL TIME')}}}
function pkNext(){const s=pks,a=pkSc(0),b=pkSc(1);
 if(s.n[0]==s.n[1]&&s.n[0]>=5&&a!=b){s.win=a>b?0:1;s.st=3;s.t=0;return}
 s.kt=s.n[0]<=s.n[1]?0:1;pkBegin()}
const pkPack=()=>{const s=pks;return{st:s.st,t:Math.round(s.t*10)/10,n:s.n,r:[s.res[0].join(''),s.res[1].join('')],kt:s.kt,sel:s.sel.map(a=>[a.c,a.r,a.ok]),hid:s.hid,goal:s.goal,win:s.win,tl:s.tl}};
const pkUnpack=o=>({st:o.st,t:o.t,n:o.n,res:o.r.map(x=>x.split('').filter(Boolean)),kt:o.kt,sel:o.sel.map(a=>({c:a[0],r:a[1],ok:a[2]})),hid:o.hid,goal:o.goal,win:o.win,tl:o.tl});
function pkBall(x,y,sz,rot){if(!BALL)BALL=mkBall2();g.imageSmoothingEnabled=false;g.save();g.translate(x,y);g.rotate(rot);g.drawImage(BALL[0],-sz/2,-sz/2,sz,sz);g.restore();g.drawImage(BALL[1],x-sz/2,y-sz/2,sz,sz)}
function pkDraw(){const s=pks;if(!s)return;
 const GX=Math.round(VW/2-91.5),GT=40,CW=61,CH=24,GWd=CW*3,GB=GT+CH*3,cX=c=>GX+(c+1)*CW+CW/2,cY=r=>GT+(r+1)*CH+CH/2,kt=s.kt,kp=1-kt,TC=['#2f6bff','#ff8a1f'];
 const sky=g.createLinearGradient(0,0,0,GB);sky.addColorStop(0,'#070b16');sky.addColorStop(1,'#1b2a52');g.fillStyle=sky;g.fillRect(0,0,VW,GB);
 const gr=g.createLinearGradient(0,GB,0,VH);gr.addColorStop(0,'#2a8339');gr.addColorStop(1,'#1d6a2e');g.fillStyle=gr;g.fillRect(0,GB,VW,VH-GB);
 for(let i=0;i<6;i++){g.fillStyle='rgba(255,255,255,.05)';g.fillRect(0,GB+i*i*3+ (i%2)*0,VW,i*2+2)}
 g.fillStyle='rgba(235,240,255,.12)';g.fillRect(GX,GT,GWd,GB-GT);
 g.strokeStyle='rgba(255,255,255,.14)';g.lineWidth=.5;for(let x=GX;x<=GX+GWd;x+=6){g.beginPath();g.moveTo(x,GT);g.lineTo(x,GB);g.stroke()}for(let y=GT;y<=GB;y+=6){g.beginPath();g.moveTo(GX,y);g.lineTo(GX+GWd,y);g.stroke()}
 g.strokeStyle='rgba(255,255,255,.4)';g.lineWidth=.7;g.setLineDash([2,2]);for(let i=1;i<3;i++){g.beginPath();g.moveTo(GX+i*CW,GT);g.lineTo(GX+i*CW,GB);g.moveTo(GX,GT+i*CH);g.lineTo(GX+GWd,GT+i*CH);g.stroke()}g.setLineDash([]);
 g.fillStyle='#fff';g.fillRect(GX-3,GT-3,GWd+6,3);g.fillRect(GX-3,GT-3,3,GB-GT+3);g.fillRect(GX+GWd,GT-3,3,GB-GT+3);
 g.fillStyle='rgba(255,255,255,.55)';g.fillRect(0,GB,VW,1);g.beginPath();g.ellipse(VW/2,172,3,1.4,0,0,6.3);g.fill();
 // keeper
 const kv=s.sel[kp]||pkSel(),u=s.st==0?0:s.st==1?Math.min(1,s.t/30):1,kx=VW/2+(cX(kv.c)-VW/2)*u*.92,ky=GB-(GB-Math.min(GB,cY(kv.r)+14))*u,sc=.9;
 g.save();g.imageSmoothingEnabled=false;g.translate(kx,ky+(s.st==0?Math.sin(tick*.2):0));g.scale(sc,sc);g.translate(0,-26);g.rotate(kv.c*.9*u);g.translate(0,26);
 g.drawImage(u>0?spr('PKd'+kp,()=>mkFig(kp,0,1,'f','idle','up')):spr('PKi'+kp,()=>mkFig(kp,0,1,'f','idle','out')),-32,-60);g.restore();
 // kicker (back view)
 g.save();g.imageSmoothingEnabled=false;g.translate(VW/2-16,196);g.scale(.85,.85);g.drawImage(spr('PKb'+kt+(s.st==1&&s.t<14?'k':''),()=>mkFig(kt,1,0,'b',(s.st==1&&s.t<14)?'kick':'idle','auto')),-32,-60);g.restore();
 // ball
 const tx0=VW/2,ty0=172,K0=s.sel[kt]||pkSel(),tgx=cX(K0.c),tgy=cY(K0.r);
 if(s.st==0)pkBall(tx0,ty0,9,0);
 else if(s.st==1){const p=Math.min(1,s.t/30);pkBall(tx0+(tgx-tx0)*p,ty0+(tgy-ty0)*p-Math.sin(Math.PI*p)*12,9-3*p,p*14)}
 else if(s.goal)pkBall(tgx,tgy,6,14);
 else{const p=Math.min(1,s.t/18);pkBall(tgx,tgy+(GB-4-tgy)*p,6,14+p*4)}
 // cursors
 for(let p=0;p<2;p++){const a=s.sel[p];if(!a)continue;const kick=p==kt,col=kick?'#58e05a':'#ff4a4a',show=s.st==0?(pkHum(p)&&!s.hid[p]&&(!NET.on||NET.slot==p)):true;if(!show)continue;
  const x=GX+(a.c+1)*CW,y=GT+(a.r+1)*CH,pu=.5+.5*Math.sin(tick*.2),ins=kick?1.5:4;
  g.save();g.shadowColor=col;g.shadowBlur=6;g.fillStyle=col;g.globalAlpha=s.st==0?(a.ok?.4:.12+.1*pu):.3;g.fillRect(x+ins,y+ins,CW-ins*2,CH-ins*2);g.globalAlpha=1;g.strokeStyle=col;g.lineWidth=1.8;g.strokeRect(x+ins,y+ins,CW-ins*2,CH-ins*2);g.restore()}
 // scoreboard
 g.save();g.font='8px DotGothic16,sans-serif';
 g.fillStyle='rgba(5,10,30,.72)';g.fillRect(0,0,VW,32);g.fillStyle='#9fb0d8';g.fillRect(0,32,VW,1);
 const slots=Math.max(5,Math.max(s.n[0],s.n[1])+(s.st>=3?0:1)),off=Math.max(0,slots-10);
 for(let p=0;p<2;p++){const y=12+p*14;g.fillStyle=TC[p];g.fillRect(6,y-8,3,9);if(s.kt==p&&s.st<3)tx('▶',12,y,'#ffe14a');tx(T[p].n,22,y,'#fff');
  for(let i=off;i<slots;i++){const r=s.res[p][i],ch=r=='o'?'○':r=='x'?'×':'・';tx(ch,70+(i-off)*13,y,r=='o'?TC[p]:r=='x'?'#ff6b6b':'#6b7aa8')}
  tx(String(pkSc(p)),214,y,'#fff')}
 tx('PK戦',VW-6,12,'#ffe14a','right');if(slots>5)tx('サドンデス',VW-6,26,'#ff6b6b','right');
 // role labels
 const lab=(x,al,txt,col,p)=>{tx(txt,x,134,col,al);tx(T[p].n,x,146,'#fff',al);if(s.st==0&&pkHum(p))tx(s.sel[p].ok?'決定':'選択中',x,158,s.sel[p].ok?'#ffe14a':'#9fb0d8',al);else if(s.st==0)tx('COM',x,158,'#9fb0d8',al)};
 lab(8,'left','キッカー','#58e05a',kt);lab(VW-8,'right','キーパー','#ff4a4a',kp);
 if(s.st==0)tx('のこり '+Math.max(0,Math.ceil((s.tl-s.t)/60)),VW/2,126,'#9fb0d8','center');
 if(s.st>=2&&s.st<3){g.font='16px DotGothic16,sans-serif';tx(s.goal?'GOAL!!':'SAVE!',VW/2,140,s.goal?'#ffe14a':'#7fe0ff','center')}
 if(s.st==3){g.font='16px DotGothic16,sans-serif';tx(T[s.win].n+' の勝ち',VW/2,140,'#ffe14a','center')}
 g.font='8px DotGothic16,sans-serif';
 if(s.st==0&&(!NET.on||NET.slot>=0))tx('十字:コース  A:決定  B:取消  L+R:カーソルを隠す',VW/2,VH-4,'#fff','center');
 g.restore()}

/* ---- ゴールのリプレイ（スロー）---- */
function rpPack(){return{p:P.map(q=>[q.x,q.y,q.vx,q.vy,q.fx,q.fy,q.sl|0,q.fr|0,q.stk||null,q.stm|0,q.kk|0,q.jmp|0,q.jh||0,q.up?1:0,q.dvf?1:0,(q.ac&&q.ac.n>0)?{t:q.ac.t,n:q.ac.n,d:q.ac.d}:null,q.gs|0,q.off?1:0,q.yc|0,q.hj|0,q.bj|0]),b:[ball.x,ball.y,ball.z,ball.vx,ball.vy,ball.sp,P.indexOf(ball.h),P.indexOf(ball.last)]}}
function rpRec(){rpAcc+=DT;if(rpAcc>=2){rpAcc-=2;rpBuf.push(rpPack());if(rpBuf.length>RPN)rpBuf.shift()}}
function rpApply(a,c,k){const L=(u,v)=>Math.abs(v-u)>250?v:u+(v-u)*k;
 P.forEach((q,i)=>{const s=a.p[i],e=c.p[i];q.x=L(s[0],e[0]);q.y=L(s[1],e[1]);q.vx=s[2];q.vy=s[3];q.fx=s[4];q.fy=s[5];q.sl=s[6];q.fr=s[7];q.stk=s[8];q.stm=s[9];q.kk=s[10];q.jmp=s[11];q.jh=s[12];q.up=s[13];q.dvf=s[14];q.ac=s[15]?{t:s[15].t,n:s[15].n,d:s[15].d}:null;q.gs=s[16];q.off=s[17];q.yc=s[18];q.hj=s[19];q.bj=s[20]});
 const x=a.b,y=c.b;ball.x=L(x[0],y[0]);ball.y=L(x[1],y[1]);ball.z=x[2]+(y[2]-x[2])*k;ball.vx=x[3];ball.vy=x[4];ball.sp=x[5];ball.h=P[x[6]]||null;ball.last=P[x[7]]||null}
function startRpl(){if(rpBuf.length<20)return false;rpl={f:rpBuf.slice(),i:0,real:rpPack()};rpOn=true;return true}
function afterPause(){if(gg){gg=0;gold=1;pend=null;mode='end';ev('m','FULL TIME');return}if(pend){reset(pend);pend=null}else if(pfk){const p=pfk;pfk=null;setPiece(p)}}
function rplEnd(){rpApply(rpl.real,rpl.real,0);rpl=null;rpOn=false;rpBuf.length=0;EVQ=[];afterPause()}
function rplStep(){const r=rpl;tick+=DT;
 for(let p=0;p<2;p++)if((ed[p]&K.S)&&(T[rpS].hum?p==rpS:p==0)){rplEnd();return}
 r.i+=RPS;const n=r.f.length-1;if(r.i>=n+8){rplEnd();return}
 const i=Math.min(n,Math.floor(r.i)),jj=Math.min(n,i+1);rpApply(r.f[i],r.f[jj],i>=n?0:r.i-i);
 cam.x+=(ball.x-cam.x)*C1;cam.y+=(ball.y-cam.y)*C2;
 camClamp()}
function rplTag(){g.save();g.font='8px DotGothic16,sans-serif';g.strokeStyle='rgba(255,80,80,.7)';g.lineWidth=1.2;g.strokeRect(1,PRT+1,VW-2,PRH-2);if((tick>>4)&1)tx('● REPLAY  スロー',6,PRT+12,'#ff6b6b');tx('STARTでスキップ',VW-6,VH-6,'#fff','right');g.restore()}
function tx(s,x,y,c,al){g.textAlign=al||'left';g.fillStyle='#000';g.fillText(s,x+1,y+1);g.fillStyle=c||'#fff';g.fillText(s,x,y)}
function pPath(pts,close){g.beginPath();pts.forEach((p,i)=>{const q=pj(p[0],p[1]);if(i)g.lineTo(q[0],q[1]);else g.moveTo(q[0],q[1])});if(close)g.closePath()}
function field(){
 g.fillStyle='#0e1a2c';g.fillRect(0,0,VW,VH);
 g.save();g.beginPath();g.rect(0,PRT,VW,PRH);g.clip();
 // 芝のストライプ：幅24px x 64本（外周込み。ピッチ内56本）。ハーフラインを境に左右対称に濃淡が切り替わる
 for(let k=0;k<64;k++){const x0=-M+k*STRIPE,idx=Math.floor(Math.abs(k+.5-32));g.fillStyle=idx%2?'#31963f':'#1f6b2b';pPath([[x0,-M],[x0+STRIPE+.6,-M],[x0+STRIPE+.6,H+M],[x0,H+M]],1);g.fill()}
 const sh=g.createLinearGradient(0,PRT,0,PRT+PRH);sh.addColorStop(0,'rgba(0,10,30,.26)');sh.addColorStop(.5,'rgba(0,0,0,0)');sh.addColorStop(1,'rgba(255,255,255,.05)');g.fillStyle=sh;g.fillRect(0,PRT,VW,PRH);
 g.shadowColor='#ffe14a';g.shadowBlur=6;g.strokeStyle='rgba(255,255,255,.72)';g.lineWidth=1.15;
 pPath([[0,0],[W,0],[W,H],[0,H]],1);g.stroke();
 pPath([[W/2,0],[W/2,H]]);g.stroke();
 g.shadowColor='#2b4a8c';
 {const c=[];for(let i=0;i<48;i++){const a=i/48*Math.PI*2;c.push([W/2+CR*Math.cos(a),GY+CR*Math.sin(a)])}pPath(c,1);g.stroke()}
 for(const s of[0,1]){const x1=s?W-PD:0,x2=s?W:PD,y1=GY-PH,y2=GY+PH,gx1=s?W-GA:0,gx2=s?W:GA;
  pPath([[x1,y1],[x2,y1],[x2,y2],[x1,y2]],1);g.stroke();
  pPath([[gx1,GY-GAH],[gx2,GY-GAH],[gx2,GY+GAH],[gx1,GY+GAH]],1);g.stroke();
  const sp=pj(s?W-128:128,GY);g.fillStyle='rgba(255,255,255,.8)';g.beginPath();g.ellipse(sp[0],sp[1],1.6,.9,0,0,6.3);g.fill();
  drawGoal(s)}
 {const cp=pj(W/2,GY);g.fillStyle='rgba(255,255,255,.8)';g.beginPath();g.ellipse(cp[0],cp[1],1.8,1,0,0,6.3);g.fill()}
 if(wall){g.strokeStyle='rgba(142,164,216,.65)';g.shadowColor='#8ea4d8';g.lineWidth=2;pPath([[-3,-3],[W+3,-3],[W+3,H+3],[-3,H+3]],1);g.stroke()}
 g.restore();
 fieldFx();
}
function fieldFx(){
 g.save();g.beginPath();g.rect(0,PRT,VW,PRH);g.clip();g.globalCompositeOperation='screen';
 const T0=PRT,B0=PRT+PRH;
 for(let y=T0+8;y<T0+56;y+=7)for(let x=5;x<46;x+=7){const a=(1-(x-5)/60)*.18;g.fillStyle=`rgba(255,255,255,${a})`;g.fillRect(x,y,1.2,1.2)}
 for(let y=B0-56;y<B0-8;y+=7)for(let x=VW-46;x<VW-5;x+=7){const a=((x-(VW-46))/55)*.18;g.fillStyle=`rgba(255,255,255,${a})`;g.fillRect(x,y,1.2,1.2)}
 const slide=(tick%180)/180,pul=.18+.05*Math.sin(tick*.06);
 const slash=(pts,color,alpha)=>{g.beginPath();g.moveTo(pts[0][0],pts[0][1]);for(let i=1;i<pts.length;i++)g.lineTo(pts[i][0],pts[i][1]);g.closePath();g.fillStyle=color;g.globalAlpha=alpha;g.fill();g.globalAlpha=1};
 slash([[0,T0+72],[0,T0+54],[26,T0+12],[31,T0+12],[10,T0+54]],'#9fb0d8',pul);
 slash([[VW,B0-72],[VW,B0-54],[VW-26,B0-12],[VW-31,B0-12],[VW-10,B0-54]],'#9fb0d8',.18+.05*Math.sin(tick*.06+1));
 g.strokeStyle='rgba(255,255,255,.35)';g.lineWidth=.7;
 g.beginPath();g.moveTo(3,T0+1);g.lineTo(VW-3,T0+1);g.moveTo(3,B0-2);g.lineTo(VW-3,B0-2);g.stroke();
 const hx=4+slide*(VW-12);g.strokeStyle='rgba(255,255,255,.55)';g.shadowColor='#ffe14a';g.shadowBlur=5;g.beginPath();g.moveTo(hx,T0+1);g.lineTo(Math.min(VW-4,hx+10),T0+1);g.stroke();
 g.restore();
}
function selectionFx(){if(rpOn)return;
 g.save();g.lineWidth=1.25;
 for(const t of T){const q=t.ctl;if(!t.hum||!q||q.off)continue;const x=sx(q.x,q.y),y=sy(q.y),c=t.id?'#7fe08a':'#2f6bff',p=1+Math.sin(tick*.16)*.8,ay=y-37;
  g.strokeStyle=c;g.fillStyle='rgba(5,10,30,.95)';g.shadowColor=c;g.shadowBlur=9;
  // Floating double-chevron points down at the controlled player.
  g.beginPath();g.moveTo(x-7,ay-7);g.lineTo(x,ay-12-p);g.lineTo(x+7,ay-7);g.lineTo(x+3,ay-7);g.lineTo(x,ay-10-p);g.lineTo(x-3,ay-7);g.closePath();g.fill();g.stroke();
  g.beginPath();g.moveTo(x-4,ay-2);g.lineTo(x,ay+2);g.lineTo(x+4,ay-2);g.stroke();
 }
 g.restore();
}
function drawP(q){const x=sx(q.x,q.y),y=sy(q.y),f=Math.hypot(q.vx,q.vy)>.4&&((tick>>3)&1);
 if(!q.ns){g.fillStyle='rgba(0,0,0,.28)';g.beginPath();g.ellipse(x,y,5.5,2.2,0,0,6.3);g.fill()}
 if(q.sl){g.fillStyle=q.t.c;g.fillRect(x-6,y-5,12,4);g.fillStyle='#f0c8a0';g.beginPath();g.arc(x+(q.fx>0?8:-8),y-4,2.4,0,6.3);g.fill();return}
 g.fillStyle='#f4f4f4';g.fillRect(x-3,y-5,2,f?4:5);g.fillRect(x+1,y-5,2,f?5:4);
 g.fillStyle=q.i?q.t.c:'#e8d838';g.fillRect(x-3.5,y-12,7,7);
 g.fillStyle='#f0c8a0';g.beginPath();g.arc(x,y-14.5,2.7,0,6.3);g.fill();g.fillStyle='#222';g.beginPath();g.arc(x,y-15.4,2.7,3.14,6.3);g.fill();
}
function lsr(t,x,y=11){['L','S','R'].forEach((c,i)=>{const a=(t.form==1&&c=='L')||(t.form==2&&c=='R')||(t.form==0&&c=='S');tx(c,x+i*8,y,a?'#ffe14a':'#6b7aa8')})}
function hud(){
 g.save();g.font='7px DotGothic16,sans-serif';
 g.fillStyle='#050a1e';g.fillRect(0,0,VW,PRT);
 const rail=g.createLinearGradient(0,0,VW,0);rail.addColorStop(0,'#2f6bff');rail.addColorStop(.5,'#9fb0d8');rail.addColorStop(1,'#ff8a1f');g.fillStyle=rail;g.fillRect(0,PRT-1,VW,1);
 g.fillStyle=T[0].c;g.fillRect(4,3,3,9);tx(T[0].n,10,11,'#9fb0d8');lsr(T[0],44,11);
 const et=half>=2,L=HL(),ex=!et&&clock>=L,s=Math.max(0,Math.ceil((L-clock)/60)),tm=ex?'ADD TIME':(et?'EX ':'')+String(Math.floor(s/60)).padStart(2,'0')+':'+String(s%60).padStart(2,'0');
 const pulse=1+Math.max(0,Math.sin(tick*.15))*.35;g.save();g.shadowColor='#2f6bff';g.shadowBlur=4*pulse;tx(String(score[0]),92,12,'#2f6bff','center');g.shadowColor='#ff8a1f';tx(String(score[1]),120,12,'#ff8a1f','center');g.restore();tx(':',106,12,'#fff','center');
 g.fillStyle=T[1].c;g.fillRect(134,3,3,9);tx(T[1].n,140,11,'#ff8a1f');lsr(T[1],174,11);
 tx(tm,204,12,ex?'#ff6b6b':et?'#ffb000':'#fff');
 // ミニマップ（左下）
 const mx=6,my=18,mw=44,mh=21;
 g.fillStyle='rgba(16,48,26,.8)';g.fillRect(mx,my,mw,mh);g.strokeStyle='#8ea4d8';g.lineWidth=.8;g.strokeRect(mx+.5,my+.5,mw-1,mh-1);
 g.strokeStyle='rgba(74,138,90,.7)';g.lineWidth=.55;g.beginPath();g.moveTo(mx+mw/2,my);g.lineTo(mx+mw/2,my+mh);g.stroke();
 for(const q of P){if(q.off)continue;g.fillStyle=q.t.id===0?'#2f6bff':'#ff8a1f';g.fillRect(mx+1+q.x/W*(mw-3),my+1+q.y/H*(mh-3),1.5,1.5)}
 g.fillStyle='#fff';g.shadowColor='#fff';g.shadowBlur=3;g.fillRect(mx+1+ball.x/W*(mw-3),my+1+ball.y/H*(mh-3),2,2);g.shadowBlur=0;
 // 名前枠：最後に触れた選手のチームカラー
 const o=ball.h||ball.last;if(o){const edge=o.t.id?'#ff8a1f':'#2f6bff',x=56,y=22,w=144,h=12;
  g.fillStyle='rgba(5,10,30,.95)';g.fillRect(x,y,w,h);g.save();g.strokeStyle=edge;g.shadowColor=edge;g.shadowBlur=4;g.lineWidth=1.2;g.strokeRect(x+.6,y+.6,w-1.2,h-1.2);g.restore();
  g.fillStyle=edge;g.fillRect(x+4,y+3,2,6);tx(String(o.no).padStart(2,'0'),x+17,y+9,edge,'center');tx(o.nm,x+72,y+9,'#fff','center');
  if(o.yc){const card=o.off||o.yc>=2?'#e03030':'#ffd400';g.fillStyle=card;g.fillRect(x+w-11,y+2,5,8);g.strokeStyle='rgba(255,255,255,.8)';g.lineWidth=.35;g.strokeRect(x+w-11.5,y+1.5,6,9)}
 }
 g.restore();
}
const tmE=document.getElementById('tm'),b2=document.getElementById('b2'),bw=document.getElementById('bw'),bl=document.getElementById('bl'),pmE=document.getElementById('pm'),pf=[0,1,2].map(i=>document.getElementById('pf'+i));
function drawGoal(s){const x0=s?W:0,o=s?1:-1,dp=16,hw=GW/2,P=(x,y,z)=>[sx(x,y),sy(y)-z*.6],Lp=(p,q,t)=>[p[0]+(q[0]-p[0])*t,p[1]+(q[1]-p[1])*t];
 const a=P(x0,GY+hw,0),at=P(x0,GY+hw,GH),b=P(x0,GY-hw,0),bt=P(x0,GY-hw,GH),ab=P(x0+o*dp,GY+hw,0),abt=P(x0+o*dp,GY+hw,GH*.8),bb=P(x0+o*dp,GY-hw,0),bbt=P(x0+o*dp,GY-hw,GH*.8);
 const poly=(...p)=>{g.beginPath();g.moveTo(p[0][0],p[0][1]);for(let i=1;i<p.length;i++)g.lineTo(p[i][0],p[i][1]);g.closePath()},ln=(p,q)=>{g.beginPath();g.moveTo(p[0],p[1]);g.lineTo(q[0],q[1]);g.stroke()};
 g.fillStyle='rgba(235,240,255,.15)';g.strokeStyle='rgba(255,255,255,.55)';g.lineWidth=.6;
 for(const f of[[bb,bbt,abt,ab],[b,bt,bbt,bb],[bt,at,abt,bbt],[a,at,abt,ab]]){poly(...f);g.fill()}
 for(let i=1;i<6;i++){const t=i/6;ln(Lp(bb,ab,t),Lp(bbt,abt,t));ln(Lp(bt,at,t),Lp(bbt,abt,t))}
 for(let i=1;i<4;i++){const t=i/4;ln(Lp(bb,bbt,t),Lp(ab,abt,t));ln(Lp(b,bb,t),Lp(bt,bbt,t))}
 g.strokeStyle='#fff';g.lineWidth=1;for(const[p,q]of[[bb,bbt],[ab,abt],[bbt,abt],[bt,bbt],[at,abt],[b,bb],[a,ab],[bb,ab]])ln(p,q);
 g.lineWidth=2.4;ln(a,at);ln(b,bt);ln(at,bt)}
const PS=1.5;
function drawP2(q){const x=sx(q.x,q.y),y=sy(q.y),sp=Math.hypot(q.vx,q.vy),run=sp>.4;
 q.ph=(q.ph||0)+sp*.2;const ph=q.ph,face=q.fx<-.2?-1:1,back=q.fy<-.6&&Math.abs(q.fx)<.6,front=q.fy>.6&&Math.abs(q.fx)<.6;
 const cel=mode=='play'&&pause>0&&msg=='GOAL!!'&&pend&&q.t!==pend,bob=cel?Math.abs(Math.sin(tick*.22))*5:0;
 const shirt=q.i?q.t.c:'#e8d838',shorts=q.t.id?'#23232b':'#f2f2f2',sock=q.i?q.t.c:'#3a7a46',skin='#f0c8a0',hair=['#2b2118','#6a4a2a','#c8a048'][q.no%3];
 if(!q.ns){g.fillStyle='rgba(0,0,0,.3)';g.beginPath();g.ellipse(x,y,7.5,3,0,0,6.3);g.fill()}
 g.save();g.translate(x,y-bob);g.scale(face*PS,PS);g.lineCap='round';
 const sl=q.sl>0&&!(q.ac&&q.ac.n>0);if(sl){g.translate(0,-2);g.rotate(-1.35)}
 const kk=q.kk>0?Math.sin((1-q.kk/12)*Math.PI):0;
 const leg=k=>{const a=ph+(k>0?0:Math.PI),s=Math.sin(a),c=Math.cos(a);let ax=run?s*4.2:k*1.1,ay=-1.2-(run?Math.max(0,c)*2.2:0);
  if(k>0&&kk){ax=1+kk*7;ay=-1.5-kk*3.5}
  const hx=k*1.3,hy=-8.2,kx=(hx+ax)/2+(run?1.3:.3),ky=(hy+ay)/2-.6;
  g.strokeStyle=shorts;g.lineWidth=3;g.beginPath();g.moveTo(hx,hy);g.lineTo(kx,ky);g.stroke();
  g.strokeStyle=sock;g.lineWidth=2.1;g.beginPath();g.moveTo(kx,ky);g.lineTo(ax,ay);g.stroke();
  g.fillStyle='#16161c';g.beginPath();g.ellipse(ax+.9,ay+.3,1.9,1.1,0,0,6.3);g.fill()};
 const arm=k=>{const a=ph+(k>0?Math.PI:0),sx0=k*3,sy0=-14.6;let ex=sx0+(run?Math.sin(a)*3:k*.6),ey=sy0+4.8;
  if(cel){ex=sx0+k*1.8;ey=sy0-6.5}
  const mx=(sx0+ex)/2+(cel?0:.8),my=(sy0+ey)/2;
  g.strokeStyle=shirt;g.lineWidth=2.3;g.beginPath();g.moveTo(sx0,sy0);g.lineTo(mx,my);g.stroke();
  g.strokeStyle=skin;g.lineWidth=1.7;g.beginPath();g.moveTo(mx,my);g.lineTo(ex,ey);g.stroke();
  g.fillStyle=q.i?skin:'#7fe08a';g.beginPath();g.arc(ex,ey,q.i?1.2:1.9,0,6.3);g.fill()};
 leg(-1);arm(-1);
 g.save();g.translate(0,-8.5);g.rotate(run?.12:0);g.translate(0,8.5);
 g.fillStyle=shirt;g.fillRect(-3.4,-15.8,6.8,7.8);g.beginPath();g.arc(-2.6,-14.8,1.5,0,6.3);g.arc(2.6,-14.8,1.5,0,6.3);g.fill();
 g.fillStyle='rgba(255,255,255,.28)';g.fillRect(-3.4,-12.6,6.8,1.3);
 g.fillStyle=shorts;g.fillRect(-3.3,-9,6.6,2.4);
 g.fillStyle=skin;g.fillRect(-.9,-17.4,1.8,1.8);g.beginPath();g.arc(.3,-19.4,3,0,6.3);g.fill();
 g.fillStyle=hair;g.beginPath();if(back)g.arc(.3,-19.4,3.1,0,6.3);else g.arc(.3,-19.6,3.1,Math.PI*1.02,Math.PI*1.98);g.fill();
 if(!back){g.fillStyle='#222';if(front){g.fillRect(-.9,-19.4,.7,.9);g.fillRect(1.3,-19.4,.7,.9)}else g.fillRect(1.5,-19.4,.8,.9)}
 g.restore();leg(1);arm(1);g.restore();
}
function slideStun(h){if(Math.random()<.15){h.fr=60;h.stm=60;h.stk='fall'}else{h.fr=70;h.stm=70;h.stk='trip'}}
function foulCall(q,h){q.yc=(q.yc||0)+1;const red=q.yc>=2;q.sl=0;q.slp=0;q.sk=0;
 if(red){q.off=1;q.fr=1e9;q.stk=null;q.vx=q.vy=0;q.x=q.y=-3000}
 pfk={team:h.t,x:h.x,y:h.y,pk:inPA(q.t,h.x,h.y),who:h};
 show((red?'RED CARD ':'YELLOW CARD ')+q.no+' '+q.nm,90)}
function setPiece(p){const t=p.team;
 if(p.pk){const gx=t.d>0?W:0,spot=gx-t.d*128,taker=[9,10,8,7,6].map(i=>t.p[i]).find(x=>x&&!x.off)||p.who;
  restart(t,spot,GY,'PK',taker);const gk=T[1-t.id].p[0];gk.x=gx-t.d*10;gk.y=GY;gk.vx=gk.vy=0;
  let k=0;for(const o of P){if(o===taker||!o.i||o.off)continue;o.x=gx-t.d*(PD+80);o.y=GY+((k++)-9)*28;o.vx=o.vy=0}}
 else{restart(t,p.x,p.y,'FREE KICK');for(const o of T[1-t.id].p){if(!o.i||o.off)continue;const dx=o.x-p.x,dy=o.y-p.y,d=Math.hypot(dx,dy)||1;if(d<80){o.x=p.x+dx/d*90;o.y=p.y+dy/d*90;o.vx=o.vy=0}}}}
function slideNB(q){q.tk=30;q.sl=30;q.sk=2;q.slp=1}
function slideHit(q,h){const pr=.6*(.8+.4*q.tech);if(Math.random()<pr){if(Math.random()<FSL&&Math.random()<.3){foulCall(q,h);return}ball.h=q;ball.last=q;h.cd=20;q.cd=0;q.th=0;slideStun(h)}}
function drawP3(q){
 const ox=Math.round(sx(q.x,q.y)),oy=Math.round(sy(q.y)),sp=Math.hypot(q.vx,q.vy),run=sp>.4*DT,a=q.ac&&q.ac.n>0?q.ac:null;
 q.ph=(q.ph||0)+sp*.16/DT;const fr=Math.floor(q.ph)&3;
 const face=a?(a.d>=0?1:-1):(q.fx<-.2?-1:1),back=!a&&q.fy<-.6&&Math.abs(q.fx)<.6,front=!a&&q.fy>.6&&Math.abs(q.fx)<.6;
 const cel=mode=='play'&&pause>0&&msg=='GOAL!!'&&pend&&q.t!==pend,stn=q.stn&&q.fr>0,gkp=!q.i;
 const shirt=q.i?q.t.c:'#e8d838',shorts=q.t.id?'#2a2a34':'#f2f2f2',sock=q.i?q.t.c:'#3a7a46',skin='#f0c8a0',hair=['#2b2118','#6a4a2a','#c8a048'][q.no%3],boot='#16161c';
 let lift=cel?Math.round(Math.abs(Math.sin(tick*.22))*5):0;
 if(a){const w=Math.sin((1-a.n/22)*Math.PI);lift=Math.round(w*(a.t=='ovh'?16:a.t=='dive'?9:a.t=='volley'?5:9))}
 let hd=-1;const lying=stn||(q.sl>0&&!a)||(a&&(a.t=='dive'||a.t=='ovh'));if(a&&a.t=='dive')hd=1;
 const R=(x,y,w,h,c)=>{g.fillStyle=c;g.fillRect(face>0?ox+x:ox-x-w,oy+y-lift,w,h)},RL=(x,y,w,h,c)=>R(hd<0?x:-x-w,y,w,h,c);
 g.fillStyle='rgba(0,0,0,.3)';g.fillRect(ox-6,oy-1,12,3);
 if(lying){
  RL(-14,-7,6,6,skin);RL(-14,-7,2,6,hair);RL(-14,-7,6,2,hair);
  RL(-8,-7,8,6,shirt);RL(-8,-4,8,1,'rgba(255,255,255,.3)');RL(-6,-3,6,2,skin);
  RL(0,-7,3,6,shorts);RL(3,-7,7,2,sock);RL(3,-4,7,2,sock);RL(10,-7,2,2,boot);RL(10,-4,2,2,boot);
  if(a&&a.t=='ovh'){RL(3,-13,7,2,sock);RL(10,-14,2,2,boot)}
  if(stn)for(let i=0;i<3;i++){const an=tick*.15+i*2.1;R(Math.round(Math.cos(an)*8)-1,Math.round(-16+Math.sin(an)*3),2,2,'#ffe14a')}
 }else{
  const F=[[3,0,-3,1],[1,0,-1,2],[-3,1,3,0],[-1,2,1,0]][fr],kk=q.kk>0,fa=kk?6:run?F[0]:1,fy=kk?3:run?F[1]:0,ba=run?F[2]:-1,by2=run?F[3]:0,bb=run&&(fr&1)?1:0,as=run?[-2,-1,2,1][fr]:0,up=cel||(a&&(a.t=='slam'||a.t=='lob'));
  const leg=(hx,ax,ay)=>{R(hx-1,-9,3,2,skin);R(hx+(ax>>1)-1,-8,2,2,sock);R(hx+ax-1,-7,2,5-ay,sock);R(hx+ax,-2-ay,4,2,boot)};
  const arm=(x,dx)=>{if(up){R(x,-29,2,5,skin);R(x,-24,2,5,shirt)}else{R(x+dx,-19+bb,2,3,shirt);R(x+dx,-16+bb,2,3,skin);if(gkp)R(x+dx-1,-15+bb,4,3,'#7fe08a')}};
  leg(-2,ba,by2);arm(-6,-as);
  R(-4,-12,8,3,shorts);R(-4,-20+bb,8,8,shirt);R(-4,-20+bb,2,8,'rgba(0,0,0,.18)');R(-4,-16+bb,8,1,'rgba(255,255,255,.3)');
  R(-1,-21+bb,2,1,skin);R(-2,-27+bb,6,6,skin);
  if(back)R(-2,-27+bb,6,6,hair);else{R(-2,-27+bb,6,2,hair);R(-2,-27+bb,1,4,hair);g.fillStyle='#222';if(front){R(-1,-24+bb,1,1,'#222');R(2,-24+bb,1,1,'#222')}else R(2,-24+bb,1,1,'#222')}
  leg(1,fa,fy);arm(4,as);
 }
}
const SPR={};let BALL=null;
function resetSprites(){for(const k in SPR)delete SPR[k];BALL=null}
function spr(k,f){return SPR[k]||(SPR[k]=f())}
function ol(c){const id=c.getImageData(0,0,64,64),d=id.data,o=new Uint8ClampedArray(d);
 for(let y=0;y<64;y++)for(let x=0;x<64;x++){const i=(y*64+x)*4;if(d[i+3]<8)for(const[nx,ny]of[[x-1,y],[x+1,y],[x,y-1],[x,y+1]])if(nx>=0&&ny>=0&&nx<64&&ny<64&&d[(ny*64+nx)*4+3]>200){o[i]=16;o[i+1]=16;o[i+2]=26;o[i+3]=255;break}}
 id.data.set(o);c.putImageData(id,0,0)}
function pal(tm,gk){return{shirt:gk?'#e8d838':T[tm].c,shorts:gk?'#25402b':tm?'#2a2a34':'#f2f2f2',sock:gk?'#3a7a46':T[tm].c,skin:'#f0c8a0',skd:'#cf9f78',bt:'#16161c',gl:'#7fe08a'}}
function mkFig(tm,hr,gk,vw,leg,arm){const cv=document.createElement('canvas');cv.width=cv.height=64;const c=cv.getContext('2d'),r=(x,y,w,h,k)=>{c.fillStyle=k;c.fillRect(x,y,w,h)},sh=(x,y,w,h)=>r(x,y,w,h,'rgba(0,0,0,.24)'),hi=(x,y,w,h)=>r(x,y,w,h,'rgba(255,255,255,.28)');
 const{shirt,shorts,sock,skin,skd,bt,gl}=pal(tm,gk),hc=['#2b2118','#6a4a2a','#c8a048'][hr],S=vw=='s';
 const F={idle:[2,0,-2,0],r0:[6,0,-6,2],r1:[2,0,-2,4],r2:[-6,2,6,0],r3:[-2,4,2,0],kick:[12,6,-3,0]}[leg],AS={idle:0,r0:-4,r1:-2,r2:4,r3:2,kick:0}[leg];
 const lg=(hx,ax,ay)=>{r(hx,47,6,5,skin);sh(hx,47,2,5);r(hx+(ax>>1),51,6,3,sock);r(hx+ax,53,6,4-ay,sock);r(hx+ax,55,6,1,'#fff');r(hx+ax,57-ay,S?9:6,3,bt);r(hx+ax,59-ay,S?9:6,1,'#3a3a46');r(hx+ax+2,57-ay,1,1,'#ddd')};
 const am=(x,dx)=>{r(x+dx,24,4,7,shirt);sh(x+dx,24,1,7);r(x+dx,31,4,8,skin);r(x+dx-(gk?1:0),39,4+(gk?2:0),4+(gk?2:0),gk?gl:skin)};
 const au=x=>{r(x,17,4,8,shirt);r(x,9,4,8,skin);r(x-1,5,6,5,gk?gl:skin)};
 const out=()=>{r(18,24,6,5,shirt);r(8,25,10,4,skin);r(4,24,5,6,gk?gl:skin);r(40,24,6,5,shirt);r(46,25,10,4,skin);r(55,24,5,6,gk?gl:skin)};
 if(S)lg(25,F[2],F[3]);else lg(26,0,F[1]);
 if(arm=='up')au(S?20:19);else if(arm=='auto')am(S?20:19,-AS);
 r(24,40,16,8,shorts);sh(24,40,4,8);r(31,42,2,6,'rgba(0,0,0,.2)');
 r(24,23,16,17,shirt);sh(24,23,4,17);hi(36,24,2,14);hi(24,31,16,3);
 r(30,20,5,4,skd);r(29,23,7,2,'rgba(255,255,255,.4)');
 if(vw=='b'){r(25,6,14,14,hc);hi(27,8,6,3);r(28,28,3,9,'#fff');r(34,28,3,9,'#fff')}
 else if(vw=='f'){r(25,6,14,14,skin);r(25,6,14,5,hc);r(25,6,3,9,hc);r(36,6,3,9,hc);r(28,12,3,3,'#fff');r(34,12,3,3,'#fff');r(29,13,2,2,'#222');r(35,13,2,2,'#222');r(28,10,3,1,hc);r(34,10,3,1,hc);r(31,15,2,2,skd);r(30,18,4,1,'#a55')}
 else{r(25,6,14,14,skin);r(25,6,14,4,hc);r(25,6,4,10,hc);r(37,9,2,2,hc);r(27,12,2,4,skd);r(33,12,4,4,'#fff');r(35,13,2,3,'#222');r(33,10,5,1,hc);r(39,14,1,3,skd);r(35,17,3,1,'#a55')}
 if(S)lg(33,F[0],F[1]);else lg(33,0,F[3]);
 if(arm=='up')au(S?40:41);else if(arm=='auto')am(S?40:41,AS);else out();
 ol(c);return cv}
function mkLie(tm,hr,gk,v){const cv=document.createElement('canvas');cv.width=cv.height=64;const c=cv.getContext('2d'),r=(x,y,w,h,k)=>{c.fillStyle=k;c.fillRect(x,y,w,h)},sh=(x,y,w,h)=>r(x,y,w,h,'rgba(0,0,0,.24)'),hi=(x,y,w,h)=>r(x,y,w,h,'rgba(255,255,255,.28)');
 const{shirt,shorts,sock,skin,skd,bt,gl}=pal(tm,gk),hc=['#2b2118','#6a4a2a','#c8a048'][hr];
 r(3,45,14,14,skin);r(3,45,5,14,hc);r(3,45,14,4,hc);r(12,49,3,3,'#fff');r(13,50,2,2,'#222');r(16,52,1,2,skd);r(9,50,2,4,skd);
 r(17,45,18,14,shirt);sh(17,55,18,4);hi(24,45,3,14);
 r(19,53,8,4,shirt);r(27,53,10,4,skin);r(36,52,5,6,gk?gl:skin);
 r(35,45,9,14,shorts);sh(35,55,9,4);
 if(v=='o'){r(44,38,6,8,skin);r(46,28,6,10,sock);r(46,31,6,1,'#fff');r(44,22,9,6,bt);r(44,47,12,5,skin);r(50,47,8,5,sock);r(58,46,5,7,bt)}
 else{r(44,46,6,6,skin);r(50,46,8,6,sock);r(50,48,8,1,'#fff');r(58,45,5,8,bt);r(44,53,6,6,skin);r(50,53,8,6,sock);r(50,55,8,1,'#fff');r(58,52,5,8,bt)}
 ol(c);return cv}
function mkBall2(){const mk=()=>{const cv=document.createElement('canvas');cv.width=cv.height=64;return cv},p=mk(),o=mk(),pc=p.getContext('2d'),oc=o.getContext('2d'),pi=pc.createImageData(64,64),oi=oc.createImageData(64,64);
 const pent=(cx,cy,R,rot)=>{const v=[];for(let i=0;i<5;i++){const a=rot+i*Math.PI*2/5;v.push([cx+Math.cos(a)*R,cy+Math.sin(a)*R])}return(x,y)=>{let s=0;for(let i=0;i<5;i++){const A=v[i],B=v[(i+1)%5];if((B[0]-A[0])*(y-A[1])-(B[1]-A[1])*(x-A[0])<0)s++}return s==0||s==5}};
 const Ps=[pent(32,32,11,-Math.PI/2)];for(let i=0;i<5;i++){const a=-Math.PI/2+i*Math.PI*2/5+Math.PI/5;Ps.push(pent(32+Math.cos(a)*31,32+Math.sin(a)*31,12,a+Math.PI))}
 for(let y=0;y<64;y++)for(let x=0;x<64;x++){const dx=x+.5-32,dy=y+.5-32,rr=Math.hypot(dx,dy),i=(y*64+x)*4;if(rr>31)continue;
  const k=Ps.some(f=>f(x,y)),c=k?26:255;pi.data[i]=c;pi.data[i+1]=c;pi.data[i+2]=k?34:255;pi.data[i+3]=255;
  if(rr>29){oi.data[i]=17;oi.data[i+1]=17;oi.data[i+2]=24;oi.data[i+3]=255}else{const t=(dx*.6+dy*.8)/30;oi.data[i+2]=40;oi.data[i+3]=t<.1?0:t<.5?36:78}}
 pc.putImageData(pi,0,0);oc.putImageData(oi,0,0);return[p,o]}
function mkBall(){const cv=document.createElement('canvas');cv.width=cv.height=64;const c=cv.getContext('2d'),id=c.createImageData(64,64),d=id.data;
 const pent=(cx,cy,R,rot)=>{const v=[];for(let i=0;i<5;i++){const a=rot+i*Math.PI*2/5;v.push([cx+Math.cos(a)*R,cy+Math.sin(a)*R])}return(x,y)=>{let s=0;for(let i=0;i<5;i++){const A=v[i],B=v[(i+1)%5];if((B[0]-A[0])*(y-A[1])-(B[1]-A[1])*(x-A[0])<0)s++}return s==0||s==5}};
 const Ps=[pent(32,32,11,-Math.PI/2)];for(let i=0;i<5;i++){const a=-Math.PI/2+i*Math.PI*2/5+Math.PI/5;Ps.push(pent(32+Math.cos(a)*31,32+Math.sin(a)*31,12,a+Math.PI))}
 for(let y=0;y<64;y++)for(let x=0;x<64;x++){const dx=x+.5-32,dy=y+.5-32,rr=Math.hypot(dx,dy),i=(y*64+x)*4;if(rr>31)continue;let col;if(rr>29)col=[17,17,24];else{const t=(dx*.6+dy*.8)/30;col=Ps.some(p=>p(x,y))?[26,26,34]:t<.1?[255,255,255]:t<.5?[222,227,236]:[184,192,206]}d[i]=col[0];d[i+1]=col[1];d[i+2]=col[2];d[i+3]=255}
 c.putImageData(id,0,0);return cv}
function drawP4(q){if(q.off)return;
 const ox=Math.round(sx(q.x,q.y)),oy=Math.round(sy(q.y)),sp=Math.hypot(q.vx,q.vy),run=sp>.4*DT,a=q.ac&&q.ac.n>0?q.ac:null;
 q.ph=(q.ph||0)+sp*.16/DT;if(run&&q.pf!==(Math.floor(q.ph)&3)&&(Math.floor(q.ph)&1)===0&&D(q,ball)<300)stepSnd();q.pf=Math.floor(q.ph)&3;
 const fr=Math.floor(q.ph)&3,tm=q.t.id,hr=q.no%3,gk=q.i?0:1,SC=.58;
 const face=a?(a.d>=0?1:-1):(q.fx<-.2?-1:1),vw=(!a&&q.fy<-.6&&Math.abs(q.fx)<.6)?'b':(!a&&q.fy>.6&&Math.abs(q.fx)<.6)?'f':'s';
 const cel=mode=='play'&&pause>0&&msg=='GOAL!!'&&pend&&q.t!==pend,stun=q.stk&&q.fr>0;
 let lift=cel?Math.round(Math.abs(Math.sin(tick*.22))*5):0;
 if(a){const w=Math.sin((1-a.n/22)*Math.PI);lift=Math.round(w*(a.t=='ovh'?16:a.t=='dive'?9:a.t=='volley'?5:9))}
 if(q.hj>0)lift=Math.round(Math.sin((1-q.hj/30)*Math.PI)*8);if(q.bj>0)lift=Math.round(Math.sin((1-q.bj/40)*Math.PI)*26);
 const blit=(cv,fl,lf,rot,ax)=>{g.save();g.translate(ox,oy-lf);if(rot)g.rotate(rot*fl);g.scale(fl*SC,SC);g.imageSmoothingEnabled=false;g.drawImage(cv,-(ax||32),-60);g.restore()};
 g.fillStyle='rgba(0,0,0,.3)';g.fillRect(ox-7,oy-1,14,3);
 const lie=v=>spr('L'+tm+hr+gk+v,()=>mkLie(tm,hr,gk,v)),fig=(lg,am,view)=>spr('F'+tm+hr+gk+view+lg+am,()=>mkFig(tm,hr,gk,view,lg,am));
 let stars=0;
 if(stun&&q.stk=='fall'){const p=Math.min(1,(q.stm-q.fr)/14);if(p<1)blit(fig('r1','out','s'),face,0,-p*1.5);else if(q.fr>5){blit(lie(''),face,0,0,58);stars=1}else blit(fig('idle','auto',vw),face,0,0)}
 else if(stun&&q.stk=='trip'){const p=q.stm-q.fr,lean=.5*Math.min(1,p/6)*Math.min(1,q.fr/14)+Math.sin(tick*.6)*.04;blit(fig('r1','out','s'),face,0,lean)}
 else if(stun&&q.stk=='rise'){if(q.fr>15)blit(lie(''),-face,0,0,58);else blit(fig('idle','auto',vw),face,0,q.fr/15*1.3)}
 else if(q.up&&q.jmp>0){const w=Math.sin((1-q.jmp/16)*Math.PI);blit(fig('idle','up',vw),face,Math.round(Math.max(6,(q.jh||0)*.6)*w),0)}
 else if(q.sl>0&&!a)blit(lie(''),q.dvf?-face:face,q.dvf?Math.max(0,Math.round((q.jh||0)*.6-6)):0,0,58);
 else if(a&&a.t=='dive')blit(lie(''),-face,lift,0,58);
 else if(a&&a.t=='ovh')blit(lie('o'),face,lift,0,58);
 else{const leg=(q.kk>0||(a&&a.t=='volley'))?'kick':run?'r'+fr:'idle',am=(cel||q.bj>0||(a&&(a.t=='slam'||a.t=='lob')))?'up':'auto';blit(fig(leg,am,vw),face,lift,0)}
 if(stars)for(let i=0;i<3;i++){const an=tick*.15+i*2.1;g.fillStyle='#ffe14a';g.fillRect(ox-face*24+Math.round(Math.cos(an)*9)-1,oy-14+Math.round(Math.sin(an)*3),2,2)}
}
const _dp=drawP4;
drawP=function(q){const a=q.ac;return _dp(q);
 const x=sx(q.x,q.y),y=sy(q.y),p=1-a.n/22,s=a.d>=0?1:-1,w=Math.sin(p*Math.PI);let lift,ang;
 if(a.t=='ovh'){lift=w*16;ang=-s*p*Math.PI*2}else if(a.t=='dive'){lift=w*9;ang=s*Math.PI/2*Math.min(1,p*4)}else if(a.t=='volley'){lift=w*5;ang=-s*.5*w}else{lift=w*9;ang=s*.4*w}
 g.fillStyle='rgba(0,0,0,.28)';g.beginPath();g.ellipse(x,y,8,3.3,0,0,6.3);g.fill();
 g.save();g.translate(x,y-12-lift*1.5);g.rotate(ang);g.translate(-x,-(y-12));q.ns=1;_dp(q);q.ns=0;g.restore()}
const ER=[.38,.16,0],LV=['よわい','ふつう','つよい'];
function pauseUI(){if(!(paused&&mode=='play'))return;g.fillStyle='rgba(5,10,30,.72)';g.fillRect(0,0,VW,VH);g.save();g.shadowColor='#2f6bff';g.shadowBlur=12;g.fillStyle='rgba(5,10,30,.95)';g.strokeStyle='rgba(255,255,255,.55)';g.lineWidth=1.2;g.beginPath();g.moveTo(72,74);g.lineTo(184,74);g.lineTo(194,84);g.lineTo(194,133);g.lineTo(184,143);g.lineTo(72,143);g.lineTo(62,133);g.lineTo(62,84);g.closePath();g.fill();g.stroke();g.restore();g.strokeStyle='rgba(255,255,255,.55)';g.lineWidth=1;g.beginPath();g.moveTo(80,127);g.lineTo(176,127);g.moveTo(84,133);g.lineTo(172,133);g.stroke();g.font='16px DotGothic16,sans-serif';g.shadowColor='#ffe14a';g.shadowBlur=8;tx('PAUSE',VW/2,VH/2-5,'#fff','center');g.shadowBlur=0;tx('SYSTEM STANDBY',VW/2,VH/2+20,'#9fb0d8','center')}
function modalFx(){
 g.save();g.globalCompositeOperation='screen';g.globalAlpha=.24;g.fillStyle='#2f6bff';g.beginPath();g.moveTo(0,PRT);g.lineTo(44,PRT);g.lineTo(0,PRT+68);g.closePath();g.fill();
 g.fillStyle='#ff8a1f';g.beginPath();g.moveTo(VW,VH-6);g.lineTo(VW-50,VH-6);g.lineTo(VW,VH-83);g.closePath();g.fill();g.globalAlpha=1;
 g.strokeStyle='rgba(255,255,255,.35)';g.lineWidth=.7;g.strokeRect(7,PRT+3,VW-14,VH-PRT-9);
 for(let i=0;i<6;i++){const x=VW-8-i*5;g.beginPath();g.moveTo(x,PRT+8);g.lineTo(x-23,PRT+40);g.stroke()}
 g.restore();
}
const bt=document.getElementById('bt'),bx=document.getElementById('bx');
function tm(){const on=mode=='title';if(tmE.dataset.o!=(on?1:0)){tmE.dataset.o=on?1:0;tmE.style.display=on?'flex':'none'}const a=twoP?'2P対戦':'1P vs COM',c=wall?'壁あり':'壁なし';if(b2.textContent!=a)b2.textContent=a;if(bw.textContent!=c)bw.textContent=c;const l='COM:'+LV[lvl];if(bl.textContent!=l)bl.textContent=l;const mt2='試合:'+MLN[mlen];if(bt.textContent!=mt2)bt.textContent=mt2;const xx=xt?'延長:あり':'延長:なし';if(bx.textContent!=xx)bx.textContent=xx;const po=paused&&mode=='play';if(pmE.dataset.o!=(po?1:0)){pmE.dataset.o=po?1:0;pmE.style.display=po?'flex':'none'};['S','L','R'].forEach((k,i)=>{const s=(T[0].form==i?'●':'')+k;if(pf[i].textContent!=s)pf[i].textContent=s})}
function render(){g.setTransform(C.width/VW,0,0,C.height/VH,0,0);if(mode=='pks'){tm();pkDraw();roleTag();return}field();tm();
 g.save();g.beginPath();g.rect(0,PRT,VW,PRH);g.clip();
 for(const q of[...P].sort((a,b)=>a.y-b.y))drawP(q);selectionFx();
 const bx=sx(ball.x,ball.y),by=sy(ball.y),bz=ball.z*.6;
 g.fillStyle='rgba(0,0,0,.35)';g.beginPath();g.ellipse(bx,by,Math.max(2.5,5-bz*.03),2.2,0,0,6.3);g.fill();
 {ball.rot=(ball.rot||0)+((ball.vx+ball.vy*.5)/6+ball.sp*20)/DT;if(!BALL)BALL=mkBall2();const cx=Math.round(bx),cy=Math.round(by-bz)-6;g.imageSmoothingEnabled=false;g.save();g.translate(cx,cy);g.rotate(ball.rot);g.drawImage(BALL[0],-6,-6,12,12);g.restore();g.drawImage(BALL[1],cx-6,cy-6,12,12)}
 g.restore();
 
 guide();hud();if(rpOn)rplTag();pauseUI();roleTag();g.font='8px DotGothic16,sans-serif';
 g.save();g.translate((VW-256)/2,0);
 if(mode=='play'&&pause>0&&msg){g.font='16px DotGothic16,sans-serif';tx(msg,128,VH/2,'#ffe14a','center')}else if(mode=='play'&&ko&&(tick>>4)&1){g.font='10px DotGothic16,sans-serif';tx('パスでキックオフ',128,VH/2+40,'#fff','center')}
 g.restore();
 if(mode=='title'||mode=='end'){g.fillStyle='rgba(5,10,30,.72)';g.fillRect(0,PRT-1,VW,VH-PRT+1);modalFx();g.save();g.translate((VW-256)/2,0);g.font='16px DotGothic16,sans-serif';
  if(mode=='title'){tx('エキステ風サッカー',128,62,'#ffe14a','center');g.font='8px DotGothic16,sans-serif';
   tx('非公式・個人制作の試作版',128,78,'#9fb0d8','center');
   tx('A長押し=ロング  L/R=カーブ  Y=パス  X=シュート',128,120,'#9fb0d8','center');tx('PC: 矢印 Z X A S Q W / Enter',128,132,'#9fb0d8','center');
   if((tick>>5)&1)tx('ローカル: タップ / Enter でキックオフ',128,156,'#fff','center')}
  else{tx('FULL TIME',128,76,'#ffe14a','center');g.font='16px DotGothic16,sans-serif';tx(T[0].n+' '+score[0]+' - '+score[1]+' '+T[1].n,128,108,'#fff','center');g.font='8px DotGothic16,sans-serif';if(pks&&pks.win>=0)tx('PK戦 '+pkSc(0)+' - '+pkSc(1)+'  '+T[pks.win].n+'の勝ち',128,124,'#ffe14a','center');else if(gold)tx('ゴールデンゴール',128,124,'#ffe14a','center');tx('タップ / Enter でタイトルへ',128,142,'#9fb0d8','center')}
  g.restore()}}
fit();addEventListener('resize',fit);if(window.visualViewport)window.visualViewport.addEventListener('resize',fit);mk();reset(T[0]);pause=0;
addEventListener('keydown',e=>{if(e.target.tagName=='INPUT')return;const k=e.key.length==1?e.key.toLowerCase():e.key;let h=0;MAP.forEach((m,i)=>{if(m[k]){keys[i][m[k]]=1;h=1}});
 if(k=='v'){wall=!wall;h=1}if(k=='c'&&mode=='title'){twoP=!twoP;h=1}if(h)e.preventDefault()});
addEventListener('keyup',e=>{const k=e.key.length==1?e.key.toLowerCase():e.key;MAP.forEach((m,i)=>{if(m[k])keys[i][m[k]]=0})});
addEventListener('blur',()=>{keys[0]={};keys[1]={}});
document.addEventListener('contextmenu',e=>e.preventDefault());
const hold={},setK=(k,v)=>{hold[k]=Math.max(0,(hold[k]||0)+(v?1:-1));keys[0][k]=hold[k]>0?1:0};
document.querySelectorAll('[data-k]').forEach(b=>{const ks=b.dataset.k.split('+'),on=v=>e=>{e.preventDefault();if(b._d===!!v)return;b._d=!!v;ks.forEach(k=>setK(k,v));b.classList.toggle('on',!!v);if(v&&b.setPointerCapture)try{b.setPointerCapture(e.pointerId)}catch(_){}};
 b.addEventListener('pointerdown',on(1));['pointerup','pointercancel','lostpointercapture'].forEach(n=>b.addEventListener(n,on(0)))});
const jz=document.getElementById('jz'),jb=document.getElementById('jb'),kn=jb.firstElementChild;let jid=null,ox=0,oy=0;const toApp=(x,y)=>(window.innerHeight>window.innerWidth&&isTouch())?[y,window.innerWidth-x]:[x,y];
function setDir(dx,dy){const k=keys[0];k.u=k.d=k.l=k.r=0;if(Math.hypot(dx,dy)<7.8*UU)return;const a=Math.round(Math.atan2(dy,dx)/(Math.PI/4)),cx=Math.round(Math.cos(a*Math.PI/4)),cy=Math.round(Math.sin(a*Math.PI/4));if(cx>0)k.r=1;if(cx<0)k.l=1;if(cy>0)k.d=1;if(cy<0)k.u=1}
function resetTouchControls(){jAn=-1;jid=null;jb.classList.remove('on');kn.style.transform='';setDir(0,0);document.querySelectorAll('[data-k]').forEach(b=>{if(b._d){b._d=false;b.dataset.k.split('+').forEach(k=>setK(k,false));b.classList.remove('on')}})}
jz.addEventListener('pointerdown',e=>{e.preventDefault();if(jid!==null)return;jid=e.pointerId;try{jz.setPointerCapture(jid)}catch(_){}{const p=toApp(e.clientX,e.clientY);ox=p[0];oy=p[1]}jb.style.left=ox+'px';jb.style.top=oy+'px';kn.style.transform='';jb.classList.add('on')});
jz.addEventListener('pointermove',e=>{if(e.pointerId!==jid)return;e.preventDefault();const p=toApp(e.clientX,e.clientY),dx=p[0]-ox,dy=p[1]-oy,n=Math.hypot(dx,dy),s=n>29*UU?29*UU/n:1;kn.style.transform='translate('+dx*s+'px,'+dy*s+'px)';setDir(dx,dy);jAn=n<7.8*UU?-1:(Math.round(Math.atan2(dy,dx)/(Math.PI/16))+32)%32});
['pointerup','pointercancel','lostpointercapture'].forEach(n=>jz.addEventListener(n,e=>{if(e.pointerId!==jid)return;jid=null;jAn=-1;jb.classList.remove('on');kn.style.transform='';setDir(0,0)}));
addEventListener('blur',resetTouchControls);addEventListener('orientationchange',()=>{resetTouchControls();fit();setTimeout(fit,150);setTimeout(fit,500)});
document.addEventListener('touchstart',e=>{if(e.touches&&e.touches.length>1)e.preventDefault()},{passive:false});document.addEventListener('touchmove',e=>{if(e.touches&&e.touches.length>1)e.preventDefault()},{passive:false});['gesturestart','gesturechange','gestureend'].forEach(n=>document.addEventListener(n,e=>e.preventDefault(),{passive:false}));b2.addEventListener('pointerdown',e=>{e.stopPropagation();twoP=!twoP});bw.addEventListener('pointerdown',e=>{e.stopPropagation();wall=!wall});bl.addEventListener('pointerdown',e=>{e.stopPropagation();lvl=(lvl+1)%3});bt.addEventListener('pointerdown',e=>{e.stopPropagation();mlen=(mlen+1)%3});bx.addEventListener('pointerdown',e=>{e.stopPropagation();xt=xt?0:1});document.getElementById('pr').addEventListener('pointerdown',e=>{e.stopPropagation();paused=false});document.getElementById('pq').addEventListener('pointerdown',e=>{e.stopPropagation();paused=false;mode='title'});pf.forEach((b,i)=>b.addEventListener('pointerdown',e=>{e.stopPropagation();T[0].form=i}));document.addEventListener('visibilitychange',()=>{if(document.hidden&&mode=='play'&&!NET.on)paused=true;if(!document.hidden)resetSprites()});
addEventListener('pageshow',resetSprites);addEventListener('focus',resetSprites);
const fsB=document.getElementById('fs'),fsT=document.getElementById('fst');let fsTm=0;
const fsEl=()=>document.fullscreenElement||document.webkitFullscreenElement,fsFn=()=>{const el=document.documentElement;return el&&(el.requestFullscreen||el.webkitRequestFullscreen)};
const fsStd=()=>{try{return !!(window.navigator&&window.navigator.standalone)||!!(window.matchMedia&&(window.matchMedia('(display-mode: standalone)').matches||window.matchMedia('(display-mode: fullscreen)').matches))}catch(e){return false}};
function fsNote(s){if(!fsT)return;fsT.textContent=s;fsT.style.display='block';clearTimeout(fsTm);fsTm=setTimeout(()=>{fsT.style.display='none'},7000)}
fsB.addEventListener('pointerdown',e=>e.stopPropagation());
if(fsStd())fsB.style.display='none';
if(fsT)fsT.addEventListener('pointerdown',e=>{e.stopPropagation();fsT.style.display='none'});
fsB.addEventListener('click',()=>{const d=document,el=d.documentElement;
 try{if(fsEl()){(d.exitFullscreen||d.webkitExitFullscreen).call(d);return}
  const f=fsFn();if(f){const r=f.call(el);if(r&&r.then)r.then(()=>{const o=window.screen&&window.screen.orientation;if(o&&o.lock)o.lock('landscape').catch(()=>{})}).catch(()=>fsNote('全画面にできませんでした'));return}}catch(e){}
 fsNote('iPhoneのSafariは全画面表示に対応していません。共有ボタン →「ホーム画面に追加」から起動すると、全画面で遊べます')});
['fullscreenchange','webkitfullscreenchange'].forEach(n=>document.addEventListener(n,()=>{fit();setTimeout(fit,150)}));
addEventListener('pointerdown',()=>{if(LBopen)return;if(mode=='title')start();else if(mode=='end'&&!NET.on)mode='title'});
const NET={on:false,role:null,ws:null,code:'',me:-1,pl:[],ph:'',slot:-1,np:2,wall:true,lv:1,mt:0,xt:1,qs:[[],[]],last:[0,0],sn:[],sentM:-1,sentT:0,ka:0,msg:'',tryN:0};
let LBopen=false;
const $=id=>document.getElementById(id),olE=$('ol'),o1=$('o1'),o2=$('o2'),uiE=$('ui');
const STK=[null,'fall','trip','rise'],ACT=[null,'volley','ovh','dive','slam','lob'];
function lbShow(s){LBopen=s>0;olE.style.display=s?'block':'none';o1.style.display=s==1?'block':'none';o2.style.display=s==2?'block':'none'}
function lbErr(m){$('oer').textContent=m||''}
function chatAdd(n,m){const d=document.createElement('div'),c=$('och');d.textContent=n+': '+m;c.appendChild(d);c.scrollTop=c.scrollHeight}
function netSend(o){if(NET.ws&&NET.ws.readyState==1)NET.ws.send(typeof o=='string'?o:JSON.stringify(o))}
function netConn(kind,code,spec){lbErr('接続中...');NET.msg='';$('och').textContent='';let ws;
 try{ws=new WebSocket((location.protocol=='https:'?'wss://':'ws://')+location.host+'/ws?room='+code+'&mode='+kind+'&spec='+(spec?1:0)+'&name='+encodeURIComponent($('onm').value||'プレイヤー'))}catch(e){lbErr('接続に失敗しました');return}
 NET.ws=ws;NET.code=code;let opened=false;
 ws.onopen=()=>{opened=true};
 ws.onmessage=ev=>netMsg(ev.data);
 ws.onerror=()=>{if(!opened)NET.msg='サーバーに接続できません（Cloudflareにデプロイしたページで開いてください）'};
 ws.onclose=()=>{if(NET.ws!==ws)return;NET.ws=null;if(NET.on){NET.on=false;mode='title';uiE.style.display=''}lbShow(1);lbErr(NET.msg||'切断されました')}}
function createRoom(){netConn('create',String(1000+Math.floor(Math.random()*9000)),0)}
function netMsg(d){
 if(d[1]==='|'){if(d[0]==='s'&&NET.role=='view')applySnap(d.slice(2));else if(d[0]==='l'&&NET.role=='view')applyLight(d.slice(2));return}
 let m;try{m=JSON.parse(d)}catch(e){return}
 if(m.t=='room'){NET.me=m.you;NET.pl=m.pl;NET.ph=m.ph;NET.wall=m.wall;NET.lv=m.lvl;NET.np=m.np|0;NET.mt=m.mt|0;NET.xt=m.xt?1:0;NET.code=m.code;const me=m.pl[m.you];NET.slot=me?me.slot:-1;
  if(NET.on&&m.ph=='lobby'){NET.on=false;NET.role=null;mode='title';uiE.style.display=''}
  if(!NET.on){lbShow(2);drawRoom()}}
 else if(m.t=='chat')chatAdd(m.n,m.m);
 else if(m.t=='err'){if(m.retry&&NET.tryN++<6){createRoom();return}NET.msg=m.m;lbErr(m.m)}
 else if(m.t=='start')netStart(m);
 else if(m.t=='left'){NET.msg=m.m}}
function drawRoom(){$('orc').textContent=NET.code;const me=NET.pl[NET.me],host=!!(me&&me.h),pl=$('opl');pl.textContent='';
 NET.pl.forEach(p=>{const d=document.createElement('div'),r=(p.slot>=0?'プレイヤー'+(p.slot+1)+'（'+['あお','オレンジ'][p.slot]+'）':'観戦者')+(p.h?'［ホスト］':'');
  d.textContent=r+'：'+p.n+(p.slot>=0?'  '+(p.r?'準備OK':'待機中'):'');pl.appendChild(d)});
 const isP=!!(me&&me.slot>=0),ps=NET.pl.filter(p=>p.slot>=0);
 $('ord').style.display=isP?'inline-block':'none';$('ord').textContent=(me&&me.r)?'準備解除':'準備OK';
 $('orl').textContent=isP?'観戦者になる':'プレイヤーになる';
 $('ost').style.display=host?'inline-block':'none';$('ost').disabled=!(ps.length===NET.np&&ps.every(p=>p.r||p.h));
 $('owl').style.display=host?'inline-block':'none';$('owl').textContent=NET.wall?'壁あり':'壁なし';
 $('olc').style.display=(host&&NET.np<2)?'inline-block':'none';$('olc').textContent='COM：'+LV[NET.lv|0];
 $('otm').style.display=host?'inline-block':'none';$('otm').textContent='試合時間：'+MLN[NET.mt|0];$('oxt').style.display=host?'inline-block':'none';$('oxt').textContent='延長：'+(NET.xt?'あり':'なし');$('oif').textContent=host?'':'設定：試合'+MLN[NET.mt|0]+' / 延長'+(NET.xt?'あり':'なし')+' / '+(NET.wall?'壁あり':'壁なし');drawQR();$('onp').textContent=NET.np+'人';$('onb').style.display=host?'inline':'none';[1,2,3,4].forEach(n=>{const b=$('np'+n);b.textContent=(NET.np===n?'●':'')+n})}
function netStart(m){NET.role='view';NET.on=true;NET.sn=[];NET.sentM=-1;wall=!!m.wall;lvl=m.lvl|0;twoP=!!m.two;mlen=m.mt|0;xt=m.xt?1:0;paused=false;lbShow(0);start();
 P.forEach(q=>{q.tx=q.x;q.ty=q.y});ball.tx=ball.x;ball.ty=ball.y;uiE.style.display=NET.slot>=0?'':'none'}
/* ---- サーバー側（Durable Object内で動かす） ---- */
function srvStart(o){NET.on=true;NET.role='server';wall=!!o.wall;lvl=o.lvl|0;twoP=!!o.two;mlen=o.mt|0;xt=o.xt?1:0;NET.qs=[[],[]];NET.last=[0,0];paused=false;start()}
function srvIn(p,m){const q=NET.qs[p];if(!q)return;q.push(m|0);if(q.length>8)q.shift()}
function netIn(p){const q=NET.qs[p];if(q.length)NET.last[p]=q.shift();return NET.last[p]}
function netSnap(){const r=v=>Math.round(v*10)/10,ix=q=>q?P.indexOf(q):-1,b=ball;
 const s={p:P.map(q=>[r(q.x),r(q.y),r(q.vx),r(q.vy),Math.round(q.fx*100)/100,Math.round(q.fy*100)/100,q.sl|0,q.fr|0,Math.max(0,STK.indexOf(q.stk||null)),q.stm|0,q.kk|0,q.jmp|0,r(q.jh||0),q.up?1:0,q.dvf?1:0,(q.ac&&q.ac.n>0)?ACT.indexOf(q.ac.t):0,q.ac?q.ac.n:0,q.ac?r(q.ac.d):0,q.gs|0,q.off?1:0,q.yc|0,q.hj|0,q.bj|0]),
  b:[r(b.x),r(b.y),r(b.z),Math.round(b.vx*100)/100,Math.round(b.vy*100)/100,Math.round(b.sp*1e4)/1e4,ix(b.h),ix(b.last)],
  e:EVQ.length?drainEv():0,w:[Math.round(wind.x*100)/100,Math.round(wind.y*100)/100],m:mode=='end'?2:mode=='pks'?3:1,gd:gold?1:0,pk:pks?pkPack():0,rp:rpOn?1:0,rs:rpS,sc:score,ck:clock,h:half,ad:add,ps:pause,ms:msg,ko:ix(ko),gk:ix(gkw),d:T[0].d,f:[T[0].form,T[1].form],c:[ix(T[0].ctl),ix(T[1].ctl)],pe:pend?pend.id:-1,
  sp:spc?[spc.type=='CORNER KICK'?1:0,ix(spc.q),r(spc.ax),r(spc.ay)]:0};
 return 's|'+JSON.stringify(s)}
function netLight(){const r=v=>Math.round(v*10)/10;return 'l|'+JSON.stringify({p:P.map(q=>[r(q.x),r(q.y)]),b:[r(ball.x),r(ball.y),r(ball.z)],e:EVQ.length?drainEv():0})}
function applyLight(str){let s;try{s=JSON.parse(str)}catch(e){return}if(s.e)s.e.forEach(playEv);NET.sn.push({t:performance.now(),p:s.p,b:[s.b[0],s.b[1]]});if(NET.sn.length>40)NET.sn.shift();ball.z=s.b[2]}
/* ---- クライアント側（表示専用。位置は約100ms遅らせて補間する） ---- */
function applySnap(str){let s;try{s=JSON.parse(str)}catch(e){return}if(s.e)s.e.forEach(playEv);
 NET.sn.push({t:performance.now(),p:s.p.map(a=>[a[0],a[1]]),b:[s.b[0],s.b[1]]});if(NET.sn.length>40)NET.sn.shift();
 s.p.forEach((a,i)=>{const q=P[i];if(!q)return;q.vx=a[2];q.vy=a[3];q.fx=a[4];q.fy=a[5];q.sl=a[6];q.fr=a[7];q.stk=STK[a[8]];q.stm=a[9];q.kk=a[10];q.jmp=a[11];q.jh=a[12];q.up=a[13];q.dvf=a[14];q.ac=a[15]?{t:ACT[a[15]],n:a[16],d:a[17]}:null;q.gs=a[18];q.off=a[19];q.yc=a[20];q.hj=a[21];q.bj=a[22]});
 const b=ball,x=s.b;b.z=x[2];b.vx=x[3];b.vy=x[4];b.sp=x[5];b.h=P[x[6]]||null;b.last=P[x[7]]||null;
 if(s.w){wind.x=s.w[0];wind.y=s.w[1]}mode=s.m==2?'end':s.m==3?'pks':'play';gold=s.gd|0;rpOn=!!s.rp;rpS=s.rs|0;pks=s.pk?pkUnpack(s.pk):null;score=s.sc;clock=s.ck;half=s.h;add=s.ad;pause=s.ps;msg=s.ms;ko=P[s.ko]||null;gkw=P[s.gk]||null;paused=false;
 T[0].d=s.d;T[1].d=-s.d;T[0].form=s.f[0];T[1].form=s.f[1];T[0].hum=T[1].hum=true;T[0].ctl=P[s.c[0]]||null;T[1].ctl=P[s.c[1]]||null;pend=s.pe>=0?T[s.pe]:null;
 spc=s.sp?{type:s.sp[0]?'CORNER KICK':'THROW IN',q:P[s.sp[1]],ax:s.sp[2],ay:s.sp[3],t:0}:null}
function gstep(){tick+=DT;const sn=NET.sn;
 if(sn.length){const rt=performance.now()-80;let j=-1;for(let i=0;i<sn.length;i++)if(sn[i].t<=rt)j=i;
  const a=sn[Math.max(j,0)],c=sn[Math.min(j+1,sn.length-1)];let k=(j<0||c===a)?0:(rt-a.t)/(c.t-a.t||1);k=Math.max(0,Math.min(1,k));
  const L=(u,v)=>Math.abs(v-u)>250?v:u+(v-u)*k;
  P.forEach((q,i)=>{q.x=L(a.p[i][0],c.p[i][0]);q.y=L(a.p[i][1],c.p[i][1])});ball.x=L(a.b[0],c.b[0]);ball.y=L(a.b[1],c.b[1])}
 for(const q of P){if(q.fr>0)q.fr-=DT;if(q.sl>0)q.sl-=DT;if(q.jmp>0)q.jmp-=DT;if(q.kk>0)q.kk-=DT;if(q.hj>0)q.hj-=DT;if(q.bj>0)q.bj-=DT;if(q.ac&&q.ac.n>0)q.ac.n-=DT}
 cam.x+=((ball.h?ball.h.x+ball.h.t.d*40:ball.x)-cam.x)*C1;cam.y+=(ball.y-cam.y)*C2;
 camClamp()}
function netTick(t){
 if(NET.ws&&NET.ws.readyState==1&&t-NET.ka>25000){NET.ka=t;NET.ws.send('k')}
 if(!NET.on||NET.role!='view'||NET.slot<0)return;
 const m=mask(keys[0])|padM|anB();if(m!==NET.sentM||t-NET.sentT>250){NET.sentM=m;NET.sentT=t;netSend('i|'+m)}}
function windTag(){const x=VW/2,y=56,wx=wind.x,wy=wind.y,m=Math.hypot(wx,wy);g.save();g.fillStyle='rgba(5,10,30,.55)';g.fillRect(x-22,y-8,44,14);g.font='8px DotGothic16,sans-serif';tx('風',x-18,y+2,'#9fb0d8');g.strokeStyle='#ffe14a';g.lineWidth=1.4;
 if(m>.02){const ex=x+8+wx*10,ey=y+wy*5,a=Math.atan2(wy*.5,wx);g.beginPath();g.moveTo(x+8-wx*10,y-wy*5);g.lineTo(ex,ey);g.moveTo(ex,ey);g.lineTo(ex-Math.cos(a-.5)*4,ey-Math.sin(a-.5)*4);g.moveTo(ex,ey);g.lineTo(ex-Math.cos(a+.5)*4,ey-Math.sin(a+.5)*4);g.stroke()}else{g.fillStyle='#9fb0d8';g.fillRect(x+6,y-1,4,2)}g.restore()}
function roleTag(){if(!NET.on||NET.role!='view')return;g.font='8px DotGothic16,sans-serif';tx(NET.slot>=0?'あなた：'+['あお','オレンジ'][NET.slot]:'観戦中',4,VH-4,'#fff','left')}
olE.addEventListener('pointerdown',e=>e.stopPropagation());
$('bo').addEventListener('pointerdown',e=>{e.stopPropagation();lbErr('');lbShow(1)});
$('obk').onclick=()=>lbShow(0);
$('ocr').onclick=()=>{NET.tryN=0;createRoom()};
const joinRoom=spec=>{const c=$('ocd').value.trim();if(!/^\d{4}$/.test(c)){lbErr('部屋番号は4桁の数字です');return}netConn('join',c,spec)};
$('ojn').onclick=()=>joinRoom(0);$('ojs').onclick=()=>joinRoom(1);
$('ord').onclick=()=>{const me=NET.pl[NET.me];netSend({t:'ready',v:!(me&&me.r)})};
$('orl').onclick=()=>{const me=NET.pl[NET.me];netSend({t:'role',role:(me&&me.slot>=0)?'spec':'player'})};
$('ost').onclick=()=>netSend({t:'start'});
$('owl').onclick=()=>netSend({t:'cfg',wall:!NET.wall});
$('olc').onclick=()=>netSend({t:'cfg',lvl:((NET.lv|0)+1)%3});
$('olv').onclick=()=>{camClose();netSend({t:'leave'});const w=NET.ws;NET.ws=null;if(w)w.close();NET.on=false;NET.role=null;uiE.style.display='';lbShow(1);lbErr('')};
[1,2,3,4].forEach(n=>{$('np'+n).onclick=()=>netSend({t:'cfg',np:n})});
$('otm').onclick=()=>netSend({t:'cfg',mt:((NET.mt|0)+1)%3});$('oxt').onclick=()=>netSend({t:'cfg',xt:!NET.xt});
/* ---- QRコード表示と、カメラでの読み取り ---- */
function drawQR(){const cv=$('oqr');if(!cv||!window.qrcode||!NET.code)return;const url=location.protocol+'//'+location.host+(location.pathname||'/')+'?room='+NET.code;$('oqt').textContent=url;if(NET.qu===url)return;NET.qu=url;
 try{const q=window.qrcode(0,'M');q.addData(url);q.make();const n=q.getModuleCount(),s=4,mg=4,z=(n+mg*2)*s;cv.width=cv.height=z;const c=cv.getContext('2d');c.fillStyle='#fff';c.fillRect(0,0,z,z);c.fillStyle='#000';for(let r=0;r<n;r++)for(let k=0;k<n;k++)if(q.isDark(r,k))c.fillRect((k+mg)*s,(r+mg)*s,s,s)}catch(e){}}
const camE=$('cam'),camV=$('camv'),camT=$('camt');let camS=null,camTm=0,camCv=null,camDet=null;
function camClose(){clearTimeout(camTm);camTm=0;if(camS){try{camS.getTracks().forEach(t=>t.stop())}catch(e){}camS=null}try{camV.srcObject=null}catch(e){}camE.style.display='none'}
function camHit(txt){const m=/[?&]room=(\d{4})/.exec(txt)||/^\s*(\d{4})\s*$/.exec(txt);if(!m){camT.textContent='このQRコードは、部屋のものではありません';return false}$('ocd').value=m[1];camClose();lbErr('部屋番号 '+m[1]+' を入力しました。入り方を選んでください');return true}
async function camScan(){if(!camS)return;let txt='';
 try{if(camV.readyState>=2&&camV.videoWidth){const w=camV.videoWidth,h=camV.videoHeight;
  if(window.BarcodeDetector){camDet=camDet||new window.BarcodeDetector({formats:['qr_code']});const r=await camDet.detect(camV);if(r&&r[0])txt=r[0].rawValue||''}
  else if(window.jsQR){const sc=Math.min(1,480/w);camCv=camCv||document.createElement('canvas');camCv.width=Math.round(w*sc);camCv.height=Math.round(h*sc);const c=camCv.getContext('2d',{willReadFrequently:true});c.drawImage(camV,0,0,camCv.width,camCv.height);const d=c.getImageData(0,0,camCv.width,camCv.height),r=window.jsQR(d.data,d.width,d.height,{inversionAttempts:'dontInvert'});if(r)txt=r.data||''}
  else{camT.textContent='この端末は、QRの読み取りに対応していません';return}}}catch(e){}
 if(!camS)return;if(txt&&camHit(txt))return;camTm=setTimeout(camScan,txt?700:120)}
async function camOpen(){const md=window.navigator&&window.navigator.mediaDevices;if(!(md&&md.getUserMedia)){lbErr('この端末では、カメラを使えません（HTTPSのページで開いてください）');return}
 camE.style.display='block';camT.textContent='QRコードを写してください';
 try{camS=await md.getUserMedia({video:{facingMode:{ideal:'environment'}},audio:false});camV.srcObject=camS;camV.setAttribute('playsinline','');camV.muted=true;await camV.play();camScan()}catch(e){camClose();lbErr('カメラを使えませんでした（許可を確認してください）')}}
camE.addEventListener('pointerdown',e=>e.stopPropagation());
$('ocm').onclick=camOpen;$('camx').onclick=camClose;
{const m=/[?&]room=(\d{4})/.exec(location.search||'');if(m){$('ocd').value=m[1];lbErr('');lbShow(1)}}

const sendChat=()=>{const v=$('oci').value.trim();if(v){netSend({t:'chat',m:v});$('oci').value=''}};
$('osd').onclick=sendChat;$('oci').addEventListener('keydown',e=>{if(e.key=='Enter'){e.stopPropagation();sendChat()}});
const SND={m:0};try{SND.m=(+localStorage.getItem('exs'))||0}catch(e){}
const AU={c:null,ok:false,un:false,t:{},bg:null,bgs:{}};
function auInit(){if(AU.c)return;try{const A=window.AudioContext||window.webkitAudioContext;if(!A)return;AU.c=new A();AU.m=AU.c.createGain();AU.m.gain.value=.8;AU.m.connect(AU.c.destination);
 const b=AU.c.createBuffer(1,AU.c.sampleRate*2,AU.c.sampleRate),d=b.getChannelData(0);for(let i=0;i<d.length;i++)d[i]=Math.random()*2-1;AU.nb=b;AU.ok=true}catch(e){}}
function auUnlock(){auInit();try{if(AU.c&&AU.c.state!=='running')AU.c.resume()}catch(e){}AU.un=true}
['pointerdown','keydown','touchend'].forEach(n=>addEventListener(n,auUnlock,true));
const sfxOn=()=>AU.ok&&AU.c.state==='running'&&SND.m<2;
function aenv(g,t,a,d,v){g.gain.setValueAtTime(.0001,t);g.gain.linearRampToValueAtTime(v,t+a);g.gain.exponentialRampToValueAtTime(.0001,t+a+d)}
function nz(dur,vol,f,q,a){const c=AU.c,t=c.currentTime,s=c.createBufferSource(),b=c.createBiquadFilter(),g=c.createGain();a=a||.005;s.buffer=AU.nb;s.loop=true;b.type='bandpass';b.frequency.value=f;b.Q.value=q;aenv(g,t,a,dur,vol);s.connect(b);b.connect(g);g.connect(AU.m);s.start(t);s.stop(t+dur+a+.05)}
function tn(f0,f1,dur,vol){const c=AU.c,t=c.currentTime,o=c.createOscillator(),g=c.createGain();o.type='sine';o.frequency.setValueAtTime(f0,t);o.frequency.exponentialRampToValueAtTime(f1,t+dur);aenv(g,t,.003,dur,vol);o.connect(g);g.connect(AU.m);o.start(t);o.stop(t+dur+.05)}
function whistle(n,dur){const c=AU.c;for(let i=0;i<n;i++){const t=c.currentTime+i*(dur+.12),o=c.createOscillator(),l=c.createOscillator(),lg=c.createGain(),g=c.createGain();o.type='sine';o.frequency.value=2950;l.frequency.value=38;lg.gain.value=90;l.connect(lg);lg.connect(o.frequency);
 g.gain.setValueAtTime(.0001,t);g.gain.linearRampToValueAtTime(.22,t+.03);g.gain.setValueAtTime(.22,t+dur-.04);g.gain.linearRampToValueAtTime(.0001,t+dur);o.connect(g);g.connect(AU.m);o.start(t);l.start(t);o.stop(t+dur+.02);l.stop(t+dur+.02)}}
function cheer(vol,dur){nz(dur,vol,1000,.5,.25);nz(dur,vol*.7,2000,.7,.35);nz(dur,vol*.5,500,.5,.2)}
function lim(k,ms){const n=performance.now();if(n-(AU.t[k]||0)<ms)return false;AU.t[k]=n;return true}
function speak(t){try{if(!t||SND.m>=2)return;const s=window.speechSynthesis;if(!s)return;s.cancel();const u=new SpeechSynthesisUtterance(t);u.lang='ja-JP';u.rate=1.05;u.volume=.9;s.speak(u)}catch(e){}}
function stepSnd(){if(sfxOn()&&lim('s',110))nz(.05,.05,350+Math.random()*250,1.2)}
const VOICE={'KICK OFF':'キックオフ','THROW IN':'スローイン','GOAL KICK':'ゴールキック','CORNER KICK':'コーナーキック','GOAL!!':'ゴーーール','FULL TIME':'','EXTRA TIME':'延長戦'};
function msgSnd(m){let w=1,d=.3,v=VOICE[m];
 if(m=='HALF TIME'||m=='FULL TIME'||m=='EXTRA TIME'){w=3;d=.28}
 else if(m.indexOf('YELLOW CARD')==0){d=.8;v='ファール、イエローカード'}
 else if(m.indexOf('RED CARD')==0){d=.8;v='ファール、レッドカード'}
 else if(m=='GOAL!!'){w=0}
 else if(!(m in VOICE)&&m!='FREE KICK'&&m!='PK')return;
 if(w)whistle(w,d);if(v)speak(v)}
function playEv(e){if(!sfxOn())return;const k=e[0],a=e[1];
 if(k=='k'){if(lim('k',40)){nz(.07,.3+.1*a,1500+300*a,.8);tn(160,55,.13,.5)}}
 else if(k=='c'){if(!lim('c',250)&&a!='goal')return;const C={goal:[.5,3.2],shot:[.22,1.1],clear:[.16,.8],catch:[.18,.9],punch:[.16,.7],skill:[.2,1]}[a];if(C)cheer(C[0],C[1])}
 else if(k=='m')msgSnd(a)}
function bgmGet(i){let a=AU.bgs[i];if(!a){a=new Audio('audio/bgm'+i+'.mp3');a.loop=true;a.volume=.35;AU.bgs[i]=a}return a}
function bgmUpdate(){let want=false;try{want=mode=='play'&&!paused&&SND.m==0&&AU.un&&!document.hidden&&typeof Audio!=='undefined'}catch(e){}
 try{if(!want){if(AU.bg&&!AU.bg.paused)AU.bg.pause();return}
  const a=bgmGet(bgmId);if(AU.bg!==a){if(AU.bg)AU.bg.pause();AU.bg=a;a.currentTime=0}
  if(a.paused){const p=a.play();if(p&&p.catch)p.catch(()=>{})}}catch(e){}}
const snB=document.getElementById('sn'),SNL=['音 ON','SEのみ','音 OFF'];
function snLabel(){snB.textContent=SNL[SND.m]}snLabel();
snB.addEventListener('pointerdown',e=>e.stopPropagation());
snB.addEventListener('click',()=>{SND.m=(SND.m+1)%3;try{localStorage.setItem('exs',SND.m)}catch(e){}snLabel();if(SND.m>=2){try{window.speechSynthesis.cancel()}catch(e){}}});
let padM=0;
function pollPad(){padM=0;try{const gp=(typeof navigator!=='undefined'&&navigator.getGamepads)?navigator.getGamepads():null;if(!gp)return;
 for(const p of gp){if(!p||!p.connected)continue;const b=i=>p.buttons[i]&&p.buttons[i].pressed,ax=p.axes||[];let m=0;
  if(b(12)||ax[1]<-.5)m|=K.u;if(b(13)||ax[1]>.5)m|=K.d;if(b(14)||ax[0]<-.5)m|=K.l;if(b(15)||ax[0]>.5)m|=K.r;
  if(b(1))m|=K.A;if(b(0))m|=K.B;if(b(3))m|=K.X;if(b(2))m|=K.Y;if(b(4))m|=K.L;if(b(5))m|=K.R;if(b(9))m|=K.S;
  if(Math.hypot(ax[0]||0,ax[1]||0)>.5)m|=2048|(((Math.round(Math.atan2(ax[1],ax[0])/(Math.PI/16))+32)%32)<<12);padM|=m;break}}catch(e){}}
let last=performance.now(),acc=0;
function loop(t){pollPad();acc+=Math.min(100,t-last);last=t;let n=0;while(acc>=1000/(60*TR)&&n++<10){step();acc-=1000/(60*TR)}netTick(t);if(!NET.on)drainEv().forEach(playEv);bgmUpdate();render();requestAnimationFrame(loop)}
requestAnimationFrame(loop);
return {srvStart,srvIn,step,snap:netSnap,light:netLight,mode:()=>mode,score:()=>score.slice(),clock:()=>clock,
 client:{netMsg,gstep,render,NET,state:()=>({P,ball,score,clock,mode,msg,pause})}}}
if(typeof module!=='undefined')module.exports=createGame;
