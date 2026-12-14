// エキステ風サッカー v2: 前半が試合計算(Sim)、後半が描画と操作
const W=1344,H=672,GY=336,M=96,PAD=192,PAH=384,GW=96,GH=81,DT=1/60;
const B={u:1,d:2,l:4,r:8,A:16,B:32,X:64,Y:128,L:256,R:512,S:1024};
const R=(a,b)=>a+Math.random()*(b-a),cl=(v,a,b)=>Math.max(a,Math.min(b,v)),D=(a,b)=>Math.hypot(a.x-b.x,a.y-b.y);
const POS=[[.03,.5],[.2,.12],[.17,.38],[.17,.62],[.2,.88],[.42,.12],[.4,.38],[.4,.62],[.42,.88],[.64,.38],[.64,.62]];
const RNG={GK:[[40,55],[30,45],[35,55],[40,60],[50,70]],DF:[[55,75],[45,65],[35,55],[45,65],[45,85]],MF:[[60,80],[55,75],[45,70],[55,80],[45,85]],FW:[[65,85],[60,80],[60,85],[45,65],[45,85]]};

function Sim(o){
 const S={msg:'',wait:0,clock:0,half:0,score:[0,0],over:false,P:[],dir:[1,-1],ctl:[null,null]};
 const b=S.ball={x:W/2,y:GY,z:0,vx:0,vy:0,vz:0,sp:0,h:null,last:null};
 const len=o.min*1800,NM='ひろし たかお けんじ まさと りょう しんご ゆうた だいき こうじ ともや なおき せいじ かずま しゅん はると そうた れん ゆうと かいと たいが こうた じん'.split(' ');let prev=[0,0],after=null,lost=0,add=0,et=false,sp=null;
 for(let t=0;t<2;t++)for(let i=0;i<11;i++){const s=RNG[i==0?'GK':i<5?'DF':i<9?'MF':'FW'].map(r=>R(...r));
  S.P.push({t,i,nm:NM[t*11+i],no:i+1,x:0,y:0,vx:0,vy:0,fx:1,fy:0,cd:0,sl:0,down:0,ch:0,hold:0,RX:s[0],DX:s[1],S:s[2],P:s[3],T:s[4],RA:R(50,85),DA:R(45,80),SQ:R(35,80),PQ:R(35,80),SS:R(40,80)})}
 const team=t=>S.P.filter(p=>p.t==t&&!p.off),gx=t=>S.dir[t]>0?W:0,ox=t=>W-gx(t);
 const say=(m,n,f)=>{S.msg=m;S.wait=n;after=f||null};
 const give=p=>{b.lift=null;b.h=b.last=p;b.z=b.vx=b.vy=b.vz=b.sp=0;p.hold=0;p.ch=0};
 function kickoff(t){sp=null;rec=[];offs=[];for(const p of S.P){if(p.off)continue;const d=S.dir[p.t],f=Math.min(POS[p.i][0],.46);Object.assign(p,{x:d>0?f*W:W-f*W,y:POS[p.i][1]*H,vx:0,vy:0,fx:d,fy:0,sl:0,down:0,cd:0})}
  const q=team(t),d=S.dir[t],at=(p,dx,dy)=>{p.x=W/2-d*dx;p.y=GY+dy};
  const n=q.length,k=q[n-2];at(k,2,0);at(q[n-1],30,28);at(q[n-3],30,-28);at(q[n-4],50,0);Object.assign(b,{x:W/2,y:GY});give(k);sp={type:'KICK OFF',p:k,n:0};say('KICK OFF',50)}
 function restart(type,t,x,y){let p=team(t)[0];
  if(type!='GOAL KICK')p=team(t).slice(1).reduce((a,c)=>Math.hypot(c.x-x,c.y-y)<Math.hypot(a.x-x,a.y-y)?c:a);
  Object.assign(p,{x,y,vx:0,vy:0,down:0,sl:0,fx:x<W/2?1:-1,fy:0});if(type=='THROW IN'){p.fx=0;p.fy=y<GY?1:-1}
  for(const q of S.P){if(q.off||q==p||(q.i==0&&q.t!=t))continue;
   if(type=='PK'){if(Math.abs(q.x-gx(t))<PAD+80)q.x=gx(t)-S.dir[t]*(PAD+80)}
   else{const d=Math.hypot(q.x-x,q.y-y)||1;if(q.t!=t&&d<90){q.x=x+(q.x-x||S.dir[t])/d*90;q.y=y+(q.y-y)/d*90}}}
  Object.assign(b,{x,y});give(p);sp={type,p,n:0};say(type,50)}
 let offs=[],rec=[],tick=0;S.form=[0,0];
 const hum=t=>o.hum?o.hum[t]:t==0||o.two,u=(t,x)=>S.dir[t]>0?x:W-x,line=t=>Math.max(W/2,u(t,b.x),team(1-t).map(q=>u(t,q.x)).sort((a,c)=>c-a)[1]);
 function kick(p,dx,dy,v,vz,curve=0){b.lift=null;const free=sp&&sp.p==p&&sp.type!='FREE KICK'&&sp.type!='PK';if(o.off){const l=line(p.t);offs=free?[]:team(p.t).filter(q=>q!=p&&u(p.t,q.x)>l)}const n=Math.hypot(dx,dy)||1;b.h=null;b.last=p;b.vx=dx/n*v;b.vy=dy/n*v;b.vz=vz;b.sp=curve;p.cd=18;if(sp&&sp.p==p)sp=null}
 const loft=(p,tx,ty,vz)=>{const dx=tx-b.x,dy=ty-b.y;kick(p,dx,dy,Math.hypot(dx,dy)*.02/(2*vz)*1.05,vz)};
 const spin=(p,m,q)=>((m&B.R?1:0)-(m&B.L?1:0))*q/100;
 function pass(p,ix,iy,m=0){let best,bs=-1e9;for(const q of team(p.t)){if(q==p||!q.i)continue;const d=D(p,q),c=(ix||iy)?((q.x-p.x)*ix+(q.y-p.y)*iy)/(d*Math.hypot(ix,iy)):0,s=c*300-d*.5;if(s>bs){bs=s;best=q}}
  const d=D(p,best),v=cl(1.6+d/90,2,1.5+.04*p.P),lead=d/v*.6;kick(p,best.x+best.vx*lead-p.x,best.y+best.vy*lead-p.y,v,0,spin(p,m,p.PQ)*.025)}
 function shoot(p,iy,m=0){const g=gx(p.t),v=2+.045*p.S,own=Math.abs(p.x-g)>W/2;
  kick(p,g-p.x,GY+(iy?iy*38:R(-45,45))-p.y,own?v*.9:v,own?1.6:((m&B.r?1:0)-(m&B.l?1:0))*S.dir[p.t]<0?2.2:R(.3,.9),spin(p,m,p.SQ)*.035)}
 function move(p,dx,dy,f=1){const n=Math.hypot(dx,dy),drib=b.h==p;if(p.down>0){p.vx=p.vy=0;return}
  if(p.sl>0){p.x=cl(p.x+p.vx,0,W);p.y=cl(p.y+p.vy,0,H);return}
  const max=(drib?.15+.02*p.DX:.45+.02*p.RX)*f,acc=max/(8+(100-(drib?p.DA:p.RA))*.5);let k=1;
  if(n){dx/=n;dy/=n;if(dx*p.fx+dy*p.fy<.5)k=.45;p.fx=dx;p.fy=dy}
  const ax=(n?dx*max:0)-p.vx,ay=(n?dy*max:0)-p.vy,a=Math.hypot(ax,ay),s=a>acc?acc/a:1;p.vx=(p.vx+ax*s)*k;p.vy=(p.vy+ay*s)*k;p.x=cl(p.x+p.vx,0,W);p.y=cl(p.y+p.vy,0,H)}
 const toward=(p,x,y,hard)=>{const dx=x-p.x,dy=y-p.y,n=Math.hypot(dx,dy);if(n<5)p.rest=true;else if(n>=15||hard)p.rest=false;p.rest?move(p,0,0):move(p,dx,dy,hard?1:cl(n/40,.15,1))};
 function foul(q,h){q.yc=(q.yc||0)+1;const red=q.yc>=2,m=(red?'RED CARD ':'YELLOW CARD ')+q.no+' '+q.nm;if(red){q.off=1;q.x=q.y=-3000;q.vx=q.vy=q.sl=0}const pk=Math.abs(h.x-ox(q.t))<PAD&&Math.abs(h.y-GY)<PAH/2;pk?restart('PK',h.t,gx(h.t)-S.dir[h.t]*128,GY):restart('FREE KICK',h.t,h.x,h.y);S.msg=m;S.wait=90}
 function steal(q,pr,fl){const h=b.h;if(Math.random()>=pr)return false;if(Math.random()<fl){foul(q,h);return false}h.cd=30;give(q);return true}
 function slide(p){const v=1.8+.025*p.SS;p.sl=30;p.vx=p.fx*v;p.vy=p.fy*v}
 const power=(p,pw)=>(2+.045*p.S)*pw/11.5;
 function air(p,isB,ix,iy){const z=b.z,[t,pw,vz]=z<15?['volley',...(isB?[7,4.5]:[11,1.5])]:z<33?(isB?['dive',7.5,1.5]:['over',10.5,2.5]):isB?['lob',5.5,3.5]:['slam',6.5,-2.5];
  const dx=ix||(iy?0:S.dir[p.t]),n=Math.hypot(dx,iy);kick(p,dx,iy,power(p,pw),vz/3);p.ac={t,n:22};if(t=='dive'){p.sl=10;p.fx=dx/n;p.fy=iy/n;p.vx=p.fx*2;p.vy=p.fy*2}}
 function heel(p){kick(p,p.fx,p.fy,0,0);p.cd=0;p.ch=0;b.lift={p,n:0};b.x=p.x-p.fx*10;b.y=p.y-p.fy*6;b.z=0}
 const clear=(p,iy)=>kick(p,S.dir[p.t],iy*.6+R(-.5,.5),power(p,11),1.5);
 function keeper(p,m,e,ix,iy){const d=S.dir[p.t];p.xh=m&B.X;
  if(b.h==p){move(p,0,0);p.hold++;if(iy)p.fy=0;p.gs=iy;
   if(p.hold>25){if(e&B.A)kick(p,d,iy*.6,power(p,11),1.5);else if(e&B.B)kick(p,d,iy*.6,power(p,14),.27);else if(e&B.X)clear(p,iy);else if(p.hold>240)kick(p,d,iy*.6,power(p,14),.27)}return}
  move(p,ix,iy);if(p.sl||p.cd)return;
  if(e&B.X&&!b.h&&b.z<14&&D(p,b)<26)return clear(p,iy);
  if(e&(B.A|B.B)){const dx=ix*d>0?ix:0,n=Math.hypot(dx,iy)||1;p.sl=14;p.vx=dx/n*2.4;p.vy=iy/n*2.4;p.ac={t:'gk',n:16};p.cd=30}}
 function human(p,m,e){const ix=(m&B.r?1:0)-(m&B.l?1:0),iy=(m&B.d?1:0)-(m&B.u?1:0);
  if(p.i==0&&(!sp||sp.p!=p||sp.type=='GOAL KICK'))return keeper(p,m,e,ix,iy);
  if(sp&&sp.p==p){const x=b.x,y=b.y,d=S.dir[p.t];
   if(sp.type=='KICK OFF'){if(e&B.Y)pass(p,ix,iy)}
   else if(sp.type=='PK'){if(e&(B.A|B.X|B.B))shoot(p,iy)}
   else if(e&B.Y||(e&B.B&&sp.type!='GOAL KICK'))pass(p,ix,iy,m);
   else if(sp.type=='CORNER KICK'){if(e&B.A)loft(p,gx(p.t)-d*100+ix*60,GY+iy*90,2.6)}
   else if(sp.type=='FREE KICK'&&e&B.X)shoot(p,iy,m);
   else if(e&(B.A|B.B))loft(p,x+(ix||(iy?0:d))*(sp.type=='THROW IN'&&m&B.L&&m&B.R?400:220),y+(sp.type=='THROW IN'?(y<GY?120:-120):iy*120),2.2);
   return}
  move(p,ix,iy);const lr=m&B.L&&m&B.R&&e&(B.L|B.R);
  if(b.h==p){if(lr)return heel(p);const c=p.ch;if(m&(B.A|B.B)){p.ch=Math.min(40,c+1);p.cb=m&B.A?'A':'B'}
   else if(c){p.ch=0;p.cb=='A'?kick(p,p.fx,p.fy,2.4+c*.05,1.4+c*.035,spin(p,m,p.PQ)*.025):kick(p,p.fx,p.fy,3.5+c*.06,0,spin(p,m,p.PQ)*.025);return}
   if(e&B.Y)pass(p,ix,iy,m);else if(e&B.X)shoot(p,iy,m)}
  else{p.ch=0;if(lr&&!p.cj&&!p.sl){p.cj=40;return}if(p.cd)return;
   if(b.z>5&&b.z<=(b.lift?90:50)&&D(p,b)<22&&e&(B.A|B.B))return air(p,!(e&B.A),ix,iy);
   if(e&B.B&&b.z<5&&!p.sl)slide(p);else if(!sp&&b.h&&b.h.t!=p.t&&e&(B.A|B.Y)){const y=e&B.Y,h=b.h;p.cd=30;if(D(p,h)<=(y?24:20)&&steal(p,y?.65:.4,y?.3:0)&&y)h.down=60}}}
 // ---- CPU(仕様書 第10章) ----
 const E=[.38,.16,0][o.lvl??1],ZONE=i=>i<5?[.04,.52]:i<9?[.08,.95]:[.45,.97];
 const prog=(t,v)=>S.dir[t]>0?v*W:W-v*W;
 const inZone=(p,x)=>{const[a,c]=ZONE(p.i),u=prog(p.t,a),v=prog(p.t,c);return cl(x,Math.min(u,v),Math.max(u,v))};
 let frame=0;const role=[[],[]];
 function land(){if(b.h||b.z<20)return b;const n=(b.vz+Math.sqrt(b.vz*b.vz+.04*b.z))/.02;return{x:cl(b.x+b.vx*n,0,W),y:cl(b.y+b.vy*n,0,H)}}
 function roles(){const L=land();for(let t=0;t<2;t++){const far=p=>D(p,L)+Math.abs(L.x-inZone(p,L.x))*10;
   role[t]=team(t).filter(p=>p.i&&p!=S.ctl[t]&&p!=b.h&&!p.down).sort((a,c)=>far(a)-far(c)).slice(0,2)}}
 const blur=()=>{if(b.h)return;const a=R(-E,E),c=Math.cos(a),n=Math.sin(a),x=b.vx;b.vx=x*c-b.vy*n;b.vy=x*n+b.vy*c};
 function open(h){let best,bs=-1;for(let k=0;k<8;k++){const x=h.x+161*Math.cos(k*Math.PI/4),y=h.y+161*Math.sin(k*Math.PI/4);if(x<40||x>W-40||y<30||y>H-30)continue;
   let m=1e9;for(const q of team(1-h.t)){const dx=x-h.x,dy=y-h.y,u=cl(((q.x-h.x)*dx+(q.y-h.y)*dy)/25921,0,1);m=Math.min(m,Math.hypot(q.x-h.x-dx*u,q.y-h.y-dy*u))}
   m=Math.min(m,120)+(x-h.x)*S.dir[h.t]*.2;if(m>bs){bs=m;best=[x,y]}}return best||[h.x,h.y]}
 function ai(p){const d=S.dir[p.t],g=gx(p.t);
  if(b.h==p){p.hold++;
   if(sp&&sp.p==p){if(p.hold>60){if(sp.type=='PK'){shoot(p,0);blur()}else if(sp.type=='CORNER KICK')loft(p,g-d*100,GY,2.6);else pass(p,d,0)}return}
   if(p.i==0){if(p.hold>50)loft(p,p.x+d*400,R(150,520),2.8);return}
   if(Math.abs(p.x-ox(p.t))<PAD&&Math.abs(p.y-GY)<PAH/2&&p.hold>=6){shoot(p,0);return}
   let foe,fd=1e9;for(const q of team(1-p.t)){const k=D(p,q);if(k<fd){fd=k;foe=q}}
   move(p,g-p.x,GY-p.y+(fd<48?(p.y<foe.y?-150:150):0));
   if(Math.abs(g-p.x)<250&&p.hold>=15&&Math.random()<.05){shoot(p,0);blur()}
   else if(((fd<32&&p.hold>=20)||p.hold>=110)&&Math.random()<.1){pass(p,d,0);blur()}return}
  if(!b.h&&!p.cd&&b.z>5&&b.z<=50&&D(p,b)<22&&Math.random()<.12){air(p,Math.random()<.5,d,0);blur();return}
  if(p.i==0){if(p.sl)return;const tt=(p.x-b.x)/b.vx;
   if(!b.h&&b.vx*d<-1&&tt>0&&tt<60){const yy=b.y+b.vy*tt,dy=yy-p.y;if(tt<16&&Math.abs(dy)>10&&Math.abs(dy)<60){p.sl=18;p.vx=0;p.vy=dy/14;return}return toward(p,p.x,cl(yy,GY-48,GY+48),true)}
   const inPA=Math.abs(b.x-ox(p.t))<PAD&&Math.abs(b.y-GY)<PAH/2;
   return inPA&&!b.h?toward(p,b.x,b.y,true):toward(p,ox(p.t)+d*.03*W,cl(b.y,GY-44,GY+44))}
  const h=b.h,mine=h&&h.t==p.t,theirs=h&&h.t!=p.t,k=role[p.t].indexOf(p);
  if(k==0){if(mine){const a=Math.atan2(p.y-h.y,p.x-h.x);return toward(p,h.x+60*Math.cos(a),h.y+60*Math.sin(a))}
   const L=land();toward(p,inZone(p,L.x+b.vx*12),L.y+b.vy*12,true);
   if(!sp&&theirs&&!p.cd&&D(p,h)<20&&Math.random()<.03){p.cd=40;steal(p,.4,0)}return}
  if(k==1&&h){if(mine){const[x,y]=open(h);return toward(p,inZone(p,x),y)}
   const x=ox(p.t)-h.x,y=GY-h.y,n=Math.hypot(x,y)||1;return toward(p,inZone(p,h.x+x/n*161),h.y+y/n*161)}
  const f=S.form[p.t],up=f==1&&p.i<9?.14:f==2&&(p.i==1||p.i==4)?.24:0;let x=prog(p.t,POS[p.i][0]+up)+(b.x-W/2)*.5,y=POS[p.i][1]*H+(b.y-GY)*.4;
  if(mine)x+=d*140;if(theirs){x-=d*140;y+=(GY-y)*.25}
  x=inZone(p,x);if(o.off&&mine)x=prog(p.t,0)+S.dir[p.t]*Math.min(u(p.t,x),line(p.t)-8);toward(p,x,y)}
 function ball(){if(b.lift){const q=b.lift.p,k=++b.lift.n/29;b.x=cl(b.x+q.vx+q.fx*26/29,0,W);b.y=cl(b.y+q.vy+q.fy*16/29,0,H);b.z=78*Math.sin(Math.PI*k);
   if(D(q,b)>46){b.lift=null;b.vx=b.vy=b.vz=0}else if(k>=1){b.lift=null;b.z=0;b.vx=b.vy=b.vz=0;if(D(q,b)<24)give(q)}return}
  if(b.h){const h=b.h;b.x=h.x+h.fx*8;b.y=h.y+h.fy*6;b.z=0;return}
  if(b.sp){const c=Math.cos(b.sp),s=Math.sin(b.sp),x=b.vx;b.vx=x*c-b.vy*s;b.vy=x*s+b.vy*c;b.sp*=.985}
  const px=b.x;b.x+=b.vx;b.y+=b.vy;b.z+=b.vz;
  if(b.z>0){b.vz-=.02;b.vx*=.999;b.vy*=.999}else{b.z=0;b.vz=b.vz<-.25?-b.vz*.55:0;const v=Math.hypot(b.vx,b.vy),n=Math.max(0,v*.985-.02);if(v){b.vx*=n/v;b.vy*=n/v}}
  const lt=b.last?b.last.t:0;
  if(b.x<0||b.x>W){const left=b.x<0,def=S.dir[0]>0==left?0:1,att=1-def;
   if(Math.abs(b.y-GY)<GW/2&&b.z<GH&&px>=0&&px<=W){S.score[att]++;S.scorer=att;b.vx*=.2;b.vy*=.2;if(et)S.note='ゴールデンゴール';const go=()=>et?end():kickoff(def);say('GOAL!!',130,()=>{if(rec.length<30)go();else S.rep={i:0,go,by:hum(att)?att:0}});return}
   if(o.wall){b.x=cl(b.x,0,W);b.vx*=-.7}else if(lt==def)restart('CORNER KICK',att,left?6:W-6,b.y<GY?6:H-6);else restart('GOAL KICK',def,left?24:W-24,GY)}
  else if(b.y<0||b.y>H){if(o.wall){b.y=cl(b.y,0,H);b.vy*=-.7}else restart('THROW IN',1-lt,cl(b.x,10,W-10),b.y<0?2:H-2)}}
 function touch(){if(b.h||b.lift)return;let best,bd=1e9;for(const p of S.P){if(p.off||p.cd||p.down)continue;const d=D(p,b),gk=p.i==0;
   const ok=gk?Math.abs(p.x-b.x)<(p.sl?16:12)&&Math.abs(p.y-b.y)<(p.sl?34:16)&&b.z<56:d<(p.sl?15:6+.08*p.T)&&b.z<=50;if(ok&&d<bd){bd=d;best=p}}
  if(!best)return;if(offs.includes(best)){offs=[];restart('FREE KICK',1-best.t,best.x,best.y);S.msg='OFFSIDE';return}offs=[];const v=Math.hypot(b.vx,b.vy);
  if(v>4&&Math.random()<(best.i?.5:.25)){b.vx*=-.25;b.vy=b.vy*.3+R(-1,1);b.vz=1;best.cd=15;b.last=best}else if(best.i==0&&best.xh&&S.ctl[best.t]==best)clear(best,0);else give(best)}
 function end(){S.over=true;S.msg='FULL TIME'}
 function time(){if(sp){lost++;return}S.clock++;const L=et?len*2/3:len;
  if(S.clock==L){add=cl(Math.round(lost*.6/60)*60,1200,1800);say('',80)}
  if(S.clock<L+add)return;S.clock=lost=add=0;
  if(!et&&++S.half==1){say('HALF TIME',120,()=>{S.dir=[-1,1];kickoff(1)});return}
  if(!et&&o.extra&&S.score[0]==S.score[1]){et=true;S.half=2;say('延長戦',120,()=>kickoff(0));return}
  if(et&&S.score[0]==S.score[1]){S.pk={k:0,sel:[4,4],ok:[0,0],hide:[0,0],n:0,a:0,res:[[],[]]};S.msg='';return}end()}
 function pkStep(inp,e){const q=S.pk;
  if(q.win!=null){if(++q.a>150){S.note='PK戦 '+q.res.map(r=>r.filter(v=>v).length).join(' - ')+' '+['あお','オレンジ'][q.win]+'の勝ち';end()}return}
  if(q.a){if(++q.a==37)q.res[q.k].push(q.sel[0]!=q.sel[1]);
   if(q.a>146){const[x,y]=q.res,g=r=>r.filter(v=>v).length,n=x.length,m=y.length;
    if(n==m&&n>=5&&g(x)!=g(y)){q.win=g(x)>g(y)?0:1;q.a=1;return}
    Object.assign(q,{k:1-q.k,sel:[4,4],ok:[0,0],n:0,a:0})}return}
  q.n++;for(let t=0;t<2;t++){q.hide[t]=(inp[t]&B.L&&inp[t]&B.R)?1:0;
   if(!hum(t)){if(!q.ok[t]&&q.n>40&&Math.random()<.05){q.sel[t]=Math.random()*9|0;q.ok[t]=1}continue}
   if(e[t]&B.B)q.ok[t]=0;
   if(!q.ok[t]){let c=q.sel[t]%3,r=q.sel[t]/3|0;if(e[t]&B.l)c--;if(e[t]&B.r)c++;if(e[t]&B.u)r--;if(e[t]&B.d)r++;q.sel[t]=cl(r,0,2)*3+cl(c,0,2);if(e[t]&B.A&&!(inp[t]&(B.L|B.R)))q.ok[t]=1}
   if(q.n>=900)q.ok[t]=1}
  if(q.ok[0]&&q.ok[1])q.a=1}
 S.added=()=>S.clock>=(et?len*2/3:len);
 S.left=()=>({et,f:(et?len*2/3:len)-S.clock});
 const r=v=>Math.round(v*10)/10;
 S.hum=t=>{o.hum[t]=false};
 S.snap=v=>({q:S.set,g:S.scorer,l:S.P.indexOf(b.last),y:S.P.map(p=>p.yc|0),k:S.pk&&{...S.pk,sel:S.pk.sel.map((c,t)=>S.pk.a||t==v?c:-1)},r:S.rep?1:0,f:S.form,n:S.note,p:S.P.map(p=>[r(p.x),r(p.y),r(p.vx),r(p.vy),r(p.fx),r(p.fy),p.sl,p.down,p.ac?p.ac.t:0,p.ac?p.ac.n:0,p.cj|0]),b:[r(b.x),r(b.y),r(b.z)],h:S.P.indexOf(b.h),s:S.score,c:S.clock,e:et,m:S.msg,w:S.wait,o:S.over,d:S.dir,t:S.ctl.map(p=>S.P.indexOf(p))});
 S.load=s=>{S.set=s.q;S.scorer=s.g;b.last=S.P[s.l]||null;s.y.forEach((v,i)=>{S.P[i].yc=v;S.P[i].off=v>1});S.pk=s.k;S.rep=s.r;S.form=s.f;S.note=s.n;s.p.forEach((a,i)=>{const p=S.P[i];p.tx=a[0];p.ty=a[1];let t,n;[p.vx,p.vy,p.fx,p.fy,p.sl,p.down,t,n,p.cj]=a.slice(2);p.ac=t?{t,n}:null});[b.tx,b.ty,b.z]=s.b;b.h=S.P[s.h]||null;S.score=s.s;S.clock=s.c;et=s.e;S.msg=s.m;S.wait=s.w;S.over=s.o;S.dir=s.d;S.ctl=s.t.map(i=>S.P[i]||null)};
 S.step=inp=>{if(S.over)return;const e=inp.map((m,i)=>m&~prev[i]);prev=inp.slice();
  if(S.pk){pkStep(inp,e);return}
  if(S.rep){const r=S.rep,k=r.i++>>2;if(e[r.by]&B.S||k>=rec.length){S.rep=null;rec=[];r.go();return}
   rec[k].p.forEach((a,i)=>{const p=S.P[i];[p.x,p.y,p.vx,p.vy,p.fx,p.fy,p.sl,p.down,p.ac,p.cj]=a});[b.x,b.y,b.z]=rec[k].b;b.h=null;return}
  for(let t=0;t<2;t++)if(e[t]&B.S&&inp[t]&(B.L|B.R)){const f=inp[t]&B.L?1:2;S.form[t]=S.form[t]==f?0:f}
  if(S.wait>0){if(--S.wait==0&&after){const f=after;after=null;f()}return}
  const near=[0,1].map(t=>team(t).slice(1).filter(p=>!p.down).reduce((a,c)=>D(c,b)<D(a,b)?c:a));
  for(let t=0;t<2;t++)S.ctl[t]=(o.hum?o.hum[t]:t==0||o.two)?(b.h&&b.h.t==t?b.h:sp&&sp.p.t==t?sp.p:S.ctl[t]&&D(S.ctl[t],b)<D(near[t],b)+20&&S.ctl[t].i?S.ctl[t]:near[t]):null;
  if(!sp)for(let t=0;t<2;t++)if(S.ctl[t]&&Math.abs(b.x-ox(t))<PAD&&Math.abs(b.y-GY)<PAH/2&&!(b.h&&b.h.t==t&&b.h.i))S.ctl[t]=team(t)[0];
  if(frame++%6==0)roles();
  for(const p of S.P){if(p.off)continue;if(p.cd>0)p.cd--;if(p.down>0)p.down--;if(p.ac&&--p.ac.n<=0)p.ac=null;
   if(p.cj>0){p.cj--;if(!b.h&&b.z>5&&D(p,b)<26&&b.z<60+Math.sin((1-p.cj/40)*Math.PI)*43)give(p)}
   if(sp&&sp.p!=p&&(sp.type=='KICK OFF'||sp.type=='PK')){p.vx=p.vy=0;continue}
   if(p==S.ctl[p.t])human(p,inp[p.t],e[p.t]);else ai(p);
   if(p.sl>0){if(p.i&&b.h&&b.h.t!=p.t&&!sp&&Math.hypot(p.x+p.fx*9-b.h.x,p.y+p.fy*9-b.h.y)<15){const h=b.h;if(steal(p,.6,.06))h.down=60}if(--p.sl==0){p.down=12;p.vx=p.vy=0}}}
  if(sp&&b.h!=sp.p)sp=null;if(sp&&++sp.n>420){sp.type=='PK'?shoot(sp.p,0):pass(sp.p,S.dir[sp.p.t],0)}
  for(let i=0;i<22;i++)for(let j=i+1;j<22;j++){const p=S.P[i],q=S.P[j],d=D(p,q);if(d<13&&d>0&&!p.sl&&!q.sl&&!p.down&&!q.down){const k=(13-d)/d/2,x=(q.x-p.x)*k,y=(q.y-p.y)*k;p.x-=x;p.y-=y;q.x+=x;q.y+=y}}
  ball();S.set=sp&&{t:sp.type,i:S.P.indexOf(sp.p)};
  if(S.wait==0){touch();time();if(tick++%2==0){rec.push({p:S.P.map(p=>[p.x,p.y,p.vx,p.vy,p.fx,p.fy,p.sl,p.down,p.ac&&{...p.ac},p.cj]),b:[b.x,b.y,b.z]});if(rec.length>120)rec.shift()}}};
 kickoff(0);return S}

function start(){
 const $=id=>document.getElementById(id),C=$('c'),g=C.getContext('2d'),keys=[0,0],touchBits={};
 let S=null,cam={x:W/2,y:GY,la:0},opt={min:3,off:false,lvl:1,two:false,wall:true,extra:true},acc=0,last=0;
 const MAP=[['arrowup','arrowdown','arrowleft','arrowright','z','x','s','a','q','w','enter'],['i','k','j','l','n','m','g','h','t','y','p']];
 const bit=(e,v)=>MAP.forEach((m,p)=>{const i=m.indexOf(e.key.toLowerCase());if(i>=0){e.preventDefault();v?keys[p]|=1<<i:keys[p]&=~(1<<i)}});
 addEventListener('keydown',e=>e.target.tagName!='INPUT'&&bit(e,1));addEventListener('keyup',e=>bit(e,0));addEventListener('blur',()=>keys.fill(0));
 const rot=()=>innerHeight>innerWidth&&matchMedia('(pointer:coarse)').matches;
 function fit(){const r=rot(),w=r?innerHeight:innerWidth,h=r?innerWidth:innerHeight,s=Math.min(w/256,h/224),d=devicePixelRatio||1;
  document.body.classList.toggle('pt',r);document.body.style.setProperty('--w',w+'px');document.body.style.setProperty('--h',h+'px');
  C.style.width=256*s+'px';C.style.height=224*s+'px';C.width=256*s*d;C.height=224*s*d}
 addEventListener('resize',fit);fit();
 const press=(el,n)=>{const set=v=>e=>{e.preventDefault();touchBits[n]=v?el.dataset.k.split('+').reduce((a,k)=>a|B[k],0):0};el.onpointerdown=set(1);el.onpointerup=el.onpointercancel=el.onpointerleave=set(0)};
 document.querySelectorAll('[data-k]').forEach(press);
 const J=$('j');let o=null;const P=e=>rot()?[e.clientY,innerWidth-e.clientX]:[e.clientX,e.clientY];
 J.onpointerdown=e=>{o=P(e);J.setPointerCapture(e.pointerId)};
 J.onpointermove=e=>{if(!o)return;const p=P(e),x=p[0]-o[0],y=p[1]-o[1];let m=0;if(Math.hypot(x,y)>12){const a=Math.round(Math.atan2(y,x)/(Math.PI/4)),cx=Math.round(Math.cos(a*Math.PI/4)),cy=Math.round(Math.sin(a*Math.PI/4));m=(cx>0?B.r:cx<0?B.l:0)|(cy>0?B.d:cy<0?B.u:0)}touchBits.j=m};
 J.onpointerup=J.onpointercancel=()=>{o=null;touchBits.j=0};
 document.querySelectorAll('[data-o]').forEach(el=>el.onclick=()=>{const k=el.dataset.o;if(k=='min')opt.min=opt.min==3?5:opt.min==5?10:3;else if(k=='lvl')opt.lvl=(opt.lvl+1)%3;else opt[k]=!opt[k];
  el.textContent={min:opt.min+'分',off:opt.off?'オフサイドあり':'オフサイドなし',lvl:'COM：'+['よわい','ふつう','つよい'][opt.lvl],two:opt.two?'2P対戦（キーボード）':'1P vs COM',wall:opt.wall?'壁あり':'壁なし',extra:opt.extra?'延長あり':'延長なし'}[k]});
 $('go').onclick=()=>{S=Sim({...opt});paused=false;music();cam={x:W/2,y:GY,la:0};$('menu').hidden=true};

 const sy=y=>(y-cam.y)*.7+132,sc=Y=>1-.3*cl((224-Y)/184,0,1),pt=(x,y)=>{const Y=sy(y);return[128+(x-cam.x)*sc(Y),Y]};
 const path=a=>{g.beginPath();a.forEach((p,i)=>g[i?'lineTo':'moveTo'](...pt(...p)))},poly=(c,...a)=>{path(a);g.fillStyle=c;g.fill()},line=(...a)=>{path(a);g.stroke()};
 const box=(x,y,w,h)=>line([x,y],[x+w,y],[x+w,y+h],[x,y+h],[x,y]);
 function field(){g.fillStyle='#14361d';g.fillRect(0,0,256,224);
  for(let i=-4;i<60;i++){const x=i*24,odd=(i<28?27-i:i-28)&1;poly(odd?'#31963f':'#1f6b2b',[x,-M],[x+24,-M],[x+24,H+M],[x,H+M])}
  g.strokeStyle='#e8f0e4';g.lineWidth=2;box(0,0,W,H);line([W/2,0],[W/2,H]);
  const c=[];for(let i=0;i<=32;i++)c.push([W/2+56*Math.cos(i/16*Math.PI),GY+56*Math.sin(i/16*Math.PI)]);line(...c);
  for(const[x,d]of[[0,1],[W,-1]]){box(x,GY-PAH/2,d*PAD,PAH);box(x,GY-96,d*96,192);
   const n=x-d*16,top=(px,py)=>{const p=pt(px,py);return[p[0],p[1]-GH*.6*sc(p[1])]};
   const a=pt(x,GY-48),b2=pt(x,GY+48),A=top(x,GY-48),B2=top(x,GY+48),na=pt(n,GY-48),nb=pt(n,GY+48),NA=top(n,GY-48),NB=top(n,GY+48);
   g.lineWidth=.5;for(const s of[[A,NA,na],[B2,NB,nb],[NA,NB]]){g.beginPath();s.forEach((p,i)=>g[i?'lineTo':'moveTo'](...p));g.stroke()}
   g.lineWidth=2;g.beginPath();[a,A,B2,b2].forEach((p,i)=>g[i?'lineTo':'moveTo'](...p));g.stroke()}}
 function man(p){if(p.off)return;const[x,y]=pt(p.x,p.y),s=sc(y);if(x<-20||x>276||y<20||y>260)return;
  g.save();g.translate(x,y);g.scale(s,s);const r=(c,a,b,w,h)=>{g.fillStyle=c;g.fillRect(a,b,w,h)};
  r('#0006',-8,-2,16,5);const col=p.i?['#2f6bff','#ff8a1f'][p.t]:'#e8d838',hair=['#222','#6a4a2a','#c8a048'][p.no%3],f=Math.hypot(p.vx,p.vy)>.2?((performance.now()/90|0)%2)*3:0;
  const a=p.ac,j=a?Math.sin(a.n/(a.t=='gk'?16:22)*Math.PI)*({over:16,dive:9,volley:5}[a.t]||9):p.cj>0?Math.sin((1-p.cj/40)*Math.PI)*26:0;g.translate(0,-j);
  if(p.sl||p.down||a&&a.t=='over'){r('#111',-13,-9,27,10);r(col,-6,-8,11,8);r('#f0c8a0',-12,-8,6,8);r(hair,-12,-8,3,8);r('#fff',5,-7,8,6)}
  else{r('#111',-7,-31,14,32);r('#f0c8a0',-4,-30,8,8);r(hair,-4,-30,8,3);r(col,-6,-22,12,10);r('#eee',-5,-12,10,4);r(col,-5,-8+f,4,7-f);r(col,1,-5-f,4,4+f);r('#111',-5,-2,4,3-f/3);r('#111',1,-2-f,4,3)}
  if(S.wait&&S.msg=='GOAL!!'&&p.t==S.scorer){const h=Math.abs(Math.sin(performance.now()/120))*5;r(col,-9,-33-h,3,13);r(col,6,-33-h,3,13)}
  if(p.down>12)for(let i=0;i<3;i++){const a=performance.now()/150+i*2.1;r('#ffe14a',Math.cos(a)*9-1,Math.sin(a)*3-18,3,3)}
  g.restore();if(S.ctl[p.t]==p)poly2(x,y-36*s,['#7cf','#fc6'][p.t])}
 function poly2(x,y,c){g.fillStyle=c;g.beginPath();g.moveTo(x-5,y-6);g.lineTo(x+5,y-6);g.lineTo(x,y);g.fill()}
 function pkDraw(){const q=S.pk;g.fillStyle='#1f6b2b';g.fillRect(0,0,256,224);g.textAlign='center';g.font='10px DotGothic16,monospace';
  const at=c=>[72+c%3*56,82+(c/3|0)*30],shot=q.a&&q.win==null,f=Math.min(1,q.a/36);
  g.strokeStyle='#fff';g.lineWidth=3;g.strokeRect(44,66,168,92);
  const[kx,ky]=shot?at(q.sel[1-q.k]):[128,128];g.fillStyle='#e8d838';g.fillRect(128+(kx-128)*f-9,112+(ky-112)*f-14,18,28);
  const[bx,by]=shot?at(q.sel[q.k]):[128,190];g.fillStyle='#fff';g.beginPath();g.arc(128+(bx-128)*(shot?f:0),190+(by-190)*(shot?f:0),6,0,7);g.fill();
  if(!q.a)for(let t=0;t<2;t++){const c=q.sel[t];if(c<0||q.hide[t]||(!role&&!opt.two&&t))continue;const[x,y]=at(c);g.strokeStyle=t==q.k?'#3f6':'#f44';g.lineWidth=q.ok[t]?4:2;g.strokeRect(x-22+t*2,y-12+t*2,44-t*4,24-t*4)}
  g.fillStyle='#fff';['あお','オレンジ'].forEach((n,t)=>g.fillText(n+' '+q.res[t].map(v=>v?'○':'×').join(''),128,20+t*14));
  g.fillText(q.win!=null?['あお','オレンジ'][q.win]+'の勝ち':q.a>36?(q.sel[0]!=q.sel[1]?'GOAL!!':'セーブ!'):'キッカー：'+['あお','オレンジ'][q.k]+'　十字で選び A で確定',128,210);
  if(q.res[0].length>=5&&q.win==null)g.fillText('サドンデス',128,52)}
 let paused=false,seen='',speed=0,snd=+(localStorage.getItem('exs')||0),ac=null,bgm=null;
 const unlock=()=>{ac=ac||new AudioContext();ac.resume()};addEventListener('pointerdown',unlock);addEventListener('keydown',unlock);
 function tone(f,d,type='sine',v=.15){if(!ac||snd>1)return;const a=ac.createOscillator(),n=ac.createGain();a.type=type;a.frequency.value=f;n.gain.setValueAtTime(v,ac.currentTime);n.gain.exponentialRampToValueAtTime(.001,ac.currentTime+d);a.connect(n).connect(ac.destination);a.start();a.stop(ac.currentTime+d)}
 function roar(d){if(!ac||snd>1)return;const n=ac.createBufferSource(),buf=ac.createBuffer(1,ac.sampleRate*d,ac.sampleRate),x=buf.getChannelData(0);x.forEach((_,i)=>x[i]=(Math.random()*2-1)*.15*Math.sin(Math.PI*i/x.length));n.buffer=buf;n.connect(ac.destination);n.start()}
 const SAY={'KICK OFF':'キックオフ','THROW IN':'スローイン','GOAL KICK':'ゴールキック','CORNER KICK':'コーナーキック','GOAL!!':'ゴーーール','OFFSIDE':'オフサイド','延長戦':'延長戦','YELLOW CARD':'ファール、イエローカード','RED CARD':'ファール、レッドカード'};
 function sounds(){const b=S.ball,v=b.h?0:Math.hypot(b.vx,b.vy);if(v>speed+1.5)tone(120,.12,'triangle',.4);speed=v;
  const m=S.wait&&!S.rep?S.msg:'';if(m!=seen){seen=m;if(m){if(m=='GOAL!!')roar(2.5);else tone(2900,m=='HALF TIME'?1:.3,'square',.08);
     const w=SAY[m.split(' ').length>2?m.split(' ').slice(0,2).join(' '):m]||SAY[m];if(w&&snd<2&&window.speechSynthesis){const s=new SpeechSynthesisUtterance(w);s.lang='ja-JP';speechSynthesis.speak(s)}}}
  if(bgm){if(snd||S.over||paused)bgm.pause();else if(bgm.paused)bgm.play().catch(()=>{})}}
 const music=()=>{if(bgm)bgm.pause();bgm=new Audio('audio/bgm'+(1+(Math.random()*2|0))+'.mp3');bgm.loop=true;bgm.volume=.35};
 $('sn').textContent=['音 ON','SEのみ','音 OFF'][snd];$('sn').onclick=()=>{snd=(snd+1)%3;localStorage.setItem('exs',snd);$('sn').textContent=['音 ON','SEのみ','音 OFF'][snd]};
 $('fs').onclick=()=>{document.fullscreenElement?document.exitFullscreen():document.documentElement.requestFullscreen?.()};
 const pause=m=>{if(S&&!role&&!S.pk&&!S.rep&&!S.over&&!(m&(B.L|B.R)))paused=!paused};
 addEventListener('keydown',e=>{if(e.key=='Enter'&&!e.repeat)pause(keys[0])});$('start').addEventListener('pointerdown',()=>pause(Object.values(touchBits).reduce((a,c)=>a|c,0)));
 document.addEventListener('visibilitychange',()=>{if(document.hidden&&S&&!role&&!S.over)paused=true});
 const pad=()=>{const p=[...(navigator.getGamepads?.()||[])].find(x=>x);if(!p)return 0;const k=i=>p.buttons[i]?.pressed,[x=0,y=0]=p.axes;
  return[k(12)||y<-.5,k(13)||y>.5,k(14)||x<-.5,k(15)||x>.5,k(1),k(0),k(3),k(2),k(4),k(5),k(9)].reduce((m,v,i)=>v?m|1<<i:m,0)};
 function guide(t){const h=S.ball.h;if(!h||S.wait||S.rep||S.ctl[h.t]!=h||(role?me.slot!=h.t:h.t==1&&!opt.two))return;
  const[x,y]=pt(S.ball.x,S.ball.y),d=S.dir[h.t],gk=!h.i,set=S.set&&S.set.t;g.setLineDash([3,3]);g.lineWidth=1.5;
  for(const k of gk?[-1,0,1]:[0]){g.strokeStyle=!gk||k==(h.gs|0)?['#2f6bff','#ff8a1f'][h.t]:'#fff6';const dx=gk?d:h.fx,dy=gk?k*.6:h.fy,n=Math.hypot(dx,dy)||1;g.beginPath();g.moveTo(x,y);g.lineTo(x+dx/n*45,y+dy/n*31);g.stroke()}g.setLineDash([]);
  t(gk?'上下:角度 A:クリア B:ショート':set=='PK'?'A/B/X:シュート 十字:コース':set=='CORNER KICK'?'A:キック Y/B:パス':set=='FREE KICK'?'A:キック X:シュート Y/B:パス':set=='THROW IN'?'A:スロー(L+Rで遠く) Y/B:パス':set=='KICK OFF'?'Y:パス':'Y:パス A:ロング B:ショート X:シュート',128,210,'#fff',8)}
 function draw(){sounds();if(S.pk)return pkDraw();const b=S.ball,h=b.h;cam.la+=((h?S.dir[h.t]*40:cam.la)-cam.la)*.02;
  const tx=cl(b.x+cam.la,32,W-32),ty=cl(b.y,35,H-35);
  if(Math.hypot(tx-cam.x,ty-cam.y)>300){cam.x=tx;cam.y=ty}else{cam.x+=cl((tx-cam.x)*.1,-3.5,3.5);cam.y+=cl((ty-cam.y)*.08,-3.5,3.5)}
  field();const items=S.P.map(p=>[p.y,()=>man(p)]);items.push([b.y+1,()=>{const[x,y]=pt(b.x,b.y),s=sc(y);g.fillStyle='#0006';g.fillRect(x-3,y-1,6,3);g.fillStyle='#fff';g.strokeStyle='#111';g.lineWidth=1;g.beginPath();g.arc(x,y-(b.z*.6+3)*s,3.5*s,0,7);g.fill();g.stroke()}]);
  items.sort((a,c)=>a[0]-c[0]).forEach(i=>i[1]());
  g.fillStyle='#070b16';g.fillRect(0,0,256,40);const t=(s,x,y,c='#fff',n=10)=>{g.font=n+'px DotGothic16,monospace';g.textAlign='center';g.fillStyle=c;g.fillText(s,x,y)};
  const L=S.left(),sec=Math.ceil(L.f/60),mm=n=>String(n).padStart(2,'0');
  t('あお',40,17,'#2f6bff');t('オレンジ',216,17,'#ff8a1f');t(S.score[0]+' - '+S.score[1],128,18,'#fff',16);
  t(S.added()?'ADD TIME':(L.et?'EX ':'')+mm(sec/60|0)+':'+mm(sec%60),128,34,'#ffe14a');
  for(const p of S.P){if(p.off)continue;g.fillStyle=['#2f6bff','#ff8a1f'][p.t];g.fillRect(20+p.x/W*52,21+p.y/H*16,2,2)}g.fillStyle='#fff';g.fillRect(20+b.x/W*52,21+b.y/H*16,2,2);
  if(S.wait&&S.msg||S.over)t(S.msg,128,110,'#ffe14a',20);
  if(S.rep)t('● REPLAY スロー（STARTでスキップ）',128,54,'#f66');if(paused)t('PAUSE（STARTで再開）',128,120,'#fff',14);g.fillStyle='#2f6bff';g.fillRect(6,7,3,12);g.fillStyle='#ff8a1f';g.fillRect(247,7,3,12);
  [72,166].forEach((x,k)=>['L','S','R'].forEach((c,i)=>t(c,x+i*9,17,[1,0,2][i]==S.form[k]?'#ffe14a':'#6b7aa8',8)));
  const n=b.h||b.last;if(n){const c=['#2f6bff','#ff8a1f'][n.t];g.strokeStyle=c;g.lineWidth=1;g.strokeRect(164.5,24.5,86,12);t(n.no+' '+n.nm,205,34,'#fff',9);if(n.yc){g.fillStyle=n.yc>1?'#e03030':'#ffd400';g.fillRect(242,26,5,8)}}
  guide(t);
  if(S.set&&S.set.t=='KICK OFF'&&!S.wait&&performance.now()%800<500)t('パスでキックオフ',128,160);
  if(role)t(me.slot<0?'観戦中':'あなた：'+['あお','オレンジ'][me.slot],34,220,'#fff',8);
  for(const[x,d]of[[0,1],[256,-1]]){g.fillStyle='#9fb0d833';g.beginPath();g.moveTo(x,120);g.lineTo(x,100);g.lineTo(x+d*28,58);g.lineTo(x+d*34,58);g.fill()}
  g.fillStyle='#fff8';g.fillRect(performance.now()/12%256,39,14,1);if(S.over){if(S.note)t(S.note,128,170);t(S.score[0]+' - '+S.score[1],128,134,'#fff',18);t('タップ / Enter でタイトルへ',128,154)}}
 const back=()=>{if(!role&&S&&S.over){bgm?.pause();S=null;$('menu').hidden=false;keys.fill(0)}};
 C.onclick=back;addEventListener('keydown',e=>{if(e.key=='Enter')back()});
 let buf=[],ws=null,role=null,me=null,sent=-1,sentAt=0,ka=0;
 const send=v=>ws&&ws.readyState==1&&ws.send(typeof v=='string'?v:JSON.stringify(v));
 const pads=h=>document.querySelectorAll('[data-k],#j').forEach(e=>e.style.visibility=h?'hidden':'');
 const view=v=>{if(v)pads(false);$('lob').hidden=v!='lob';$('menu').hidden=v!='menu';$('room').hidden=!me;$('entry').hidden=!!me};
 let cam2=null;const stopCam=()=>{cam2?.getTracks().forEach(t=>t.stop());cam2=null;$('cam').hidden=true};
 async function scan(){if(cam2)return stopCam();const v=$('cam');
  try{cam2=await navigator.mediaDevices.getUserMedia({video:{facingMode:'environment'}});v.srcObject=cam2;v.hidden=false;await v.play()}catch(e){stopCam();return $('err').textContent='カメラを使えません'}
  const det=window.BarcodeDetector&&new BarcodeDetector({formats:['qr_code']}),cv=document.createElement('canvas'),cx=cv.getContext('2d',{willReadFrequently:true});
  const tick=async()=>{if(!cam2)return;let text='';
   if(v.videoWidth)try{if(det)text=(await det.detect(v))[0]?.rawValue;else{cv.width=v.videoWidth;cv.height=v.videoHeight;cx.drawImage(v,0,0);text=jsQR(cx.getImageData(0,0,cv.width,cv.height).data,cv.width,cv.height)?.data}}catch(e){}
   const m=/[?&]room=(\d{4})/.exec(text||'');if(m){$('cd').value=m[1];$('err').textContent='部屋番号を読み取りました。入り方を選んでください';return stopCam()}
   setTimeout(tick,200)};tick()}
 $('scan').onclick=scan;
 const leave=msg=>{stopCam();const w=ws;ws=null;me=role=S=null;if(w)w.close();$('err').textContent=msg||'';view('lob')};
 function connect(mode,code,spec){stopCam();if(!/^\d{4}$/.test(code))return $('err').textContent='部屋番号は4桁の数字です';
  if(ws)ws.close();const w=ws=new WebSocket((location.protocol=='https:'?'wss://':'ws://')+location.host+'/ws?room='+code+'&mode='+mode+'&spec='+spec+'&name='+encodeURIComponent($('nm').value));
  let why='';w.onclose=()=>{if(ws==w)leave(why||'切断されました')};
  w.onmessage=ev=>{const m=JSON.parse(ev.data);
   if(m.t=='s'){if(S&&role=='net'){S.load(m.s);buf.push({t:performance.now(),p:[...S.P,S.ball].map(q=>[q.tx,q.ty])});if(buf.length>40)buf.shift()}}
   else if(m.t=='room'){me=m.pl[m.you];me.code=m.code;me.cfg=m;if(m.ph=='lobby'){S=role=null;view('lob');lobby(m)}}
   else if(m.t=='start'){S=Sim(m.o);S.P.forEach(p=>{p.tx=p.x;p.ty=p.y});S.ball.tx=S.ball.x;S.ball.ty=S.ball.y;role='net';buf=[];sent=-1;paused=false;music();view();pads(me.slot<0)}
   else if(m.t=='chat')$('log').textContent+=m.n+': '+m.m+'\n';
   else if(m.t=='err'||m.t=='left')why=m.m}}
 function lobby(m){$('code').textContent='部屋 '+m.code;const qr=qrcode(0,'M');qr.addData(location.origin+'/?room='+m.code);qr.make();$('qr').src=qr.createDataURL(4,8);$('list').textContent=m.pl.map(p=>(p.slot<0?'観戦':['あお','オレンジ'][p.slot])+' '+p.n+(p.h?'［ホスト］':'')+(p.r?' OK':'')).join('\n');
  $('host').hidden=!me.h;$('cfg').textContent=m.np+'人 / '+m.o.min+'分 / '+(m.o.wall?'壁あり':'壁なし')+' / 延長'+(m.o.extra?'あり':'なし')+' / オフサイド'+(m.o.off?'あり':'なし')+' / COM '+['よわい','ふつう','つよい'][m.o.lvl]}
 $('on').onclick=()=>view('lob');$('back').onclick=()=>{leave();view('menu')};
 $('mk').onclick=()=>connect('create',String(1000+Math.random()*9000|0),0);
 $('jp').onclick=()=>connect('join',$('cd').value.trim(),0);$('js').onclick=()=>connect('join',$('cd').value.trim(),1);
 $('rd').onclick=()=>send({t:'ready',v:!me.r});$('rl').onclick=()=>send({t:'role',role:me.slot<0?'player':'spec'});$('st').onclick=()=>send({t:'start'});
 $('np').onclick=()=>send({t:'cfg',np:3-me.cfg.np});$('tm').onclick=()=>send({t:'cfg',min:me.cfg.o.min==3?5:me.cfg.o.min==5?10:3});
 $('wl').onclick=()=>send({t:'cfg',wall:!me.cfg.o.wall});$('of').onclick=()=>send({t:'cfg',off:!me.cfg.o.off});$('lv').onclick=()=>send({t:'cfg',lvl:(me.cfg.o.lvl+1)%3});$('ex').onclick=()=>send({t:'cfg',extra:!me.cfg.o.extra});
 $('say').onchange=e=>{send({t:'chat',m:e.target.value});e.target.value=''};
 const room=new URLSearchParams(location.search).get('room');if(/^\d{4}$/.test(room)){$('cd').value=room;view('lob')}
 function follow(tb,now){const m=keys[0]|tb;if(me.slot>=0&&(m!=sent||now-sentAt>250)){sent=m;sentAt=now;send('i|'+m)}
  // 80ms遅らせて、前後の状態の間を補間する
  if(!buf.length)return;const rt=performance.now()-80;while(buf.length>2&&buf[1].t<=rt)buf.shift();
  const a=buf[0],c=buf[1]||a,k=cl((rt-a.t)/(c.t-a.t||1),0,1),n=Math.max(1,(c.t-a.t)*.06);
  [...S.P,S.ball].forEach((q,i)=>{const[x,y]=a.p[i],[u,v]=c.p[i],far=Math.hypot(u-x,v-y)>100;q.x=far?u:x+(u-x)*k;q.y=far?v:y+(v-y)*k});
  const[x,y]=a.p[22],[u,v]=c.p[22];S.ball.vx=(u-x)/n;S.ball.vy=(v-y)/n}
 function loop(now){requestAnimationFrame(loop);acc+=Math.min(100,now-(last||now));last=now;
  const tb=Object.values(touchBits).reduce((a,c)=>a|c,0)|pad();
  if(ws&&now-ka>25000){ka=now;send('k')}
  if(role=='net'){acc=0;follow(tb,now);return draw()}
  while(acc>=1000*DT){acc-=1000*DT;if(S&&!paused)S.step([keys[0]|tb,keys[1]])}if(S)draw()}
 requestAnimationFrame(loop)}
if(typeof module!='undefined')module.exports={Sim};else start();
