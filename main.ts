import{mkdirSync as MD,readdirSync as RD,readFileSync as RF,writeFileSync as WF,statSync as ST}from'node:fs';import{join as J}from'node:path';
const PE=process.env,IN=PE.MAKEFUN_INPUT_DIR||'/input',OUT=PE.MAKEFUN_OUTPUT_DIR||'/output',M=Math;
let wk=0,st=0;const FA=n=>new Float64Array(n),IA=n=>new Int32Array(n),U8=n=>new Uint8Array(n),I8=n=>new Int8Array(n),mn=Math.min,mxx=Math.max,F2=(n,f)=>{for(let i=0;i<n;i++)f(i)};const AL=U8(4096),AE=U8(4096),IN1=1e18,F=FA(30000),B=FA(30000),AC=IA(30000),AO=IA(4096),SN=IA(4096);
const ps=t=>{const L=t.trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number)),[W,H]=L[0],nm=a=>a.length==1&&a[0]==0?[]:a;const rc=(a,b)=>L.slice(a,b).map(nm);return{W,H,rows:rc(1,1+H),cols:rc(1+H,1+H+W)}};
const au=c=>{const m=c.length,bs=[];let S=0;for(let j=0;j<m;j++){bs.push(S);S+=c[j]+1}const dn=S++;const oF=IA(S).fill(-1),oE=IA(S).fill(-1),ac=U8(S);for(let j=0;j<m;j++){const l=c[j];for(let r=0;r<=l;r++){const s=bs[j]+r;if(r<l)oF[s]=bs[j]+r+1;if(r==0)oE[s]=s;if(r==l)oE[s]=j+1<m?bs[j+1]:dn}}oE[dn]=dn;ac[dn]=1;if(m>0)ac[bs[m-1]+c[m-1]]=1;return{S,oF,oE,ac}}
const fa=(A,n)=>{const{S,oF,oE}=A,act=[0],off=[0,1],sn=IA(S);for(let i=0;i<n;i++){for(let a=off[i];a<off[i+1];a++){const s=act[a];let t=oF[s];if(t>=0&&sn[t]!=i+1){sn[t]=i+1;act.push(t)}t=oE[s];if(t>=0&&sn[t]!=i+1){sn[t]=i+1;act.push(t)}}off.push(act.length)}let w=0;for(let i=0;i<n;i++)w+=off[i+1]-off[i];return{act:Int32Array.from(act),off:Int32Array.from(off),wk:w}}
const dp=(A,n,md,wF,wE,o1,o2,bp)=>{const{S,oF,oE,ac,fa:f}=A;wk+=f.wk;const AC2=f.act,AO2=f.off;F[0]=md?0:1;
for(let i=0;i<n;i++){const cu=i*S,nx=(i+1)*S;let sm=0;for(let a=AO2[i+1];a<AO2[i+2];a++)F[nx+AC2[a]]=md?IN1:0;const wf=wF[i],we=wE[i];
for(let a=AO2[i];a<AO2[i+1];a++){const s=AC2[a],v=F[cu+s];let t=oF[s];
if(md){if(t>=0){const nv=v+wf;if(nv<F[nx+t])F[nx+t]=nv}t=oE[s];if(t>=0){const nv=v+we;if(nv<F[nx+t])F[nx+t]=nv}}
else{if(!v)continue;if(t>=0){F[nx+t]+=v*wf;sm+=v*wf}t=oE[s];if(t>=0){F[nx+t]+=v*we;sm+=v*we}}}
if(!md){if(sm<=0)return 0;const iv=1/sm;for(let a=AO2[i+1];a<AO2[i+2];a++)F[nx+AC2[a]]*=iv}}
let tt=md?IN1:0;for(let a=AO2[n];a<AO2[n+1];a++){const s=AC2[a];B[n*S+s]=md?ac[s]?0:IN1:ac[s];if(ac[s])tt=md?mn(tt,F[n*S+s]):tt+F[n*S+s]}
if(md?tt>=IN1:tt<=0)return md?IN1:0;
for(let i=n-1;i>=0;i--){const cu=i*S,nx=(i+1)*S;let sm=0,bf=IN1,be=IN1;const wf=wF[i],we=wE[i];
for(let a=AO2[i];a<AO2[i+1];a++){const s=AC2[a];let bs=md?IN1:0,t=oF[s];
if(md){if(t>=0){const nv=wf+B[nx+t];if(nv<bs)bs=nv;const mv=F[cu+s]+nv;if(mv<bf)bf=mv}t=oE[s];if(t>=0){const nv=we+B[nx+t];if(nv<bs)bs=nv;const mv=F[cu+s]+nv;if(mv<be)be=mv}}
else{if(t>=0)bs+=wf*B[nx+t];t=oE[s];if(t>=0)bs+=we*B[nx+t];sm+=bs}
B[cu+s]=bs}
if(md){o1[i]=bf;o2[i]=be}else{if(sm<=0)return 0;const iv=1/sm;for(let a=AO2[i];a<AO2[i+1];a++)B[cu+AC2[a]]*=iv}}
if(md){if(bp){let s=0;for(let i=0;i<n;i++){const nx=(i+1)*S,tf=oF[s],te=oE[s],cf=tf>=0?wF[i]+B[nx+tf]:IN1,ce=te>=0?wE[i]+B[nx+te]:IN1;if(cf<=ce){bp[i]=1;s=tf}else{bp[i]=0;s=te}}}return tt}
for(let i=0;i<n;i++){const cu=i*S,nx=(i+1)*S;let f2=0,e2=0;for(let a=AO2[i];a<AO2[i+1];a++){const s=AC2[a],v=F[cu+s];if(!v)continue;let t=oF[s];if(t>=0)f2+=v*wF[i]*B[nx+t];t=oE[s];if(t>=0)e2+=v*wE[i]*B[nx+t]}o1[i]=f2+e2>0?f2/(f2+e2):.5}
return 1}
const solve=(p,bd,sb,ST8)=>{
const{W,H,rows,cols}=p,N=W*H,w0=wk,mx=mxx(W,H);
const mkA=(cs,n)=>cs.map(c=>{const A=au(c);A.fa=fa(A,n);return A}),rA=mkA(rows,W),cA=mkA(cols,H);
const wF=FA(mx),wE=FA(mx),pf=FA(mx),cF=FA(mx),cE=FA(mx),mF=FA(mx),mE=FA(mx),bp=I8(mx),cFc=U8(mx),cEc=U8(mx),lc=I8(mx),kc=U8(256);
let seed=sb;const rnd=()=>{seed=seed*1103515245+12345&2147483647;return seed/2147483647},left=()=>bd-(wk-w0),G=(r,l,i)=>r?l*W+i:i*W+l,LN=f=>{for(let r=1;r>=0;r--){const NL=r?H:W,n=r?W:H;for(let l=0;l<NL;l++)if(f(r,l,n)==0)break}},LN2=f=>{for(let r=1;r>=0;r--){const NL=r?H:W,n=r?W:H;for(let l=0;l<NL;l++)if(f(r,l,n)==0)return}};
const bl=(A,n,ce,cap)=>{const{S,oF,oE,ac}=A;for(let i=0;i<n;i++){AL[i]=ce[i]!=0?1:0;AE[i]=ce[i]!=1?1:0}AC[0]=0;AO[0]=0;AO[1]=1;for(let i=0;i<n;i++){st++;let nb=AO[i+1];for(let a=AO[i];a<AO[i+1];a++){const s2=AC[a];let t=oF[s2];if(t>=0&&AL[i]&&SN[t]!=st){SN[t]=st;AC[nb++]=t}t=oE[s2];if(t>=0&&AE[i]&&SN[t]!=st){SN[t]=st;AC[nb++]=t}}AO[i+2]=nb;if(nb==AO[i+1])return 0}let any=0;for(let a=AO[n];a<AO[n+1];a++)if(ac[AC[a]])any=1;if(!any)return 0;let tt=1;
if(cap){F[0]=1;for(let i=0;i<n;i++){const cu=i*S,nx=(i+1)*S;for(let a=AO[i+1];a<AO[i+2];a++)F[nx+AC[a]]=0;for(let a=AO[i];a<AO[i+1];a++){const s=AC[a],v=F[cu+s];let t=oF[s];if(t>=0&&AL[i])F[nx+t]=mn(cap,F[nx+t]+v);t=oE[s];if(t>=0&&AE[i])F[nx+t]=mn(cap,F[nx+t]+v)}}tt=0;for(let a=AO[n];a<AO[n+1];a++){const s=AC[a];B[n*S+s]=ac[s]?1:0;if(ac[s])tt=mn(cap,tt+F[n*S+s])}if(!tt)return 0}
else for(let a=AO[n];a<AO[n+1];a++)B[n*S+AC[a]]=ac[AC[a]]?1:0;
for(let i=n-1;i>=0;i--){const cu=i*S,nx=(i+1)*S;wk+=AO[i+1]-AO[i];let cf=0,ce2=0;for(let a=AO[i];a<AO[i+1];a++){const s=AC[a];let ok=0,t=oF[s];if(t>=0&&AL[i]&&B[nx+t]){ok=1;if(!cap||F[cu+s]>0)cf=1}t=oE[s];if(t>=0&&AE[i]&&B[nx+t]){ok=1;if(!cap||F[cu+s]>0)ce2=1}B[cu+s]=ok}cFc[i]=cf;cEc[i]=ce2;if(!cf&&!ce2)return 0}
return tt}
const LC=Array.from({length:H+W},()=>new Map());
const li2=(li,A,n,arr,bs,sr)=>{F2(n,i=>kc[i]=arr[bs+i*sr]+1);const k=String.fromCharCode.apply(null,kc.subarray(0,n)),m=LC[li],h=m.get(k);if(h){wk+=12;cFc.set(h.cf);cEc.set(h.ce);return h.count}F2(n,i=>lc[i]=arr[bs+i*sr]);const ct=bl(A,n,lc,1e5);if(m.size>4000)m.clear();m.set(k,{cf:cFc.slice(0,n),ce:cEc.slice(0,n),count:ct});return ct}
const pIn=U8(4096),pQ=IA(8192);
const pq=(gg,sd,info)=>{let qh=0,qt=0;if(sd){for(const li of sd)if(!pIn[li]){pQ[qt++]=li;pIn[li]=1}}else for(let i=0;i<H+W;i++){pQ[qt++]=i;pIn[i]=1}while(qh<qt){const li=pQ[qh++];pIn[li]=0;info?.proc?.push(li);const r=li<H,l=r?li:li-H,n=r?W:H;if(!li2(li,r?rA[l]:cA[l],n,gg,r?l*W:l,r?1:W)){if(info)info.badLine=li;while(qh<qt)pIn[pQ[qh++]]=0;return 0}for(let i=0;i<n;i++){const gi=G(r,l,i);if(gg[gi]<0&&cFc[i]^cEc[i]){const nb=r?H+i:i;gg[gi]=cFc[i];if(info)info.fd=(info.fd|0)+1;if(!pIn[nb]){pQ[qt++]=nb;pIn[nb]=1}}}}return 1}
const RB=()=>({g:best,bestE}),RG=r=>({g:r,bestE:0}),DF=d=>{for(let i=0;i<N;i++)X[i]=d[i]>=0?d[i]:bel[i]>=.5?1:0};
const g0=I8(N).fill(-1);if(!pq(g0,null,null))return{g:I8(N),bestE:1e9};
const fx=g0.slice();let unk=0;for(const v of g0)if(v<0)unk++;if(!unk)return RG(g0);
let dTo=false;const aA=FA(N);let aI=1;
const bump=li=>{if(li<0)return;if(li<H){for(let x=0;x<W;x++)aA[li*W+x]+=aI}else{const x=li-H;for(let y=0;y<H;y++)aA[y*W+x]+=aI}aI*=1.04;if(aI>1e7){for(let i=0;i<N;i++)aA[i]*=1e-7;aI*=1e-7}}
const bel=FA(N).fill(.5);F2(N,i=>{if(fx[i]>=0)bel[i]=fx[i]});if(ST8)bel.set(ST8.b);
const par=IA(N),cC=IA(N),rO=IA(N);
const dfs2=(gg,cn,end,gd,nz,dp,mode)=>{
if(wk>end){dTo=true;return null}
const tC=(ng,sd)=>{const nc=cn.slice(),i2={proc:[]};if(!pq(ng,sd,i2)){bump(i2.badLine??-1);return-2}for(const li of i2.proc)nc[li]=-1;const r=dfs2(ng,nc,end,gd,nz,dp+1,mode);return r||(dTo?-1:0)};
while(1){
for(let i=0;i<N;i++)par[i]=i;
const find=a=>{while(par[a]!=a){par[a]=par[par[a]];a=par[a]}return a},uni=(a,b)=>{a=find(a);b=find(b);if(a!=b)par[a]=b};
LN((r,l,n)=>{let f=-1;for(let i=0;i<n;i++){const gi=G(r,l,i);if(gg[gi]<0){if(f<0)f=gi;else uni(f,gi)}}});
const roots=[];let any=0;
for(let i=0;i<N;i++)if(gg[i]<0){any=1;const r=find(i);rO[i]=r;if(cC[r]==0)roots.push(r);cC[r]++}
if(!any)return gg;
let bRoot=-1,bSz=1/0;for(const r of roots){const s=cC[r];if(s<bSz){bSz=s;bRoot=r}cC[r]=0}
let bL=-1,bC=1/0,bR=1,bA=-1;
let dead=0;LN2((r,l,n)=>{let inC=0,la=0;for(let i=0;i<n;i++){const gi=G(r,l,i);if(gg[gi]<0){la+=aA[gi];if(rO[gi]==bRoot)inC=1}}if(!inC)return;const li=r?l:H+l;if(cn[li]<0)cn[li]=li2(li,r?rA[l]:cA[l],n,gg,r?l*W:l,r?1:W);const c=cn[li];if(!c){dead=1;return 0}if(c<bC||c==bC&&la>bA){bC=c;bL=l;bR=r;bA=la}});if(dead)return null;
if(bL<0)return gg;
if(bC>192){
let bi=-1;
{
const A2=bR?rA[bL]:cA[bL],nn=bR?W:H,c2=I8(nn);
for(let i=0;i<nn;i++)c2[i]=gg[G(bR,bL,i)];
let bs=1/0;
for(let i=0;i<nn;i++){if(c2[i]>=0)continue;c2[i]=0;const c0=li2(bR?bL:H+bL,A2,nn,c2,0,1);c2[i]=1;const c1=li2(bR?bL:H+bL,A2,nn,c2,0,1);c2[i]=-1;const s=M.log(c0+1)+M.log(c1+1)-mn(3,aA[G(bR,bL,i)]*.02);if(s<bs){bs=s;bi=G(bR,bL,i)}}
if(bi<0)for(let i=0;i<nn;i++){const gi=G(bR,bL,i);if(gg[gi]<0){bi=gi;break}}
}
if(bi<0)return gg;
const x=bi%W,y=bi/W|0,ord=gd[bi]==1?[1,0]:[0,1];
for(const v of ord){
if(wk>end){dTo=true;return null}
const ng=gg.slice();ng[bi]=v;
const r=tC(ng,[y,H+x]);if(r==-2){aA[bi]+=aI;continue}if(r)return r==-1?null:r;
}
return null;
}
const A=bR?rA[bL]:cA[bL],n=bR?W:H,ce=I8(n);
for(let i=0;i<n;i++)ce[i]=gg[G(bR,bL,i)];
if(!bl(A,n,ce,0))return null;
const{S,oF,oE,ac}=A,Bb=B.slice(0,(n+1)*S),pl2=[],cu2=I8(n),loA=[];
for(let i=0;i<n;i++){const b=mn(.999,mxx(.001,bel[G(bR,bL,i)]));loA.push(M.log(b/(1-b)))}
const gen=(i,s)=>{
if(pl2.length>=192)return;
if(i==n){if(ac[s])pl2.push(cu2.slice());return}
const c=ce[i],gi=G(bR,bL,i),lo=loA[i],op=[];
let t=oF[s];if(t>=0&&c!=0&&Bb[(i+1)*S+t])op.push([1,t,lo+(gd[gi]==1?1.2:0)]);
t=oE[s];if(t>=0&&c!=1&&Bb[(i+1)*S+t])op.push([0,t,-lo+(gd[gi]==0?1.2:0)]);
op.sort((a,b2)=>b2[2]-a[2]);
for(const[v,t2]of op){cu2[i]=v;gen(i+1,t2);if(pl2.length>=192)return}
};gen(0,0);
const sc2=pl2.map(pl=>{let sc=0;for(let i=0;i<n;i++){sc+=pl[i]?loA[i]:-loA[i];if(pl[i]==gd[G(bR,bL,i)])sc+=1.2}return[sc+nz*rnd(),pl]}).sort((a,b)=>b[0]-a[0]);
for(const[,pl]of sc2){
if(wk>end){dTo=true;return null}
const ng=gg.slice(),sd=[];
for(let i=0;i<n;i++){const gi=G(bR,bL,i);if(ng[gi]<0)ng[gi]=pl[i];sd.push(bR?H+i:i)}
const r=tC(ng,sd);if(r==-2)continue;if(r)return r==-1?null:r;
}
return null;
}
}
const exF=(gg,bad,rd)=>{
const fc2=i=>{if(fx[i]<0)gg[i]=-1},nb=()=>{const ad=[];F2(N,i=>{if(gg[i]<0){const x=i%W,y=i/W|0;if(x>0)ad.push(i-1);if(x<W-1)ad.push(i+1);if(y>0)ad.push(i-W);if(y<H-1)ad.push(i+W)}});for(const i of ad)fc2(i)},lw=k=>LN((r,l,n)=>{let c=0;for(let i=0;i<n;i++)if(gg[G(r,l,i)]<0)c++;if(c>=k)for(let i=0;i<n;i++)fc2(G(r,l,i))});
if(bad<0){if(rd%2==0)nb();else lw(rd>=3?2:3);return}
const r=bad<H,l=r?bad:bad-H,n=r?W:H,ce=[];
for(let i=0;i<n;i++){ce.push(G(r,l,i));fc2(G(r,l,i))}
if(rd==1||rd>=4)nb();else if(rd==2)lw(3);
else if(rd==3)for(const i of ce){const x=i%W,y=i/W|0;if(r)F2(H,yy=>fc2(yy*W+x));else F2(W,xx=>fc2(y*W+xx))}
};
const FC=g=>{let c=0;for(const v of g)if(v<0)c++;return c};
const rD=(gg,sl,gd,nz,mode)=>{
const end=wk+sl;let cs=mxx(3e6,sl/6),rd=0,ch=0;
while(wk<end&&rd<10){
const tg=gg.slice(),info={};
if(!pq(tg,null,info)){exF(gg,info.badLine??-1,rd++);if(FC(gg)>3600)return null;continue}
dTo=false;const cn=FA(H+W).fill(-1);
const r=dfs2(tg,cn,mn(end,wk+cs),gd,nz+ch*.8,0,(mode??0)^(ch%2));
if(r)return r;
if(dTo){ch++;cs*=1.6;continue}
exF(gg,-1,rd++);if(FC(gg)>3600)return null;
}
dTo=wk>=end;return null;
}
if(!ST8&&unk<=60){const gd=I8(N);for(let i=0;i<N;i++)gd[i]=fx[i]>=0?fx[i]:0;const r=rD(g0.slice(),bd,gd,0);if(r)return RG(r)}
const X=I8(N);let best=null,bestE=1/0;
const energy=Xx=>{let E=0;LN((r,l,n)=>{for(let i=0;i<n;i++){const v=Xx[G(r,l,i)];cF[i]=1-v;cE[i]=v}E+=dp(r?rA[l]:cA[l],n,1,cF,cE,mF,mE,null)});return E}
const cons=Xx=>{const E=energy(Xx);if(E<bestE){bestE=E;best=Xx.slice()}return E}
if(ST8){best=ST8.B.slice();bestE=ST8.E;if(ST8.A){aA.set(ST8.A);aI=ST8.I??1}}
const rM=FA(N).fill(.5),cM=FA(N).fill(.5);
F2(N,i=>{if(fx[i]>=0)rM[i]=cM[i]=fx[i]});
let bI=0;
const bpR=(mI2,eW,mk,ref)=>{
let stale=0,lE=1/0,lC=0;
for(let it=0;it<mI2&&wk<eW;it++){
bI++;const DP=bI<20?.25:.45;
LN((r,l,n)=>{const msg=r?rM:cM,oth=r?cM:rM;
for(let i=0;i<n;i++){const gi=G(r,l,i);if(mk[gi]>=0){wF[i]=mk[gi]?1:0;wE[i]=mk[gi]?0:1}else{wF[i]=oth[gi];wE[i]=1-oth[gi]}}
if(!dp(r?rA[l]:cA[l],n,0,wF,wE,pf))return 0;
for(let i=0;i<n;i++){const gi=G(r,l,i);if(mk[gi]>=0)continue;const mf=pf[i]/mxx(wF[i],1e-9),me=(1-pf[i])/mxx(wE[i],1e-9);let nm=mf/(mf+me);nm=mn(1-1e-4,mxx(1e-4,nm));msg[gi]=(1-DP)*nm+DP*msg[gi]}
});
const rho=ref&&best?.03+.22*(it/mI2):0;let cf=0;for(let i=0;i<N;i++){if(mk[i]>=0){bel[i]=mk[i];continue}if(rho){rM[i]=rM[i]*(1-rho)+rho*best[i];cM[i]=cM[i]*(1-rho)+rho*best[i]}const a=rM[i]*cM[i],b=(1-rM[i])*(1-cM[i]);bel[i]=a/(a+b);cf+=M.abs(bel[i]-.5)}cf/=N;
if(it%3==2||it==mI2-1){
DF(mk);
const E=cons(X);if(E==0)return 1;
if(E>=lE)stale++;else stale=0;lE=E;
if(stale>=8&&M.abs(cf-lC)<.004&&bI>40)break;lC=cf;
}
}
return !bestE;
}
if(!ST8)bpR(180,w0+bd*.30,fx);
if(!bestE)return RB();
let dBail=false;
const decm=dE=>{
const dec=fx.slice();let bS=100,bail=0;
while(wk<dE&&!bail){
const ord=[];F2(N,i=>{if(dec[i]<0)ord.push(i)});
if(!ord.length)break;
ord.sort((a,b)=>M.abs(bel[b]-.5)-M.abs(bel[a]-.5));
const bt=ord.slice(0,bS),tr=dec.slice(),sd=[];
for(const i of bt){tr[i]=bel[i]>=.5?1:0;sd.push(i/W|0,H+i%W)}
if(pq(tr,sd,null)){dec.set(tr);bS=mn(160,bS*2);bpR(5,dE,dec);if(!bestE)break}
else if(bS>1)bS=mxx(1,bS>>1);
else{const i=bt[0],tr2=dec.slice();tr2[i]=bel[i]>=.5?0:1;if(pq(tr2,[i/W|0,H+i%W],null)){dec.set(tr2);bS=60;bpR(5,dE,dec);if(!bestE)break}else bail=1}
}
DF(dec);
cons(X);dBail=bail;return dec;
}
if(!ST8){
const dec=decm(w0+bd*.50);
if(!bestE)return RB();
DF(dec);
const gd=X.slice();let du=0;for(const v of dec)if(v<0)du++;
const r=rD(dec.slice(),mn(bd*(dBail?.10:.30),mxx(0,w0+bd*.55-wk)),gd,.3,1);
if(r)return RG(r);
}
const rD2=FA(H),cD2=FA(W),rMF=FA(N),rME=FA(N),cMF=FA(N),cME=FA(N),rBp=I8(N),cBp=I8(N);
const lMc=(r,l)=>{const n=r?W:H;for(let i=0;i<n;i++){const v=X[G(r,l,i)];cF[i]=1-v;cE[i]=v}const d=dp(r?rA[l]:cA[l],n,1,cF,cE,mF,mE,bp);if(r)rD2[l]=d;else cD2[l]=d;for(let i=0;i<n;i++){const gi=G(r,l,i);if(r){rMF[gi]=mF[i];rME[gi]=mE[i];rBp[gi]=bp[i]}else{cMF[gi]=mF[i];cME[gi]=mE[i];cBp[gi]=bp[i]}}}
const rA2=()=>{for(let y=0;y<H;y++)lMc(1,y);for(let x=0;x<W;x++)lMc(0,x);let E=0;for(const v of rD2)E+=v;for(const v of cD2)E+=v;return E}
const fD=i=>{const x=i%W,y=i/W|0,v=X[i],rn=mn((v?rMF[i]:rME[i])+1,(v?rME[i]:rMF[i])-1),cn=mn((v?cMF[i]:cME[i])+1,(v?cME[i]:cMF[i])-1);return rn-rD2[y]+cn-cD2[x]}
if(!bestE)return RB();
if(bestE<=15){for(const lv of[4,3]){if(left()<=bd*.1)break;const gg=bF(lv,best.slice()),r=rD(gg,bd*.22,best.slice(),.2,1);if(r)return RG(r)}}
if(bestE>35&&left()>bd*.25){
bpR(70,wk+bd*.07,fx,true);
if(!bestE)return RB();
const dec2=decm(wk+bd*.06);
if(!bestE)return RB();
DF(dec2);
const r2=rD(dec2.slice(),mn(bd*.08,left()*.4),X.slice(),.6,1);
if(r2)return RG(r2);
if(!bestE)return RB();
}
const fDfs=(eW,inc)=>{
if(!bestE)return 1;
X.set(inc?inc.g:best);let E=rA2();const E0=E,flipped=new Set(),vis=new Set();
const lN=(i,r)=>{const v=X[i];return r?mn((v?rMF[i]:rME[i])+1,(v?rME[i]:rMF[i])-1):mn((v?cMF[i]:cME[i])+1,(v?cME[i]:cMF[i])-1)};
let fn=0;
const rec=(dp,Ec)=>{
if(!Ec){best=X.slice();bestE=0;return 1}
if(wk>eW||dp>=60||Ec>E0+(E0<=12?14:8))return 0;
const cm=[],cv2=new Float64Array(N).fill(1/0),dm=E0<=12?3:2;
LN((r,l,n)=>{const DD=r?rD2:cD2;if(DD[l]>0)for(let i2=0;i2<n;i2++){const i=G(r,l,i2);if(fx[i]<0&&!flipped.has(i)&&cv2[i]==1/0){const d=fD(i);if(lN(i,r)<=DD[l]+1&&d<=dm||d<0){cm.push(i);cv2[i]=d+fn*rnd()}}}});
const cd=cm.sort((a,b)=>cv2[a]-cv2[b]||M.abs(bel[a]-.5)-M.abs(bel[b]-.5)).slice(0,E0<=12?32:24).map(i=>[i,fD(i)]);
for(const[i,d]of cd){
if(wk>eW)return 0;
X[i]^=1;flipped.add(i);
const k=[...flipped].sort((a,b)=>a-b).join(',');
if(!vis.has(k)){vis.add(k);lMc(1,i/W|0);lMc(0,i%W);if(rec(dp+1,Ec+d))return 1}
X[i]^=1;flipped.delete(i);lMc(1,i/W|0);lMc(0,i%W);
}
return 0;
}
for(const nz of[0,.7,1.5,3,5]){if(wk>eW)break;fn=nz;X.set(inc?inc.g:best);E=rA2();flipped.clear();vis.clear();if(rec(0,E))return 1}
return 0;
}
if(bestE<=60&&left()>0){
fDfs(mn(w0+bd,wk+bd*(bestE<=12?.22:.12)),null);if(!bestE)return RB()
}
function bF(lv,gd){
X.set(gd);rA2();
const gg=I8(N),sus=U8(N);
F2(N,i=>sus[i]=rBp[i]!=gd[i]||cBp[i]!=gd[i]?1:0);
const d=[3,3,6,6,9,12,0,0][lv]??4,iR=U8(H),iC=U8(W);
const BA=[iC,iR],BD=[cD2,rD2],BB=[cBp,rBp],BN=[W,H];
LN((r,l,n)=>{if(BD[r][l]>0){for(let yy=mxx(0,l-d);yy<=mn(BN[r]-1,l+d);yy++)BA[r][yy]=1;for(let i=0;i<n;i++)if(BB[r][G(r,l,i)]!=gd[G(r,l,i)])for(let xx=mxx(0,i-d);xx<=mn(BN[1-r]-1,i+d);xx++)BA[1-r][xx]=1}});
if(lv==8){
iR.fill(0);iC.fill(0);const ss=[];for(let i=0;i<N;i++)if(sus[i])ss.push(i);
const c=ss.length?ss[rnd()*ss.length|0]:rnd()*N|0,cx=c%W,cy=c/W|0,dd=6+(rnd()*7|0);
for(let yy=mxx(0,cy-dd);yy<=mn(H-1,cy+dd);yy++)iR[yy]=1;
for(let xx=mxx(0,cx-dd);xx<=mn(W-1,cx+dd);xx++)iC[xx]=1;
}
for(let i=0;i<N;i++){
const x=i%W,y=i/W|0;if(fx[i]>=0){gg[i]=fx[i];continue}
let fr=lv==7||(lv%2?iR[y]||iC[x]:iR[y]&&iC[x])||lv<6&&sus[i]||lv==5&&M.abs(bel[i]-.5)<.4;
if(lv==6)fr=!((bel[i]>.985||bel[i]<.015)&&(bel[i]>.5?1:0)==gd[i]);
gg[i]=fr?-1:gd[i];
}
return gg;
}
const att=bestE<=15?[[1,0],[2,.4],[5,.6],[3,.4],[4,.6],[1,2],[8,.3],[5,3],[6,.6],[3,3],[8,2],[7,.6],[7,3]]:[[0,0],[1,0],[8,.3],[2,.4],[3,.4],[8,1],[1,2],[4,.6],[5,.6],[8,2],[3,3],[6,.6],[5,3],[8,3],[7,.6],[7,3]];
let aI2=ST8?ST8.a:0;const a0=aI2;
while(left()>0&&bestE>0){
const[lv,nz]=att[mn(aI2,att.length-1)];aI2++;
const gd=best.slice(),gg=bF(lv,gd),sl=mn(left(),mxx(4e6,bd*.22*1.5**(aI2-a0-1)));
const r=rD(gg,sl,gd,nz,aI2%2);
if(r)return RG(r);
if(aI2%3==0&&left()>0){
seed=seed*2654435761>>>0;
if(!bestE)return RB();
if(!bestE)return RB();
if(bestE<=60){fDfs(mn(w0+bd,wk+bd*.06),null);if(!bestE)return RB()}
}
if(aI2-a0>att.length+8)break;
}
return{g:best,bestE,state:{b:bel.slice(),B:best.slice(),E:bestE,a:aI2,s:seed,A:aA.slice(),I:aI}};
}
const ids=RD(IN).sort().filter(id=>ST(J(IN,id)).isDirectory()),pz=ids.map(id=>({id,p:ps(RF(J(IN,id,'puzzle.txt'),'utf8'))})),TW=4.6e8;let solved=0;
const rO=(q,bd,sb,st)=>{const r=solve(q.p,bd,sb,st);q.r=r;q.ok=!r.bestE;return q.ok};
for(const q of pz){const N=q.p.W*q.p.H;if(rO(q,N<1000?4e6:N<2500?3e7:7e7,1234567+N*97+q.p.W*131+q.p.H*17))solved++}
for(let rd=2;rd<=6;rd++){
const un=pz.filter(q=>!q.ok);if(!un.length)break;
const pool=mxx(0,TW-wk);if(pool<4e6)break;
const each=mn(9e7,pool/un.length);
for(const q of un){if(TW-wk<2e6)break;if(rO(q,each,987654321+rd*7919+q.p.W*31+q.p.H*57,q.r.state))solved++}
}
for(const q of pz){MD(J(OUT,q.id),{recursive:true});const ls=[];for(let y=0;y<q.p.H;y++){let t='';for(let x=0;x<q.p.W;x++)t+=q.r.g[y*q.p.W+x]?'#':'.';ls.push(t)}WF(J(OUT,q.id,'solution.txt'),ls.join('\n')+'\n')}
