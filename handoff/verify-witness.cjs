"use strict";
// No dependencies. Exact coefficients in Z[X]/(X^12-X^6+1).
const result = (() => {
const add=(...xs)=>Array.from({length:12},(_,i)=>xs.reduce((s,x)=>s+x[i],0n));
const z=(n)=>[BigInt(n),...Array(11).fill(0n)];
const sc=(x,n)=>x.map(t=>t*BigInt(n));
function mul(a,b){let c=Array(23).fill(0n);for(let i=0;i<12;i++)for(let j=0;j<12;j++)c[i+j]+=a[i]*b[j];for(let i=22;i>=12;i--){c[i-6]+=c[i];c[i-12]-=c[i];}return c.slice(0,12);}
const eq=(a,b)=>a.every((v,i)=>v===b[i]);
const pows=[z(1)], x=Array(12).fill(0n);x[1]=1n;
for(let i=1;i<=36;i++)pows.push(mul(pows[i-1],x));
const E=(e)=>pows[((e%36)+36)%36];
const C=(k,a)=>add(E(4*k*a),E(-4*k*a));
const S=(k,a)=>mul(E(-9),add(E(4*k*a),sc(E(-4*k*a),-1)));
function witness(p,gadget){
 const D=24*p;
 let units=[];
 for(const k of (p===3?[]:gadget?[1,2,4]:[1,2,3,4])){
  const c=a=>C(k,a), s=a=>S(k,a), ns=a=>sc(s(a),-1);
  for(const [u,v,w] of [[c,c,c],[s,ns,c],[c,s,s],[s,c,s]])units.push({u,v,w:z0=>sc(w(z0),3)});
 }
 if(gadget) for(let j=0;j<3;j++)units.push({u:a=>z(6*(a%3===j)-2),v:b=>z(6*(b%3===j)-3),w:t=>z(t%3===2*j%3?2:-1)});
 const pure=units.slice(0,units.length-(gadget?3:0));
 units.push({u:a=>z(1),v:b=>z(0),w:t=>add(z(24),...pure.map(q=>sc(q.w(t),-4)))});
 return {D,units};
}
function check(p,{D,units},delta=0){let failures=0;for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let t=0;t<p;t++){
 let got=add(...units.map((q,j)=>{const h=add(q.u(a),q.v(b));const w=add(q.w(t),z(j===0&&t===0?delta:0));return mul(w,mul(h,h));}));
 if(!eq(got,z((a+b)%p===t?D:0)))failures++;
}return failures;}
function matrixRank109(mat){
 const m=mat.map(r=>r.slice()), norm=n=>((n%109)+109)%109;let rank=0;
 for(let c=0;c<m[0].length;c++){const pivot=m.findIndex((r,i)=>i>=rank&&r[c]!==0);if(pivot===-1)continue;
 [m[pivot],m[rank]]=[m[rank],m[pivot]];let inv=1;while(norm(m[rank][c]*inv)!==1)inv++;
 m[rank]=m[rank].map(z=>norm(z*inv));
 for(let j=rank+1;j<m.length;j++){let f=m[j][c];if(f)m[j]=m[j].map((z,i)=>norm(z-f*m[rank][i]));}
 rank++;}
 return rank;
}
function designRank(p,units){
 // Send ζ36 to a primitive 36th root modulo 109 only if it satisfies Φ36 and has order 36.
 const pow=(u,e)=>{let a=1;for(let i=0;i<e;i++)a=a*u%109;return a};
 const root=Array.from({length:108},(_,i)=>i+1).find(u=>pow(u,36)===1&&pow(u,18)!==1&&pow(u,12)!==1);
 if((pow(root,12)-pow(root,6)+1)%109!==0)throw Error("bad specialization");
 const at=o=>Number((o.reduce((v,n,i)=>v+n*BigInt(pow(root,i)),0n)%109n+109n)%109n);
 const mat=[];for(let a=0;a<p;a++)for(let b=0;b<p;b++)mat.push(units.map(q=>{const h=add(q.u(a),q.v(b));return at(mul(h,h));}));
 return {rank:matrixRank109(mat),root};
}
const out=[];
for(const [p,g,H] of [[3,true,4],[9,false,17],[9,true,16]]){
 const w=witness(p,g);if(H!==w.units.length)throw Error("width");
 const f=check(p,w), planted=check(p,w,1);if(f!==0||planted===0)throw Error(JSON.stringify({p,H,f,planted}));
 if(!w.units.every(q=>Array.from({length:p},(_,t)=>q.w(t)).some(v=>!eq(v,z(0)))))throw Error("dead readout");
 out.push({p,H,eqs:p**3,failures:f,planted,design:designRank(p,w.units)});
}
return out;
})();
console.log(JSON.stringify(result, null, 2));
