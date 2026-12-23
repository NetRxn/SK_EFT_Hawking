// Run: node papers/D8/toffoli_exact_search.mjs
// Exact three-qubit Clifford+CCZ, no ancillas, ignoring global phase.
// Z denotes CCZ; best: 9 is the sentinel for no match through four.
// Method and coverage proof: SK_EFT_Hawking issue #349.
// See Mukhopadhyay, arXiv:2401.08950, for related synthesis methods.
// Separate from the Pauli-transfer minor lower bound and its Lean formalization.
import assert from 'node:assert/strict';

console.log((() => {
const eye=new Int32Array(128);
for(let i=0;i<8;i++)eye[18*i]=1;
const pop=x=> (x&1)+((x>>1)&1)+((x>>2)&1);
const pa=Array.from({length:64},(_,p)=>Array.from({length:8},(_,j)=>{const a=p>>3,b=p&7;return [j^a, (pop(a&b)+2*pop(b&j))&3]}));
const scale=(m,n)=>m.map(x=>x*n);
const times=(a,b)=>{const out=new Int32Array(128);for(let i=0;i<8;i++)for(let k=0;k<8;k++){const ai=16*i+2*k,ar=a[ai],aj=a[ai+1];if(!ar&&!aj)continue;for(let j=0;j<16;j+=2){const br=b[16*k+j],bj=b[16*k+j+1];out[16*i+j]+=ar*br-aj*bj;out[16*i+j+1]+=ar*bj+aj*br;}}return out;};
const adj=m=>m.map((_,i)=>m[16*((i>>1)&7)+2*(i>>4)+(i&1)]*(i&1?-1:1));
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
const apply=(p,a)=>{const out=new Int32Array(128);for(let j=0;j<8;j++){const [i,q]=pa[p][j];for(let k=0;k<16;k+=2){const r=a[16*j+k],s=a[16*j+k+1];out[16*i+k]=[r,-s,-r,s][q];out[16*i+k+1]=[s,r,-s,-r][q];}}return out;};
const plus=p=>apply(p,eye).map((x,i)=>x+eye[i]);
const comm=(a,b)=>((pop((a>>3)&b)+pop((b>>3)&a))&1)===0;
const reps=[],seen=new Set();
for(let a=1;a<64;a++)for(let b=a+1;b<64;b++)if(comm(a,b))for(let c=b+1;c<64;c++)if(c!==(a^b)&&comm(a,c)&&comm(b,c)){
 const key=[a,b,c,a^b,b^c,a^c,a^b^c].sort((x,y)=>x-y).join(',');
 if(!seen.has(key)){seen.add(key);reps.push([a,b,c]);}
}
const R=reps.map(([a,b,c])=>times(times(plus(a),plus(b)),plus(c)).map((x,i)=>4*eye[i]-x));
if(R.length!==135||!R.every(r=>eq(adj(r),r)&&eq(times(r,r),scale(eye,16)))) throw Error('generators');
const M=[scale(eye,16)], labels=[[]];
for(let i=0;i<R.length;i++){M.push(scale(R[i],4));labels.push([i]);}
for(let i=0;i<R.length;i++)for(let j=0;j<R.length;j++){M.push(times(R[i],R[j]));labels.push([i,j]);}
const generators=[1,2,4,8,16,32];
function conj(A,Ad,p) { return times(Ad,apply(p,A)); }
function coeff(t,p) {
 let s=0;for(let j=0;j<8;j++){const [i,k]=pa[p][j];const ix=16*i+2*j;s+=(k===0?t[ix]:k===1?t[ix+1]:k===2?-t[ix]:-t[ix+1]);}return s;
}
function sig(A,den) {
 const Ad=adj(A),out=[];
 for(const p of generators){const t=conj(A,Ad,p);const a=pa.map((_,q)=>Math.abs(coeff(t,q))*(8192/den));a.sort((x,y)=>y-x);out.push(a.filter(Boolean).join(','));}
 return out.join(';');
}
function cliff(A,B,den) {
 const D=times(adj(B),A),Dd=adj(D);
 for(const p of generators){const t=conj(D,Dd,p);if(!pa.some((_,q)=>Math.abs(coeff(t,q))===8*den))return false;}
 return true;
}
const map=new Map();
M.forEach((m,j)=>{const s=sig(m,256);if(!map.has(s))map.set(s,[]);map.get(s).push(j);});
function search(U,d,name,max=4){
 if(!eq(times(adj(U),U),scale(eye,d)))throw Error('target norm');
 let best=9,hit=null,candidates=0,filtered=0;
 for(let i=0;i<M.length;i++){
 const A=times(adj(M[i]),U);
 const jj=map.get(sig(A,256*d))||[];
 for(const j of jj){const k=labels[i].length+labels[j].length;if(k>max)continue;candidates++;if(k>=best)continue;filtered++;if(cliff(A,M[j],65536*d)){best=k;hit=[labels[i],labels[j]];}}
 }
 return {name,best,hit,triples:hit?.map(z=>z.map(i=>reps[i])),candidates,filtered};
}
function build(word) {
 let U=eye.slice(),d=1;
 for(const [g,c,t] of word){if(g==='Z'){for(let j=112;j<128;j++)U[j]*=-1;}
 else if(g==='Sctrl'){for(let j=96;j<128;j+=2){const r=U[j];U[j]=-U[j+1];U[j+1]=r;}}
 else {let old=U;U=old.map((_,i)=>{const r=i>>4,j=i&15;
 if(g==='CX')return old[16*(r^(((r>>c)&1)<<t))+j];
 const m=1<<c;return old[16*(r&~m)+j]+((r&m)?-1:1)*old[16*(r|m)+j];});if(g==='H')d*=2;}}
 return [U,d];}
const word=[["Z"],["H",1],["CX",0,1],["Z"],["H",2],["CX",1,2],["Z"],["CX",2,1],["H",1],["CX",0,2],["H",0],["Z"],["H",2],["CX",0,1],["Z"],["CX",2,0],["CX",0,1],["CX",1,2]];
// Same target as D8Block.benchmark in FKLW/ToffoliBenchmark.lean.
// The five Hadamards contribute sqrt(32), so the raw real matrix is
// twice the integral numerator used there. Check every imaginary entry too.
const numerator = [
  [2, 1, 0,-1, 0, 1, 0,-1],
  [2,-1, 0, 1, 0,-1, 0, 1],
  [0,-1, 0,-1, 0,-1,-2,-1],
  [0,-1, 0,-1, 0,-1, 2,-1],
  [0, 1, 0, 1, 2,-1, 0,-1],
  [0,-1, 2, 1, 0, 1, 0,-1],
  [0,-1, 0,-1, 2, 1, 0, 1],
  [0, 1, 2,-1, 0,-1, 0, 1]
];
const [raw, denominator] = build(word);
assert.equal(word.filter(([gate]) => gate === 'Z').length, 5);
assert.equal(denominator, 32);
assert.deepEqual([...raw], numerator.flat().flatMap(x => [2*x, 0]));
const data={length:M.length,signatures:map.size,results:[]};
for(const [name,w] of [['target',word],['identity',[]],['CCZ',[['Z']]],['two',[['Z'],['H',0],['H',1],['Z']]],['CS',[['Sctrl']]]])data.results.push(search(...build(w),name));
assert.equal(data.length, 18361);
assert.equal(data.signatures, 393);
assert.deepEqual(data.results.map(r => r.best), [9, 0, 1, 2, 3]);
assert.equal(data.results[0].hit, null);
assert.equal(data.results[0].filtered, 6280);
return data;
})());
