// Run: node papers/D8/toffoli_minor_replay.mjs
// Fixed three-qubit exact Clifford+CCZ model, without ancillas.
// X^a Z^b Pauli order uses index 8a+b; 0 is the least significant qubit.
// Normalization denominators are powers of two, exact in binary arithmetic
// for these small integers. BigInt Bareiss computes the minor determinant.
// Z in the word denotes CCZ. See issue #349.

function pt(ops){
let U=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),h=0;
for(const [g,c,t] of ops) {
 const old=U;
 if(g==="Z") U=old.map((r,i)=>r.map(x=>i===7?-x:x));
 else if(g==="CX") U=old.map((r,i)=>old[i^(((i>>c)&1)<<t)]);
 else {h++;U=old.map((r,i)=>old[i&~(1<<c)].map((x,j)=>x+((i>>c&1)?-1:1)*old[i|1<<c][j]));}
}
const p=i=>((i^(i>>1)^(i>>2))&1);
return Array.from({length:64},(_,i)=>Array.from({length:64},(_,j)=>{const a=i>>3,b=i&7,c=j>>3,d=j&7;let s=0;for(let x=0;x<8;x++)for(let y=0;y<8;y++)s+=(p(b&x)^p(d&y)?-1:1)*U[x^a][y^c]*U[x][y];return s/(8*2**h);}));
}
function det(B){let pivot=1n,sgn=1n;for(let k=0;k<B.length-1;k++){let j=B.findIndex((r,i)=>i>=k&&r[k]);if(j<0)return 0n;if(j!==k){[B[k],B[j]]=[B[j],B[k]];sgn=-sgn;}const a=B[k][k];for(let i=k+1;i<B.length;i++)for(let l=k+1;l<B.length;l++)B[i][l]=(a*B[i][l]-B[i][k]*B[k][l])/pivot;pivot=a;}return sgn*B.at(-1).at(-1);}
function rank2(A){let i=0;for(let c=0;c<A[0].length;c++){let j=A.findIndex((r,k)=>k>=i&&r[c]);if(j<0)continue;[A[i],A[j]]=[A[j],A[i]];for(let k=i+1;k<A.length;k++)if(A[k][c])A[k]=A[k].map((v,j)=>v^A[i][j]);i++;}return i;}

const w = {"ops":[["Z"],["H",1],["CX",0,1],["Z"],["H",2],["CX",1,2],["Z"],["CX",2,1],["H",1],["CX",0,2],["H",0],["Z"],["H",2],["CX",0,1],["Z"],["CX",2,0],["CX",0,1],["CX",1,2]],"R":[1,2,8,9,10,11,32,36,3,4,13,16,17,18,19,24,25,33,34,37,38,39],"C":[2,8,4,11,6,9,16,18,10,12,22,24,48,25,15,20,50,17,32,19,36,26]};
const check=(b,m)=>{if(!b) throw new Error(m);};
const integral=(A,n)=>A.every(r=>r.every(x=>Number.isInteger(n*x)));
const M=pt(w.ops), G=pt([["Z"]]);
check(integral(G,2) && rank2(G.map(r=>r.map(x=>(2*x)&1)))===14,"CCZ cap");
check(integral(M,4) && !integral(M,2),"entry bound");
check(det(w.R.map(i=>w.C.map(j=>BigInt(4*M[i][j]))))===-16384n,"minor");
check(integral(pt([]),1),"zero gate control");
check(!integral(G,1),"one gate control");
check(!integral(pt([["Z"],["H",0],["H",1],["Z"]]),2),"two gate control");
// A 22-minor of 2G is divisible by 2^8 by reduction modulo two,
// hence G adds at most 14 to the minor denominator exponent by Cauchy-Binet.
// The target minor exponent is 44-14=30, so at least 3 CCZs are needed.
console.log("controls 0/1/2; target entrywise floor 2, minor floor 3, construction 5");
