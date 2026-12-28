# finite form: four modes (s w, t k); general kernels K,N as symbols at the four points
import sympy as sp, itertools
w,k,b=sp.symbols('omega k beta')
S=[1,-1]
K={(s,t):sp.Symbol(f'K{"+" if s>0 else "-"}{"+" if t>0 else "-"}') for s in S for t in S}
Np,Nm=sp.symbols('Np Nm')  # N(w,k)=N(-w,-k)=Np ; N(w,-k)=N(-w,k)=Nm
N={(1,1):Np,(-1,-1):Np,(1,-1):Nm,(-1,1):Nm}
A={p:sp.Symbol('A%d%d'%p) for p in K}; R={p:sp.Symbol('R%d%d'%p) for p in K}
def act(A,R): return sum(A[-s,-t]*K[s,t]*R[s,t]+sp.I*A[-s,-t]*N[s,t]*A[s,t] for s,t in K)
for pt in (0,1):
    f=(lambda s,t:(-s,-t)) if pt else (lambda s,t:(-s,t))
    RR={(s,t):R[f(s,t)] for s,t in K}
    AA={(s,t):A[f(s,t)]-b*s*w*R[f(s,t)] for s,t in K}
    d=sp.Poly(sp.expand(act(AA,RR)-act(A,R)),*A.values(),*R.values())
    print('PT' if pt else 'T'); [print('   ',m,'|',sp.factor(c)) for m,c in zip([sp.prod(v**e for v,e in zip(d.gens,mm)) for mm in d.monoms()],d.coeffs())]
