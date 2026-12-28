# Which quadratic Schwinger-Keldysh actions are invariant (up to total derivatives) under the classical dynamical KMS map
#   T :  r(t,x)->r(-t,x),  a(t,x)->a(-t,x)+ i b (d_t r)(-t,x)        PT: the same with x->-x
# Brute force in position space: vary the difference and collect coefficients.
import sympy as sp, itertools
from sympy.calculus.euler import euler_equations
t,x=sp.symbols('t x',real=True); b=sp.symbols('beta',positive=True)
r=sp.Function('r')(t,x); a=sp.Function('a')(t,x)
D=lambda f,m,n: sp.diff(f,*([t]*m+[x]*n)) if m+n else f
def run(Lmax,Nmax,pt,base=()):
    c={(m,n):sp.Symbol(f'c{m}{n}',real=True) for m in range(Lmax+1) for n in range(Lmax+1-m)}
    al=[(m,n) for m in range(Nmax+1) for n in range(Nmax+1-m)]
    nn={p:sp.Symbol('n%d%d_%d%d'%(p[0]+p[1]),real=True) for p in itertools.combinations_with_replacement(al,2) if sum(p[0])==sum(p[1])}
    sx=-1 if pt else 1
    def L(R,A,s,u): 
        d=lambda f,m,n:(s**m)*(u**n)*D(f,m,n)
        return sum(q*A*d(R,*mn) for mn,q in c.items())+sp.I*sum(q*d(A,*p[0])*d(A,*p[1]) for p,q in nn.items())
    d=sp.expand(L(r,a+sp.I*b*D(r,1,0),-1,sx)-L(r,a,1,1))
    cs=set()
    for e in euler_equations(d,[r,a],[t,x]):
        e=sp.expand(e.lhs.doit()); at=e.atoms(sp.Derivative)|({r,a}&e.atoms(sp.Function))
        dm={q:sp.Dummy() for q in at}; e=e.xreplace(dm)
        cs|=set(sp.Poly(e,*dm.values()).coeffs()) if e!=0 else set()
    un=list(c.values())+list(nn.values())
    s=sp.solve(list(cs),un,dict=True)[0]
    print('PT' if pt else 'T ',{k:v for k,v in s.items()},'| free:',[u for u in un if u not in s])
run(3,1,False); run(3,1,True)
w,k,cs,g1,g2,e=sp.symbols('omega k c g1 g2 epsilon',positive=True)
om=cs*k+e*sp.Symbol('d')
eq=sp.series((om**2-cs**2*k**2)+2*sp.I*om*e*(g1*k**2+g2*om**2/cs**2),e,0,2).removeO().coeff(e,1)
print('omega = ck +',sp.factor(sp.solve(eq,sp.Symbol('d'))[0]))
