# dynamical KMS (classical limit): psi_r(t)->psi_r(-t), psi_a(t)->psi_a(-t)+ i b (d_t psi_r)(-t)
import sympy as sp
from sympy.calculus.euler import euler_equations
t,x,b=sp.symbols('t x beta',real=True)
r=sp.Function('r')(t,x); a=sp.Function('a')(t,x)
R=sp.symbols('r1:7'); I=sp.symbols('i1:4')
def L(r,a,s=1): # s=-1: every d_t flips after relabelling t->-t
    dt=lambda f,n=1: s**n*sp.diff(f,t,n)
    dx=lambda f,n=1: sp.diff(f,x,n)
    return (R[0]*a*dt(r,2)+R[1]*a*dx(r,2)+R[2]*a*dt(dx(r))+R[3]*a*dt(r)+R[4]*a*dx(r)+R[5]*a*r
            + sp.I*(I[0]*a**2+I[1]*dt(a)**2+I[2]*dx(a)**2))
# after relabelling, psi_a -> a + i b d_t r with the derivative taken at the reflected time
for sg in (1,-1):
    d=sp.expand(L(r,a+sg*sp.I*b*sp.diff(r,t),-1)-L(r,a))
    eqs=[e.lhs for e in euler_equations(d,[r,a],[t,x])]
    cs=set()
    for e in eqs:
        e=sp.expand(e.doit()); 
        ders=sorted(e.atoms(sp.Derivative)|{r,a},key=lambda z:-sp.count_ops(z)-10*(z.derivative_count if z.is_Derivative else 0))
        dm={q:sp.Dummy() for q in ders}
        e=e.subs(dm)
        p=sp.Poly(e,*dm.values()); cs|={sp.factor(c) for c in p.coeffs()}
    print(sg,cs, sp.solve(list(cs),list(R)+list(I),dict=True))
# dispersion with real gamma1,gamma2 on top of the ideal quadratic form a*(-dtt+c^2 dxx) r
w,k,c,g1,g2=sp.symbols('omega k c gamma1 gamma2')
print(sp.solve((w**2-c**2*k**2) - g1*(w**2-c**2*k**2)-g2*w**2,w))
