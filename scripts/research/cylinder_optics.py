"""Independent symbolic metric, geodesic, optical and timelike junction checks for #258.
Coordinates: (t,r,phi,z). Unit normal points to increasing proper radius r.
Ricci convention R_{mn}=d_a G^a_mn-d_n G^a_ma+G^a_ab G^b_mn-G^a_nb G^b_ma.
Einstein sign G=+8πG T. Units c=1.
"""
import sympy as s
r = s.symbols('r',real=True)
E, G = s.symbols('E G',positive=True)
N,D,L = [s.Function(n,positive=True)(r) for n in ('N','D','ell')]
B=s.Function('beta')(r)
norm=lambda x: s.factor(s.cancel(x))
def zero(label, xs):
    xs=list(xs) if isinstance(xs,(list,tuple, s.MatrixBase)) else [xs]
    res=[norm(x) for x in xs]
    if any(x!=0 for x in res): raise ValueError((label,res))
    print('PASS',label)
g=s.Matrix([[-N**2+B**2*L**2,0,B*L**2,0],[0,1,0,0],[B*L**2,0,L**2,0],[0,0,0,D**2]])
gi=g.inv().applyfunc(norm)
idx=range(4); tang=(0,2,3)
dr=lambda f,i: s.diff(f,r) if i==1 else 0
Gam=[[[norm(sum(gi[a,i]*(dr(g[i,c],b)+dr(g[i,b],c)-dr(g[b,c],i)) for i in idx)/2) for c in idx] for b in idx] for a in idx]
k=s.Matrix([E/N**2,E/N,-B*E/N**2,0])
kl=g*k; zero("k_flat=-E dt+(E/N)dr",kl-s.Matrix([-E,E/N,0,0])); zero("outgoing k null",(k.T*g*k)[0])
zero("affine geodesic incl. t,r,phi,z",[k[1]*s.diff(k[a],r)+sum(Gam[a][b][c]*k[b]*k[c] for b in idx for c in idx) for a in idx])
zero("exact null one-form (twist-free)",[dr(kl[b],a)-dr(kl[a],b) for a in idx for b in idx])
Ric=s.Matrix(4,4,lambda m,n:norm(sum(dr(Gam[a][m][n],a)-dr(Gam[a][m][a],n)+sum(Gam[a][a][b]*Gam[b][m][n]-Gam[a][n][b]*Gam[b][m][a] for b in idx) for a in idx)))
Rkk=norm((k.T*Ric*k)[0]); q=E/N
u=D.diff(r)/D; v=L.diff(r)/L; aa=N.diff(r)/N
zero("Ric_kk from full Christoffel contraction, shift arbitrary",Rkk-q**2*(aa*(u+v)-D.diff(r,2)/D-L.diff(r,2)/L))
# Optical tensor from screen unit directions, independent of shift derivative.
scr=(s.Matrix([0,0,1/L,0]),s.Matrix([0,0,0,1/D]))
nablak=s.Matrix(4,4,lambda i,j:dr(kl[j],i)-sum(Gam[a][i][j]*kl[a] for a in idx))
Opt=s.Matrix(2,2,lambda i,j:norm((scr[i].T*nablak*scr[j])[0])); zero("screen deformation tensor diag(q ell'/ell,q D'/D)",Opt-s.diag(q*v,q*u))
theta=Opt.trace(); zero("trace equals dlog(area)/dlambda",theta-q*s.diff(D*L,r)/(D*L))
Shear=Opt-s.eye(2)*theta/2; sigmasq=norm((Shear.T*Shear).trace())
zero("shear-square has coefficient 1/2",sigmasq-q**2*(u-v)**2/2)
zero("smooth null Raychaudhuri equality",q*s.diff(theta,r)+theta**2/2+sigmasq+Rkk)
# Israel check independently on generic timelike adapted block, fixed induced metric, arbitrary first jets.
h=g.extract(tang,tang); hInv=h.inv(); normal_k=s.Matrix([1/N,-B/N,0])
Na,Da,La,Ba=s.symbols('deltaN deltaD deltaL deltaBeta',real=True)
deltas={N.diff(r):Na,D.diff(r):Da,L.diff(r):La,B.diff(r):Ba}
Kjump=h.diff(r).subs(deltas)/2
Str=-(Kjump-h*(hInv*Kjump).trace())/(8*s.pi*G)
sigma=norm((normal_k.T*Str*normal_k)[0]); zero("Israel sigma=-[dlog area/dr]/8piG",8*s.pi*G*sigma+Da/D+La/L)
zero("theta jump=-8piG q sigma",q*(Da/D+La/L)+8*s.pi*G*q*sigma)
# δ(r-r0) weighting for transverse null ray: projected k=q*u; integrate with dλ=dr/q
zero("distributional crossing normalization",8*s.pi*G*(q**2*sigma)/q+q*(Da/D+La/L))
print('PASS all exact symbolic identities; generic positive lapse/scales, away from axis/shell at smooth checks')

