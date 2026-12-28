import numpy as np, sympy as sp
from src.core import transonic_background as tb
from src.core.constants import HBAR,K_B
fs={'Rb':[n for n in dir(tb) if 'teinhauer' in n],'K':[n for n in dir(tb) if 'eidelberg' in n],'Na':[n for n in dir(tb) if 'rento' in n]}
print(fs)
y=sp.symbols('y')
for k,(f,*_) in fs.items():
    p=getattr(tb,f)(); bg=tb.solve_transonic_background(p)
    Mu=p.velocity_upstream/p.sound_speed_upstream; c0=p.sound_speed_upstream; L=30*p.healing_length
    s=sp.symbols('s') # s=x/L
    V=Mu+(1/Mu-Mu)*sp.Rational(1,2)*(1+sp.tanh(s)); C=sp.sqrt(Mu/V); M=V/C
    s0=float(sp.nsolve(M-1,s,0)); 
    # coordinate X'=-int dx/c ; d/dX' = -c d/dx = -(c0 C/L) d/ds ; w=1-M ; in units kappa: y=kappa X'
    d=lambda g:-C*sp.diff(g,s)
    w1=d(1-M); w2=d(w1); w3=d(w2)
    a,b,c=[float(g.subs(s,s0)) for g in (w1,w2,w3)]
    kap=a*c0/L; W2=b/a**2; W3=c/a**3
    # normalised: w = y + W2 y^2/2 + W3 y^3/6 with y=kappa X': w'=a,(d2)/a^2,(d3)/a^3 
    C0=1/12-W2/3-W2**2/2+W3/3
    TH=HBAR*kap/(2*np.pi*K_B)*1e9
    print(k,'Mu %.3f kappa %.3f vs %.3f w2 %.3f w3 %.3f C0 %.3f TH %.4f nK zero at T/TH %.3f = %.4f nK; asymptotic w %.3f %.3f'%(Mu,kap,bg.surface_gravity,W2,W3,C0,TH,np.sqrt(-6*C0) if C0<0 else 0,np.sqrt(-6*C0)*TH if C0<0 else 0,1-Mu,1-(1/Mu)/np.sqrt(Mu*Mu)))
    for T in (0.1,1,10,100): print('   T_env',T,'nK: (T/TH)^2/6 = %.3g'%((T/TH)**2/6))
