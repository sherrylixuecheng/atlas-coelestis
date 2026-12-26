"""G02 检验脚本。精确算术部分用 sympy/Fraction；其余为浮点抽查，不能代替证明。
运行: OMP_NUM_THREADS=2 python -I G02_check.py"""
import numpy as np, sympy as sp, mpmath as mp, itertools
from fractions import Fraction as Fr
from scipy.linalg import expm, eigh
from scipy.optimize import minimize
rng=np.random.default_rng(1); R=sp.Rational; I=sp.I
def ok(n,c):
    assert bool(c),n; print("ok",n)

# DF-04
v=[(a,b,c) for a in(1,-1) for b in(1,-1) for c in(1,-1)]
ok("DF-04 real min -2/3", min(R(2,3)*(a*b+b*c+a*c) for a,b,c in v)==-R(2,3))
s3=sp.sqrt(3); ps=[s3/3,-s3/6+I/2,-s3/6-I/2]
ok("DF-04 complex -1", all(sp.simplify(abs(z)**2-R(1,3))==0 for z in ps) and sp.simplify(sum(ps))==0)

# DF-06
def vrep(H,rho):
    th=np.where(rho>0,np.sqrt(rho),1.0); return -(H@th)/th
for _ in range(100):
    n1,n2=rng.integers(1,4,2); n=n1+n2; H=np.zeros((n,n))
    for a,b in((0,n1),(n1,n)):
        A=-rng.random((b-a,b-a))*(rng.random((b-a,b-a))<.7); H[a:b,a:b]=A+A.T
    H+=np.diag(rng.normal(size=n)-np.diag(H)); rho=np.zeros(n); rho[:n1]=rng.random(n1)+.01; rho/=rho.sum()
    K=H+np.diag(vrep(H,rho)); assert np.linalg.eigvalsh(K)[0]>-1e-9 and np.abs(K@np.sqrt(rho)).max()<1e-9
print("ok DF-06 sufficiency")
J=sp.ones(3)-sp.eye(3); x=sp.Matrix([1,-1,0])
ok("DF-06 frustrated boundary density", J*x==-x and min(J.eigenvals())==-1 and J[0,2]!=0)

# DF-07  二电子单重态 rho=(6/pi)(1-r), r<=1
def u(q): return 4*q**3-3*q**4
m=2000; S=10**7; q=[]
for i in range(m+1):
    lo,hi=0,S
    while hi-lo>1:
        k=(lo+hi)//2
        if u(Fr(k,S))<=Fr(i,m): lo=k
        else: hi=k
    q.append(lo)          # u(q_i/S)<=i/m, 故 q_i/S 是下界
W=sum(Fr(S,q[i]+q[m-1-i]) for i in range(m))/m   # q(u)+q(1-u)>=q_i+q_{m-i-1}
r=sp.symbols('r',positive=True)
Jx=2*sp.integrate((4*r**2-3*r**3)**2,(r,0,1))+2; ok("DF-07 J=104/35",Jx==R(104,35))
mp.iv.dps=30; iv=mp.iv
D=4*iv.pi*(iv.mpf(6)/iv.pi)**(iv.mpf(4)/3)*iv.mpf(27)/455
low=(iv.mpf(104)/35-iv.mpf(W.numerator)/iv.mpf(W.denominator))/D
print("   W<=%.6f D=%s ratio>=%s"%(float(W),D,low.a)); ok("DF-07 ratio>1.1158556",low.a>mp.mpf('1.1158556')); ok("DF-07 ratio>1.209",low.a>mp.mpf('1.209'))
ok("DF-07 one-electron ball .967>.8856552", (iv.mpf(3)/5/(3/(4*iv.pi))**(iv.mpf(1)/3)).a>mp.mpf('0.8856552'))
d=sp.symbols('d',positive=True); z=sp.symbols('z')
ok("DF-07 lens volume", sp.expand(2*sp.integrate(sp.pi*(r**2-z**2),(z,d/2,r))-sp.pi/12*(4*r+d)*(2*r-d)**2)==0)
ok("DF-07 HL constant",abs((3/(4*np.pi))*(4*np.pi/3)**(4/3)*54*4*2**(1/3)-216*(8*np.pi/3)**(1/3))<1e-9); print("   C=",216*(8*np.pi/3)**(1/3))

# DF-08
for _ in range(300):
    T=np.sort(rng.random(6)); w=rng.random(6)*3; T[1]=T[0] if rng.random()<.3 else T[1]
    w0=min(w[T==T[0]]); c=lambda l:min(T+l*w)-T[0]-l*w0
    g=1+3*rng.random(); lam=1/g; k=np.lexsort((w,T+lam*w))[0]; Ec=c(1); Eg=g*g*c(lam); Tc=g*g*(T[k]-T[0])
    assert Eg-g*Ec>=(g-1)/g*Tc-1e-9 and (Ec>-1e-12 or Eg>g*Ec+1e-13) and Ec<=1e-12
print("ok DF-08 strictness")
c=lambda l,n=10**6: min(1/k-l for k in (n,))
ok("DF-08 noncompact example",abs(c(1e-3)/1e-3+1)<1e-2)

# DF-12  N=2,M=4
def ann(M):
    ops=[]
    for i in range(M):
        A=np.eye(1)
        for j in range(M): A=np.kron(A,np.diag([1,-1]) if j<i else (np.array([[0,1],[0,0]]) if j==i else np.eye(2)))
        ops.append(A)
    return ops
a4=ann(4); vac=np.zeros(16); vac[0]=1; p12=a4[0].T@a4[1].T@vac; p34=a4[2].T@a4[3].T@vac
rdm=lambda p:np.array([[p@a4[i].T@a4[j]@p for j in range(4)] for i in range(4)])
A,B=(p12+p34)/2**.5,(p12-p34)/2**.5
ok("DF-12 equal 1-RDM", np.allclose(rdm(A),np.eye(4)/2) and np.allclose(rdm(B),np.eye(4)/2) and abs(A@B)<1e-12)
nn=[x.T@x for x in a4]; Wm=-(nn[0]@nn[1]+nn[2]@nn[3]); two=[k for k in range(16) if abs(sum(np.diag(x)[k] for x in nn)-2)<1e-9]
e=np.linalg.eigvalsh(Wm[np.ix_(two,two)]); ok("DF-12 twofold ground level",np.allclose(e[:3],[-1,-1,0]))

# DF-14
M=3; an=ann(M); num=[x.T@x for x in an]; X=rng.normal(size=(8,8))+1j*rng.normal(size=(8,8)); H=(X+X.conj().T)/2; beta=1.3
def gd(v):
    G=expm(-beta*(H+sum(a*b for a,b in zip(v,num)))); return np.array([np.trace(G@n).real for n in num])/np.trace(G).real,np.log(np.trace(G).real)
rho=np.array([.2,.55,.9]); f=lambda v:(gd(v)[1]/beta+v@rho, rho-gd(v)[0])
sols=[minimize(f,rng.normal(size=3)*4,jac=True,method='BFGS',options=dict(gtol=1e-10)).x for _ in range(3)]
ok("DF-14 existence+uniqueness",np.allclose(gd(sols[0])[0],rho,atol=1e-6) and np.allclose(sols[0],sols[1],atol=1e-4) and np.allclose(sols[0],sols[2],atol=1e-4))

# DF-15
t=sp.symbols('t',real=True); c5,s5=sp.cos(5*t),sp.sin(5*t)
for sg in(1,-1):
    Hm=sp.Matrix([[3*sg,4],[4,-3*sg]]); p=sp.Matrix([c5-I*sg*R(3,5)*s5,-I*R(4,5)*s5]); assert sp.simplify(I*p.diff(t)-Hm*p)==sp.zeros(2,1)
print("ok DF-15 two-site pair")
T4=np.zeros((4,4)); 
for i in range(4): T4[i,(i+1)%4]=T4[(i+1)%4,i]=-1
vf=lambda t:np.array([np.sin(3*t),1.,.3*t,-2.]); p0=np.array([.6,.5j,-.4,-.2j+.0]); p0=p0/np.linalg.norm(p0); P=[p0.copy(),p0.copy()]
for k in range(800):
    tm=(k+.5)*2e-3
    P=[expm(-2e-3j*(T4+s*np.diag(vf(tm))))@q for s,q in zip((1,-1),P)]
ok("DF-15 bipartite 4-ring",np.allclose(abs(P[0])**2,abs(P[1])**2,atol=1e-10) and np.abs(abs(P[0])**2-abs(p0)**2).max()>.01)

# DF-18  二维非可分密度
n=401; g=np.linspace(-6,6,n); h=g[1]-g[0]; XX,YY=np.meshgrid(g,g,indexing='ij'); N=3
rh=np.exp(-(XX-YY**2/2)**2-YY**2)+.5*np.exp(-(XX+2)**2-2*(YY-1)**2); rh*=N/(rh.sum()*h*h)
sig=rh.sum(1)*h/N; F=np.concatenate([[0],np.cumsum((sig[1:]+sig[:-1])/2*h)]); ks=np.array([-1,0,1])
ph=[np.sqrt(rh/N)*np.exp(2j*np.pi*k*F)[:,None] for k in ks]
O=np.array([[np.sum(a.conj()*b)*h*h for b in ph] for a in ph]); ok("DF-18 orthonormal",np.allclose(O,np.eye(3),atol=1e-3))
kin=lambda f:sum(np.sum(abs(q)**2) for q in np.gradient(f,h))*h*h
Tt=sum(map(kin,ph)); Tw=kin(np.sqrt(rh)); ok("DF-18 kinetic bound",Tw<=Tt<=(1+np.pi**2*(N*N-1)/3)*Tw); print("   T/Tw=%.3f bound=%.3f"%(Tt/Tw,1+np.pi**2*8/3))

# DF-25
for b in [Fr(-1,10),Fr(0),Fr(1,100),Fr(1),Fr(149,100),Fr(3,2),Fr(8,5)]:
    assert all((mm+b)**2>(b-1)**2 for mm in range(-60,60) if mm not in(0,-1))==(0<b<Fr(3,2))
print("ok DF-25 sharp window")

# DF-36  (指标约定与 hfEnergy/mullerEnergy 相同; h=0)
def en(V,g,s): return .5*(np.einsum('ijkl,ik,jl',V,g,g)-np.einsum('ijkl,il,jk',V,s,s)).real
o=np.ones((1,1,1,1)); ok("DF-36 one mode",abs(en(o,np.array([[.25]]),np.array([[.5]]))+3/32)<1e-15 and en(o,np.array([[.25]]),np.array([[.25]]))==0)

# RQ-03
mp.mp.dps=40
for k in range(1,5):
    for n_ in range(k,7):
        for xf in('0.5','0.1','0.001'):
            x=mp.mpf(xf)*k*k; de=k-mp.sqrt(k*k-x); E=1/mp.sqrt(1+x/(n_-de)**2)
            assert abs(E-1+x/(2*n_**2)+x**2/(2*mp.mpf(n_)**4)*(mp.mpf(n_)/k-mp.mpf(3)/4))<=25*x**3/(mp.mpf(k*n_)**3)
print("ok RQ-03 expansion")
za,k,G,mm,cc,hb=sp.symbols('za k G m c hbar',positive=True); la=mm*cc*za/(hb*k); E=mm*cc**2*G/k; tt=-(k-G)/za
e1=hb*cc*((G-1)/r-la+(1-k)/r)-(E+mm*cc**2+za*hb*cc/r)*tt; e2=hb*cc*tt*((G-1)/r-la+(1+k)/r)+(E-mm*cc**2+za*hb*cc/r)
ok("RQ-03 circular states",all(sp.simplify(sp.together(e).subs(za,sp.sqrt(k**2-G**2)))==0 for e in(e1,e2)))

# IM-03
x=sp.symbols('s'); ok("IM-03 identity",sp.expand(8*(x-1-(x**2-1)/2+(x**2-1)**2/8)-(x-1)**3*(x+3))==0)
def Tm(P,al=1.):
    n=len(P); T=np.zeros((3*n,3*n))
    for a in range(n):
        for b in range(n):
            if a!=b: q=P[a]-P[b]; R0=np.linalg.norm(q); q=q/R0; T[3*a:3*a+3,3*b:3*b+3]=al/R0**3*(np.eye(3)-3*np.outer(q,q))
    return T
for _ in range(30):
    P=rng.normal(size=(4,3))*3
    T=Tm(P); ev=np.linalg.eigvalsh(T)
    if ev[0]<-1: continue
    E=.5*np.sum(np.sqrt(1+ev)-1); pair=-.75*sum(np.linalg.norm(P[a]-P[b])**-6 for a in range(4) for b in range(a)); assert abs(E-pair)<=3/16*np.sum(abs(ev)**3)+1e-12
P=np.array([[0,0,0],[1,0,0],[.3,1.1,0]]); T=Tm(P); 
r12,r23,r31=[np.linalg.norm(q) for q in(P[1]-P[0],P[2]-P[1],P[0]-P[2])]; co=lambda a,b,c:(a*a+b*b-c*c)/(2*a*b)
atm=9/16*(1+3*co(r12,r31,r23)*co(r12,r23,r31)*co(r23,r31,r12))/(r12*r23*r31)**3
ok("IM-03 C9=9/16 from tr T^3/32",abs(np.trace(T@T@T)/32-atm)<1e-12)
ok("IM-03 k=1/2 nonadditive",sp.N(sp.sqrt(2)-sp.sqrt(R(1,2))-3*sp.sqrt(R(3,2))+3)>.03)

# QD-08
A,B=[rng.normal(size=(3,3)) for _ in range(2)]
def S2(t): return expm(t/2*A)@expm(t*B)@expm(t/2*A)
def lift(S,m_): 
    p=1/(4-4**(1/m_)); return lambda t:S(p*t)@S(p*t)@S((1-4*p)*t)@S(p*t)@S(p*t)
S4=lift(S2,3)
er=lambda S,t:np.linalg.norm(S(t)-expm(t*(A+B))); print("   local orders",np.log2(er(S2,.1)/er(S2,.05)),np.log2(er(S4,.1)/er(S4,.05)))
ok("QD-08 orders",abs(np.log2(er(S2,.1)/er(S2,.05))-3)<.3 and abs(np.log2(er(S4,.1)/er(S4,.05))-5)<.4)

# QD-12
def red(A,K,rh): return K*rh*A-A*K*rh+A*rh*K.H-rh*K.H*A
A=sp.Matrix([[0,1],[1,0]]); K=sp.Matrix([[0,R(1,2)],[1,0]])
def rate(A,K,p,f): return sp.simplify((f.H*red(A,K,p*p.H)*f)[0])
p=sp.Matrix([sp.sqrt(R(3,7)),sp.sqrt(R(4,7))]); f=sp.Matrix([-p[1],p[0]])
ok("QD-12 catalogue -2/49",rate(A,K,p,f)==-R(2,49)); im=sp.symbols('y1 y2',real=True); ok("QD-12 imaginary parts drop",rate(A,sp.Matrix([[0,R(1,2)+I*im[1]],[1+I*im[0],0]]),p,f)==-R(2,49))
sm=sp.Matrix([[0,0],[1,0]]); Lb=lambda L,g,rh:g*(2*L*rh*L.H-L.H*L*rh-rh*L.H*L)
ok("QD-12 secular +34/49",sp.simplify((f.H*(Lb(sm,1,p*p.H)+Lb(sm.T,R(1,2),p*p.H))*f)[0])==R(34,49))
p=sp.Matrix([R(3,5),R(4,5)]); f=sp.Matrix([-R(4,5),R(3,5)]); ok("QD-12 rational -14/625",rate(A,K,p,f)==-R(14,625)); print("   L(rho)=",red(A,K,p*p.T))
for _ in range(50):
    x_,y_=rng.normal(size=2)+1j*rng.normal(size=2); x_,y_=abs(x_.real)+1j*x_.imag,abs(y_.real)+1j*y_.imag
    Q=np.array([[x_.real,-(x_.conjugate()+y_)/2],[-(x_+y_.conjugate())/2,y_.real]]); assert abs(np.linalg.det(Q).real+abs(x_-y_)**2/4)<1e-12
print("ok QD-12 determinant")

# QD-25
sy=sp.Matrix([[0,-I],[I,0]]); sx=sp.Matrix([[0,1],[1,0]]); w=sp.Matrix([1,I]); E2=sp.eye(2)
ok("QD-25 witness",(w.H*sy*w)[0]==2 and (w.H*sy.T*w)[0]==-2 and (w.H*w)[0]==2)
D=E2+sy; ok("QD-25 B not symmetric",sp.expand((D*D*D*D).trace())==16 and sp.expand((D.T*D*D.T*D).trace())==0)
D=sp.diag(1,0); B=sx+D; ok("QD-25 DH!=HD",sp.expand((D*B*D*(sy*B-B*sy)).trace())==-2*I)
X=rng.normal(size=(4,4)); H=X+0.; D=X@X+2*X; B=rng.normal(size=(4,4)); Y=B
for k in range(6):
    if k%2: assert abs(np.trace(D@B@D@Y))<1e-8*np.abs(D).max()**2*np.abs(Y).max()
    Y=H@Y-Y@H
print("ok QD-25 odd moments, arbitrary B"); print("ALL OK")
