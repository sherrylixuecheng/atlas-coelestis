#!/usr/bin/env python
"""G06 数值/符号核对。断言失败即报错。数值部分只是核对，不能代替 G06.md 中的证明。
运行: OMP_NUM_THREADS=2 python -I G06_check.py"""
from fractions import Fraction as Fr
import math, itertools, random
import numpy as np, sympy as sp, mpmath as mp
from scipy.integrate import solve_ivp, quad
from scipy.special import ellipk
from scipy.optimize import brentq
random.seed(1); np.random.seed(1); mp.mp.dps = 30
def ok(name): print("ok ", name)
def near(a, b, tol=1e-9): assert abs(a-b) <= tol*(1+abs(b)), (a, b)

# ---------------- NR-04
aV,aS,aC,aA,aP,mn_mH = 15.8,18.3,0.714,23.2,12.0,0.782
def pair(Z,N): return -1 if Z%2==0 and N%2==0 else (1 if Z%2 and N%2 else 0)
def M(Z,A,aP=aP):
    return -mn_mH*Z+aC*Z*Z*A**(-1/3)+aA*(A-2*Z)**2/A+pair(Z,A-Z)*aP/math.sqrt(A)
cnt = {}
for p in (0.0, 12.0, 60.0, 200.0):
    for A in range(3, 260):
        q = 4*aA/A+aC*A**(-1/3); Zs = (4*aA+mn_mH)/(2*q); d = p/math.sqrt(A)
        st = []
        for Z in range(1, A):
            stable = M(Z,A,p) <= M(Z+1,A,p) and M(Z,A,p) <= M(Z-1,A,p)
            b = 0.5 - pair(Z,A-Z)*d/q
            assert stable == (abs(Z-Zs) <= b), (A, Z, p)
            if stable: st.append(Z)
        if A % 2 and 1 < Zs < A-1.5: assert len(st) == 1
        if d > q/2: assert not any(Z%2 and (A-Z)%2 for Z in st)
A = 101
B = np.array([[A, A**(2/3), 1.0] for _ in range(5)]); assert np.linalg.matrix_rank(B[:, :2]) == 1
ok("NR-04 beta 稳定窗口与逐核枚举一致；单一同量异位链上 aV/aS 列成比例")

# ---------------- EG-05
t,k,L,D0 = sp.symbols('t k L D0', positive=True)
D = (D0+k*L*t)*sp.exp(-k*t); tc = 1/k-D0/(k*L)
assert sp.simplify(sp.diff(D,t)-(k*L*sp.exp(-k*t)-k*D)) == 0
assert sp.simplify(sp.diff(D,t)-k**2*L*sp.exp(-k*t)*(tc-t)) == 0
assert sp.simplify(D.subs(t,tc)-L*sp.exp(-k*tc)) == 0
Dv = 1-sp.exp(-t)*(sp.sin(t)+sp.cos(t))/4; rv = sp.exp(-t)*(1-sp.sin(t)/2)/Dv
assert sp.simplify(sp.diff(Dv,t)-(sp.exp(-t)-rv*Dv)) == 0
assert sp.simplify(sp.diff(Dv,t)-sp.exp(-t)*sp.sin(t)/2) == 0
f = sp.lambdify(t, rv); assert all(f(x) > 0 for x in np.linspace(0, 40, 4001))
assert Dv.subs(t,0) == sp.Rational(3,4)
ok("EG-05 等速率峰值、变速率多峰反例的恒等式")

# ---------------- EG-08
def Ain(a): return mp.quad(lambda u: (1-mp.e**(-u))/u, [0, min(a,1), a]) if a > 1 else mp.quad(lambda u:(1-mp.e**(-u))/u,[0,a])
for a in (mp.mpf('0.01'), mp.mpf('0.3'), mp.mpf(1), mp.mpf(3), mp.mpf(9)):
    gap = mp.log(2)-(Ain(2*a)-Ain(a))
    assert 0 < gap <= mp.e**(-a)*mp.log(2)
    near(gap, mp.e1(a)-mp.e1(2*a), 1e-15)
    assert Ain(a) <= a
ok("EG-08 每次加倍增量严格小于饱和值，缺额 <= e^{-a} ln2")

# ---------------- CE-03
for _ in range(50):
    lam,E = random.uniform(.3,3), random.uniform(.2,1); m=1.3; Lq=1.0; V=lam*Lq/m; N=7
    x=[random.random()]; y=[None, random.random()+1]
    for j in range(N):           # 由 (x_j,y_{j+1}) 求 (x_{j+1},y_{j+2})
        # L(x'-x)=V(y'-y), y'-y=E(y'-m x')
        A_=np.array([[Lq,-V],[E*m,1-E]]); b_=np.array([Lq*x[-1]-V*y[-1], y[-1]])
        xn,yn=np.linalg.solve(A_,b_); x.append(xn); y.append(yn)
    near(y[1]-m*x[0], (1+E*(lam-1))**N*(y[N+1]-m*x[N]), 1e-7)
g=lambda a,x:a*x/(1+(a-1)*x); ginv=lambda a,y:y/(a-(a-1)*y)
for _ in range(200):
    al=random.uniform(1.2,5); xF=random.uniform(.1,.6); xD=random.uniform(xF+.1,.99)
    Rm=(xD-g(al,xF))/(g(al,xF)-xF)
    near(Rm,(xD/xF-al*(1-xD)/(1-xF))/(al-1),1e-9)
    if Rm<=0.01: continue
    for fac,want in ((1.05,True),(0.95,False)):
        xx=xD; hit=False
        for n in range(3000):
            xx=ginv(al,(fac*Rm*xx+xD)/(fac*Rm+1))
            if xx<xF: hit=True;break
        assert hit==want
for N in (1,3,8): near((1.000001**(N+1)-1.000001)/(1.000001**(N+1)-1), N/(N+1), 1e-5)
ok("CE-03 Murphree 几何律；最小回流比判据")

# ---------------- CE-04
def lm(x,y): return x if x==y else (x-y)/(math.log(x)-math.log(y))
for p,qq in ((.7,.4),(.7,-.4),(.5,-.5),(.3,-.9)):
    U=lambda a:1+.8*math.sin(3*a)
    s=solve_ivp(lambda a,z:[-p*U(a)*(z[0]-z[1]),qq*U(a)*(z[0]-z[1]),U(a)*(z[0]-z[1]),U(a)],(0,2),[90,20,0,0],rtol=1e-11,atol=1e-11)
    Th,Tc,Q,W=s.y[:,-1]; near(Q,W*(70. if p+qq==0 else lm(70,Th-Tc)),1e-7)
near(1.5-1/math.log(2), 0.0573049591, 1e-8)
assert abs(1.5-lm(2,1))>.05
ok("CE-04 变 U 的 LMTD 精确；变热容反例 3/2 vs 1/ln2")

# ---------------- CE-10
def gz(qv,r,n=80):
    # (r R')' + q r(1-r^2) R = 0, R=sum a_j s^j, s=r^2: 4 j^2 a_j = q(a_{j-2}-a_{j-1})
    a=[mp.mpf(1), -mp.mpf(qv)/4]
    for j in range(2,n): a.append(mp.mpf(qv)*(a[j-2]-a[j-1])/(4*j*j))
    s=mp.mpf(r)**2; return mp.fsum(c*s**i for i,c in enumerate(a))
q1=mp.findroot(lambda z:gz(z,1), 7.3); near(mp.sqrt(q1), mp.mpf('2.7043644199'), 1e-8)
assert abs(gz(q1,1))<1e-20
ok("CE-10 首模在壁面为零（故任何级数在 r=1 的和为 0）")

# ---------------- CM-17
for th0 in (.3,1.5,3.0):
    kk=math.sin(th0/2); K=ellipk(kk*kk); w=1.7
    s=solve_ivp(lambda t,z:[z[1],-w*w*math.sin(z[0])],(0,4*K/w),[0,2*kk*w],rtol=1e-11,atol=1e-12,dense_output=True)
    near(s.y[0,-1],0,1e-6); near(s.y[1,-1],2*kk*w,1e-6); near(s.sol(K/w)[0],th0,1e-6)
    zz=s.sol(np.linspace(.05,4*K/w-.05,400)); assert not np.any((abs(zz[0])<1e-3)&(zz[1]>0)&(abs(zz[1]-2*kk*w)<1e-4*w))
v0=5.;w=1.7;mm=4*w*w/v0**2; T=4*ellipk(mm)/v0
s=solve_ivp(lambda t,z:[z[1],-w*w*math.sin(z[0])],(0,T),[0,v0],rtol=1e-11,atol=1e-12); near(s.y[0,-1],2*math.pi,1e-7); near(s.y[1,-1],v0,1e-7)
ok("CM-17 摆动周期 4K/ω、转动周期 4K(m)/v0")

# ---------------- CM-21
def orth(n):
    Q,_=np.linalg.qr(np.random.randn(n,n)); return Q
def el(n): return (orth(n),np.random.randn(n),np.random.randn(n),np.random.randn())
def mul(g,h): return (g[0]@h[0],g[0]@h[1]+g[1],g[2]+g[0]@h[2]+h[3]*g[1],g[3]+h[3])
def xi(g,h): return g[1]@(g[0]@h[2])+.5*(g[1]@g[1])*h[3]
for n in (1,2,3,5):
    for _ in range(50):
        g_,h_,l_=el(n),el(n),el(n)
        near(xi(g_,h_)+xi(mul(g_,h_),l_), xi(h_,l_)+xi(g_,mul(h_,l_)),1e-9)
b=(np.eye(3),np.array([1.,0,0]),np.zeros(3),0.); c=(np.eye(3),np.zeros(3),np.array([1.,0,0]),0.)
assert xi(b,c)-xi(c,b)==1 and all(np.allclose(u,v) for u,v in zip(mul(b,c),mul(c,b)))
ok("CM-21 完整伽利略群上的 Bargmann 二上闭链")

# ---------------- CM-19
def hoh(R): P=math.sqrt(2*R/(1+R)); return P-1+1/math.sqrt(R)-P/R
def bi(R,B):
    d=math.sqrt(2*B/(1+B)); a=math.sqrt(2*B/(R*(R+B))); return abs(d-1)+abs(R*a/B-d/B)+abs(a-1/math.sqrt(R))
near(hoh(16)-bi(16,64), 0.0098, .1); assert hoh(16)-bi(16,64)>9/1000
h=lambda u,r:(1-u)/math.sqrt(1+u)+math.sqrt(u+r)
for R in (1.5,5,9,12,40):
    for u in (.9/R,.3/R,.01/R): near(bi(R,1/u), math.sqrt(2)*h(u,1/R)-1-1/math.sqrt(R),1e-12)
cub=lambda x:x**3-(1+2*math.sqrt(2))*x*x+x+1
xs=brentq(cub,3,4); Rs=xs*xs; near(Rs,11.9387654726,1e-9)
R2=brentq(lambda R:R**3-15*R*R-9*R-1,15,16); near(R2,15.5817187387,1e-9)
xv,rr=sp.symbols('x r')
d=sp.expand((xv**2-1)**2-(xv-(rr-1))**2*(1+xv**2)-2*(rr-1)*(xv**3-(1+2*rr)*xv**2+xv+1)); assert sp.rem(d,rr**2-2,rr)==0
for R in np.concatenate([np.linspace(1.02,30,300),[Rs-1e-3,Rs+1e-3,R2-1e-3,R2+1e-3]]):
    us=np.linspace(1e-7,1,4000)[:-1]/R
    vals=np.array([math.sqrt(2)*h(u,1/R)-1-1/math.sqrt(R) for u in us]); H=hoh(R)
    if R>Rs+1e-9: assert vals[0]<H
    else: assert vals.min()>=H-1e-12
    if R>R2: assert vals.max()<=H+1e-12
near(sp.N(sp.Integer(1)),1)
u=sp.symbols('u'); assert sp.expand((3+u)**2*(u+sp.Rational(1,9))-(1+u)**3-(sp.Rational(20,3)*u+sp.Rational(28,9)*u**2))==0
ok("CM-19 闭式、阈值 R*=%.10f 与 R2=%.10f，扫描一致"%(Rs,R2))

# ---------------- CM-23
for eps in (.1,.03,.01):
    Om=lambda s:1.5+.5*math.sin(s); dOm=lambda s:.5*math.cos(s)
    Tn=4.; f=lambda t,z:[z[1],-Om(eps*t)**2*z[0]]
    s=solve_ivp(f,(0,Tn/eps),[1.,.3],rtol=1e-10,atol=1e-12)
    J=(s.y[1]**2/np.array([Om(eps*x) for x in s.t])+np.array([Om(eps*x) for x in s.t])*s.y[0]**2)/2
    ss=np.linspace(0,Tn,4000); G=np.array([dOm(z)/(2*Om(z)**2) for z in ss]); B_=max(abs(G)); M_=max(abs(np.gradient(G,ss)))*1.01
    bb,cc=eps*B_,eps*eps*M_; tau=Tn/eps; E=math.exp(2*cc*tau); assert bb<=.5
    assert max(abs(J-J[0]))<=(bb*(1+3*E)+3*cc*tau*E)*J[0]
w0,q,p,w1=sp.symbols('w q p w1',positive=True); g1=sp.symbols('g1')
Jp=(2*p*(-w0**2*q)/w0-p**2*w1/w0**2+w1*q**2+w0*2*q*p)/2
assert sp.simplify(Jp+g1*q*p+w1/(2*w0**2)*(p**2-w0**2*q**2)-g1*q*p)==0
ok("CM-23 振子作用量漂移界")

# ---------------- CM-24
q_,v_,m_,P_=sp.symbols('q v m p',positive=True); w_=sp.symbols('w')
Lg=m_*(v_**2+q_**2*w_**2)/2+sp.sin(q_)*v_*w_; Y=sp.solve(sp.diff(Lg,w_)-P_,w_)[0]
Rr=Lg.subs(w_,Y)-P_*Y
for z in (q_,v_): assert sp.simplify(sp.diff(Rr,z)-sp.diff(Lg,z).subs(w_,Y))==0
ok("CM-24 Routhian 偏导恒等式（含交叉项例）")

# ---------------- EL-05
X=sp.symbols('x y z',real=True); s_=sp.symbols('s',positive=True); tt=sp.symbols('t',real=True)
def curl(F): return [sp.diff(F[2],X[1])-sp.diff(F[1],X[2]),sp.diff(F[0],X[2])-sp.diff(F[2],X[0]),sp.diff(F[1],X[0])-sp.diff(F[0],X[1])]
def cross(a,b): return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
A0=[X[1]**2*tt,X[2]*X[0]*tt**2,X[0]**3*X[1]]; ph0=X[0]*X[1]*tt+X[2]**2
Bf=curl(A0); Ef=[-sp.diff(ph0,X[i])-sp.diff(A0[i],tt) for i in range(3)]
sc={X[i]:s_*X[i] for i in range(3)}
Ah=[sp.integrate(sp.expand(c_*s_),(s_,0,1)) for c_ in cross([b_.subs(sc,simultaneous=True) for b_ in Bf],X)]
assert all(sp.expand(a_-b_)==0 for a_,b_ in zip(curl(Ah),Bf))
W=[Ef[i]+sp.diff(Ah[i],tt) for i in range(3)]
phh=-sp.integrate(sp.expand(sum(W[i].subs(sc,simultaneous=True)*X[i] for i in range(3))),(s_,0,1))
assert all(sp.expand(-sp.diff(phh,X[i])-sp.diff(Ah[i],tt)-Ef[i])==0 for i in range(3))
ok("EL-05 同伦公式重建势")

# ---------------- EL-06
e_=np.array([1.,2.,0]); kv=np.array([0,0,2.]); c0=3.; om=c0*2; bv=np.cross(kv,e_)/om
assert np.allclose(np.cross(kv,bv),-om/c0**2*e_) and not np.allclose(np.cross(kv,np.cross(kv,e_)/5),-5/c0**2*e_)
ok("EL-06 色散关系")

# ---------------- EL-07
xs4=sp.symbols('x0:4'); sg=[-1,1,1,1]; kk4=[3,1,2,2]; a4=[1,2,-1,5]
assert sum(s0*k0**2 for s0,k0 in zip(sg,kk4))==0
phs=sum(a*b for a,b in zip(kk4,xs4)); ka=sum(a*b for a,b in zip(kk4,a4)); n2=sum(k0**2 for k0 in kk4)
chi=-sp.Rational(ka,2*n2)*sum(s0*k0*x0 for s0,k0,x0 in zip(sg,kk4,xs4))*sp.cos(phs)
Dv4=sum(sp.diff(a4[i]*sp.cos(phs)+sg[i]*sp.diff(chi,xs4[i]),xs4[i]) for i in range(4)); assert ka!=0 and sp.simplify(Dv4)==0
al,be=sp.symbols('alpha beta'); ch=al*sp.sin(phs)+be*sp.cos(phs)
assert sp.simplify(sum(sg[i]*sp.diff(ch,xs4[i],2) for i in range(4)))==0
ok("EL-07 类光模的线性增长规范；正弦型规范必败")

# ---------------- EL-16
r=sp.symbols('r',positive=True); T_=sp.symbols('T',positive=True)
near(quad(lambda rho:rho/np.sqrt(1-rho**2),0,1)[0],1.0,1e-7)   # 二维降维核质量
psi=(r-1)**sp.Rational(5,2); uu=psi+r*sp.diff(psi,r); assert sp.limit(sp.diff(uu,r,2),r,1,'+')==sp.oo
assert sp.limit(sp.diff(psi,r,2),r,1,'+')==0
f3=lambda x:np.exp(-x[0]**2-2*x[1]**2+.3*x[2])+x[0]*x[2]**2
# 球均值恒等式 r^2 dM/dr = int rho^2 M_rho(Δf)，取多项式精确核对
th,ph,rh=sp.symbols('theta phi rho',positive=True)
n_=[sp.sin(th)*sp.cos(ph),sp.sin(th)*sp.sin(ph),sp.cos(th)]
poly=X[0]**4+X[0]**2*X[1]*2+X[2]**3*X[0]+X[1]**2*X[2]**2
def mean(F,R): 
    F=F.subs({X[i]:sp.Rational(i+1,3)+R*n_[i] for i in range(3)},simultaneous=True)
    return sp.integrate(sp.integrate(sp.expand(F*sp.sin(th)),(ph,0,2*sp.pi)),(th,0,sp.pi))/(4*sp.pi)
lap=sum(sp.diff(poly,z,2) for z in X)
assert sp.simplify(rh**2*sp.diff(mean(poly,rh),rh)-sp.integrate(sp.expand(rh**2*mean(lap,rh)),(rh,0,rh)))==0
ok("EL-16 球均值恒等式；C^2 位移初值在焦点失去 C^2")

# ---------------- EL-39
s=solve_ivp(lambda t,z:[(-2*z[0]+3*(z[1]-z[0]))/1,(-4*z[1]+3*(z[0]-z[1]))/2],(0,1.3),[1.,-2.],rtol=1e-11,atol=1e-12)
near(s.y[0,-1]+2*s.y[1,-1],(1-4)*math.exp(-2*1.3),1e-8)
assert abs((math.exp(-1)-math.exp(-.5))/2)>.1
x0=lambda t:math.exp(-t)-2*math.exp(-2*t); x1=lambda t:math.exp(-t)
for tt0 in (.1,1.,2.):
    d0=-math.exp(-tt0)+4*math.exp(-2*tt0); near(d0,-x0(tt0)+(x1(tt0)-x0(tt0)))
assert x0(0)+x1(0)==0 and x0(1)+x1(1)>.4
ok("EL-39 电容加权平均；两条反例")

# ---------------- EL-42 （对平方坐标逐分支解线性方程，精确）
def sites(a,b):
    Xx,Yy,Zz=sp.symbols('X Y Z'); a,b=sp.Rational(*a),sp.Rational(*b)
    fx=4*Xx-12*Yy+a*(-48*Zz+12*(Xx+Yy))-2*b; fy=4*Yy-12*Xx+a*(-48*Zz+12*(Xx+Yy))-2*b; fz=a*(32*Zz-48*(Xx+Yy))+4*b
    dt=[]; total=0
    for pat in itertools.product((0,1),repeat=3):
        un=[z for z,pf in zip((Xx,Yy,Zz),pat) if pf]; zero={z:0 for z,pf in zip((Xx,Yy,Zz),pat) if not pf}
        eqs=[e0.subs(zero) for e0,pf in zip((fx,fy,fz),pat) if pf]
        if not un: sol={}
        else:
            S=sp.solve(eqs,un,dict=True); assert len(S)==1 and len(S[0])==len(un); sol=S[0]
        if all(v0>0 for v0 in sol.values()):
            total+=2**len(un); vv={**zero,**sol}; A1,B1,C1=vv[Xx],vv[Yy],vv[Zz]
            h1=12*A1-12*B1+a*(-48*C1+12*(3*A1+B1))-2*b; h2=12*B1-12*A1+a*(-48*C1+12*(A1+3*B1))-2*b; h3=a*(96*C1-48*(A1+B1))+4*b
            c1=24*a-24; e1=96*a
            dt.append((pat,A1,B1,C1,h1*h2*h3-h1*e1**2*B1*C1-c1**2*A1*B1*h3+2*c1*e1**2*A1*B1*C1-h2*e1**2*A1*C1))
    return total,dt
for (a,b,nn) in (((-1,16),(-2,5),5),((-1,8),(1,5),7),((-4,25),(-1,5),13)):
    n0,dt=sites(a,b); assert n0==nn and all(z[-1]!=0 for z in dt); print("    D4h",nn,[str(z[-1]) for z in dt])
ok("EL-42 临界点恰为 5/7/13 个且均非退化")
print("ALL PASSED（数值部分不能代替证明）")
