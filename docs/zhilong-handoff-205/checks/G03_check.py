"""G03 检验脚本。精确算术为主；数值部分只作核对，不能代替证明。断言失败即报错。"""
import itertools, math
from fractions import Fraction as F
import numpy as np, sympy as sp
Rat = sp.Rational
def ok(t): print("ok ", t)

# ---------- SY-02
R = sp.Matrix([[0,-1],[1,-1]])
assert R**3 == sp.eye(2) and sum((R**k).trace()**2 for k in range(3)) == 6
assert R.charpoly().as_expr().as_poly().discriminant() < 0
c, s = Rat(-1,2), sp.sqrt(3)/2
r3 = sp.Matrix([[c,-s],[s,c]]); m = sp.diag(1,-1)
S3 = [r3**k*q for k in range(3) for q in (sp.eye(2), m)]
D = sp.diag(1,2); S3n = [sp.simplify(D*g*D.inv()) for g in S3]
f = lambda G,i,j: sp.simplify(sum(g[i,j]**2 for g in G))
assert [f(S3,i,j) for i in (0,1) for j in (0,1)] == [3]*4
assert f(S3n,0,1) == Rat(3,4) and f(S3n,1,0) == 12           # Kronecker 式需要酉性
sgn = [g.det() for g in S3]
for ch in ([1]*6, sgn):                                       # 不等价时非酉仍为 0
    assert all(sp.simplify(sum(a*g[i,j] for a,g in zip(ch,S3n))) == 0 for i in (0,1) for j in (0,1))
ok("SY-02")

# ---------- SY-12
O = []
for p in itertools.permutations(range(3)):
    for e in itertools.product([1,-1], repeat=3):
        M = [[e[j] if p[j]==i else 0 for j in range(3)] for i in range(3)]
        if round(np.linalg.det(np.array(M))) == 1: O.append(np.array(M))
assert len(O) == 24
A = lambda g: np.abs(g); dt = lambda g: int(round(np.linalg.det(g))); tr = lambda g: int(np.trace(g))
irr = {'A1':lambda g:1,'A2':lambda g:dt(A(g)),'E':lambda g:tr(A(g))-1,'T1':tr,'T2':lambda g:dt(A(g))*tr(g)}
dim = {'A1':1,'A2':1,'E':2,'T1':3,'T2':3}
def chi(l,u):
    C=[2,u]
    while len(C)<=l: C.append(u*C[-1]-C[-2])
    return 1+sum(C[1:l+1])
def br(l,sg=lambda g:1):
    out={}
    for k,h in irr.items():
        z=sum(chi(l,tr(g)-1)*sg(g)*h(g) for g in O); assert z%24==0; out[k]=z//24
    return out
B=[br(l) for l in range(30)]
for l in range(18): assert all(B[l+12][k]==B[l][k]+dim[k] for k in dim)
assert B[2]=={'A1':0,'A2':0,'E':1,'T1':0,'T2':1} and B[3]=={'A1':0,'A2':1,'E':0,'T1':1,'T2':1}
# T_d：非纯转动元 g=-R (R 属 O\T)，chi_l(g)=(-1)^l chi_l(R)；T = {A2=1}
sg=lambda g: irr['A2'](g)
assert br(3,sg)=={'A1':1,'A2':0,'E':0,'T1':1,'T2':1} and br(2)==br(2,lambda g:1)
x,y,z=sp.symbols('x y z')
def sph(p):  # 单位球面平均
    t=0
    for (a,b,c_),co in sp.Poly(sp.expand(p),x,y,z).terms():
        if a%2==b%2==c_%2==0:
            t+=co*sp.factorial2(a-1)*sp.factorial2(b-1)*sp.factorial2(c_-1)/sp.factorial2(a+b+c_+1)
    return t
V4=x**4+y**4+z**4-Rat(3,5)*(x**2+y**2+z**2)**2
ex=lambda q: sph(q**2*V4)/sph(q**2)
eg=[ex(x**2-y**2),ex(2*z**2-x**2-y**2)]; t2=[ex(x*y),ex(y*z),ex(x*z)]
r=sp.symbols('r',positive=True)
# 六个/四个点电荷势展开到 r^4：八面体 (35/4)V4，四面体（立方体顶点 a/sqrt3）-(35/9)V4
def quad(ch):
    t=sp.symbols('t'); tot=0
    for (a,b,c_) in ch:
        d=a*x+b*y+c_*z; r2=x**2+y**2+z**2
        P4=(35*d**4-30*d**2*r2+3*r2**2)/8; tot+=P4
    return sp.expand(tot)
oc=quad([(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)])
q=1/sp.sqrt(3); te=quad([(q,q,q),(q,-q,-q),(-q,q,-q),(-q,-q,q)])
assert sp.expand(oc-Rat(35,4)*V4)==0 and sp.simplify(sp.expand(te+Rat(35,9)*V4))==0
print("   e_g, t_2g 的 V4 平均:",eg[0],t2[0]); assert 2*eg[0]+3*t2[0]==0
ok("SY-12")

# ---------- SY-13 循环双对角行列式
for mm in range(1,6):
    a=sp.symbols('a0:%d'%mm); b=sp.symbols('b0:%d'%mm); Bm=sp.zeros(mm)
    for i in range(mm): Bm[i,i]+=a[i]; Bm[i,(i+1)%mm]+=b[i]
    assert sp.expand(Bm.det()-sp.prod(a)-(-1)**(mm+1)*sp.prod(b))==0
    H=sp.zeros(2*mm); H[:mm,mm:]=Bm; H[mm:,:mm]=Bm.T
    if mm<4: assert sp.expand(H.det()-(-1)**mm*Bm.det()**2)==0
ok("SY-13")

# ---------- CG-08
X=sp.symbols('X')
for n in range(8):
    P=(3+2*X)**2*(2+X)**n
    assert P.subs(X,-1)==1 and sp.diff(P,X).subs(X,-1)==n+4 != 2*n+6
def path_I(n):   # 之字形/直线稠环的块图：fibonacene=路，acene=完全图
    p,q=sp.Integer(1),1+X
    for _ in range(n-1): p,q=q,sp.expand(q+X*p)
    return q
for h in range(1,8):
    for P in (path_I(h).subs(X,X+1), 1+h*(X+1)):
        assert P.subs(X,-1)==1 and sp.diff(P,X).subs(X,-1)==h
assert sp.degree(path_I(3))==2 and sp.degree(1+3*X,X)==1       # 菲 2，蒽 1
ok("CG-08")

# ---------- CG-18
def ssh(n,t1,t2):
    H=np.zeros((2*n,2*n))
    for i in range(2*n):
        t=t1 if i%2==0 else t2; H[i,(i+1)%(2*n)]+=t; H[(i+1)%(2*n),i]+=t
    return H
assert sp.Matrix([[0,3],[3,0]]).eigenvals()=={3:1,-3:1}
for n in range(1,10):
    for t1,t2 in ((2,1),(2,-1),(1,1),(-3,2),(1.5,.7),(2,0)):
        w=np.linalg.eigvalsh(ssh(n,t1,t2)); has=lambda e: np.min(abs(w-e))<1e-9
        assert has(abs(t1-t2)) == (n%2==0 or t1*t2==0)
        lo=min(abs(w)); assert (abs(lo-abs(abs(t1)-abs(t2)))<1e-9)==(n%2==0 or t1*t2<=0)
        if n%2 and t1*t2>0: assert abs(lo**2-(t1*t1+t2*t2-2*t1*t2*math.cos(math.pi/n)))<1e-9
ok("CG-18")

# ---------- SM-28
mMin=lambda k:k*k//2
for k in range(2,400):
    assert mMin(k)<mMin(k)+1<mMin(k+1)
    p,qq=(k,k) if k%2 else (k-1,k+1)
    assert p%2==qq%2==1 and (p+qq)//2==k and (p*p+qq*qq-2)//4<=mMin(k)+1
ok("SM-28")

# ---------- SM-29
def edge(n,l,k):
    c=F(1)
    for j in range(l): c/=2*j+n
    for j in range(k): c/=4*(j+1)*(l+F(n,2)+j)
    return c
for n in range(1,7):
    for l in range(5):
        for k in range(5):
            d=F(2**k*math.factorial(k))
            for j in range(l+k): d*=n+2*j
            assert edge(n,l,k)==1/d
# 与球面积分直接核对：n=3，Y_l=(x+iy)^l 型，取 x=e3 的 zonal 情形 l=1,2：E[e^{Js3}s3], E[e^{Js3}(3 s3^2-1)/2]
u=sp.symbols('u')
for l,Y in ((0,sp.Integer(1)),(1,u),(2,(3*u**2-1)/2),(3,(5*u**3-3*u)/2)):
    for N in range(0,9):
        co=sp.integrate(u**N/sp.factorial(N)*Y,(u,-1,1))/2
        k=(N-l)//2
        assert co==(Rat(*edge(3,l,k).as_integer_ratio()) if N>=l and (N-l)%2==0 else 0)
# 比值严格增、n=1 退化
lam=lambda n,l,J: sum(float(edge(n,l,k))*J**(l+2*k) for k in range(40))
for n in (2,3,5):
    for l in range(4):
        v=[lam(n,l+1,J)/lam(n,l,J) for J in np.linspace(.05,6,60)]; assert all(a<b for a,b in zip(v,v[1:]))
assert abs(lam(1,1,1.)-math.sinh(1))<1e-12
ok("SM-29")

# ---------- KN-14 矩阵树
rng=np.random.default_rng(0)
for n in range(1,5):
    for _ in range(4):
        k=[[int(z) for z in row] for row in rng.integers(0,4,(n,n+1))]  # 最后一列到根
        M=sp.Matrix(n,n,lambda i,j:(sum(k[i]) if i==j else 0)-k[i][j]); t=0
        for f_ in itertools.product(range(n+1),repeat=n):
            def reach(i):
                for _ in range(n+1):
                    if i==n: return True
                    i=f_[i]
                return i==n
            if all(reach(i) for i in range(n)): t+=math.prod(k[i][f_[i]] for i in range(n))
        assert M.det()==t
ok("KN-14")

# ---------- KN-16：四底物两酶（AABB）全质量作用
e=sp.symbols('S1:5 C1:5 EA EB')
S_=e[:4]; C_=e[4:8]; EA,EB=e[8:]
a_=(4,1,4,1); o_=(1,8,1,8); k_=(Rat(1,4),1,Rat(1,4),1); En=(EA,EA,EB,EB)
bind=[a_[i]*S_[i]*En[i]-o_[i]*C_[i] for i in range(4)]
dS=[-bind[i]+k_[i-1]*C_[i-1] for i in range(4)]; dC=[bind[i]-k_[i]*C_[i] for i in range(4)]
sub={EA:6-C_[0]-C_[1],EB:6-C_[2]-C_[3]}
Fv=sp.Matrix(dS+dC).subs(sub); pt=dict(zip(e[:8],(Rat(5,4),9,Rat(5,4),9,4,1,4,1)))
assert all(v==0 for v in Fv.subs(pt)) and 6-4-1==1
Jm=Fv.jacobian(e[:8]).subs(pt); s_=sp.symbols('s')
anti=sp.Matrix(8,4,lambda r_,c_:0)
for c_,(i,j) in enumerate(((0,2),(1,3),(4,6),(5,7))): anti[i,c_]=1; anti[j,c_]=-1
red=(Jm*anti).extract([0,1,4,5],list(range(4))); assert Jm*anti==anti*red
p16=sp.factor(red.charpoly(s_).as_expr())
assert sp.expand(4*p16-(4*s_**4+117*s_**3+607*s_**2-22*s_+8))==0
rt=[complex(z) for z in sp.Poly(p16,s_).nroots()]; assert max(z.real for z in rt)>0.019
print("   KN-16 特征值",max(rt,key=lambda z:z.real))
ok("KN-16")

# ---------- KN-17：快速结合平衡，两个双修饰酶 q=1
def resid(vals):
    x1,y1,e1=vals; return e1+x1*e1/(Rat(1,4)+e1)+y1*e1/(6+e1)
X1,Y1,E1=sp.symbols('X1 Y1 E1')
G=E1+X1*E1/(Rat(1,4)+E1)+Y1*E1/(6+E1)-6
fl=Rat(1,4)*X1*E1/(Rat(1,4)+E1); gl=Y1*E1/(6+E1); at={X1:5,Y1:7,E1:1}
assert G.subs(at)==0 and fl.subs(at)==gl.subs(at)==1
ex_=-sp.diff(G,X1)/sp.diff(G,E1); ey_=-sp.diff(G,Y1)/sp.diff(G,E1)
dd=lambda h,v,ev:(sp.diff(h,v)+sp.diff(h,E1)*ev).subs(at)
fx,fy,gx,gy=dd(fl,X1,ex_),dd(fl,Y1,ey_),dd(gl,X1,ex_),dd(gl,Y1,ey_)
assert (fx,fy,gx,gy)==(Rat(13,93),-Rat(1,93),-Rat(8,31),Rat(3,31))
Mm=sp.Matrix([[-gx-fx,-gy-fy],[fx-gx,fy-gy]]); assert Mm.trace()==Rat(1,93) and Mm.det()==Rat(2,93)
Mp=sp.Matrix([[gx-fx,gy-fy],[fx-gx,fy-gy]]); assert Mp.det()==0 and Mp.trace()<0
assert not (1*24 < 1*Rat(1,4)*(6+24))
ok("KN-17")

# ---------- KN-01
assert F(1,2)*0+F(1,2)*0==0 and F(1,2)*F(1,2)>0 and 1*(1-1)==0<1
ok("KN-01")

# ---------- KN-12：五反应网络与删去逆步后的网络
a,b,yy,k1,k2,k3,k4,k5=sp.symbols('a b y k1:6',positive=True); mu=sp.symbols('mu',positive=True)
rates=lambda k:[k[0]*b**2,k[1]*a*b**2,k[2]*yy,k[3]*a*b,k[4]*yy]
st=sp.Matrix([[0,1,0,-1,1],[1,-2,1,-1,1],[0,0,-1,1,-1]])
def cp(ks,pt_,n=5):
    F_=st[:,:n]*sp.Matrix(rates(ks)[:n]); assert all(sp.simplify(v.subs(pt_))==0 for v in F_)
    return F_.jacobian([a,b,yy]).subs(pt_).charpoly(s_).all_coeffs()
cc=cp([2,mu,Rat(5,3),3,Rat(10,3)],{a:1/mu,b:1/mu,yy:Rat(3,5)/mu**2})
assert [sp.simplify(u_-v_) for u_,v_ in zip(cc,[1,5*(mu+1)/mu,1/mu**2,10/mu**2])]==[0]*4
assert sp.solve(sp.simplify(cc[1]*cc[2]-cc[3]),mu)==[1]
v=sp.symbols('v',positive=True); al,be,et=sp.symbols('al be et',positive=True)
pt_={a:1/al,b:1/be,yy:1/et}
ks=[2*v*be**2,v*al*be**2,v*et,v*al*be]
cc=[sp.expand(sp.simplify(z)) for z in cp(ks+[0],pt_,4)]
assert all(t>0 for z in cc[1:] for t in sp.Poly(z,al,be,et,v).coeffs())
assert all(t>0 for t in sp.Poly(sp.expand(cc[1]*cc[2]-cc[3]),al,be,et,v).coeffs())
ok("KN-12")

# ---------- KN-20
re_=sp.Matrix([[1,0,0,0,0],[0,4,0,0,0],[0,2,4,0,0],[2,0,0,2,0]])
pr=sp.Matrix([[0,0,0,1,0],[0,0,0,6,0],[4,0,0,1,2],[0,0,2,0,2]]); St=pr-re_
fx5=sp.Matrix([2,3,2,2,2]); assert St*fx5==sp.zeros(4,1) and len(St.nullspace())==1
Ee,Ff=Rat(5187522222797,46658000000),Rat(28200219703,46658000000)
Rv=sp.Matrix([[1,0,0,Ee],[0,Rat(1,50),Rat(1,1000),0],[0,0,Rat(5,11),0],[0,0,0,Ff],[0,0,0,0]])
Jk=St*Rv; lamk=Rat(1,500)+Rat(51,500)*sp.I
assert sp.expand((Jk-lamk*sp.eye(4)).det())==0
M20=St*sp.diag(*fx5)*re_.T; Q=-(M20+M20.T); assert all(Q[:k,:k].det()>0 for k in range(1,5))
A_,B_,Cc,Dd=sp.symbols('A B C D'); w4=sp.Matrix([A_,B_,Cc,Dd])
assert sp.expand((w4.T*Q*w4)[0]-(4*(A_-2*Cc+Dd)**2+96*(B_+Cc/2-Dd/4)**2+48*(Cc-Dd/3)**2+Rat(50,3)*Dd**2))==0
for _ in range(300):
    d_=np.exp(rng.normal(0,3,4)); assert max(np.linalg.eigvals(np.array(M20,float)*d_).real)<0
ok("KN-20")

# ---------- RT-05 / RT-11
kap=lambda g:math.sqrt(1+g*g/4)-g/2
assert kap(0)==1 and all(kap(g)<1 for g in (1e-3,.1,1,10))
fr=lambda s: max(F(0),3-3*s)
for s0 in (F(1,2),F(1)): assert s0==1/(s0+fr(s0))
assert F(1,2)*fr(F(1,2))>1*fr(F(1))
r_=sp.symbols('r_',positive=True); assert sp.solve(sp.Eq(r_*(r_+1/r_),1),r_)==[]   # 恒定记忆核 gamma=1：无正根
# 广义 Langevin：gamma(t)=sum g_i e^{-t/tau_i}，omega=1；a 与 b_i=int e^{-(t-s)/tau_i} a ds
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
g=np.array([1.3,.4]); ta=np.array([.7,3.]); w0=1.0
def ode(t,Y):
    A1,C1,*b1=Y; b1=np.array(b1); return [C1-g@b1,w0**2*A1,*(A1-b1/ta)]
sol=solve_ivp(ode,(0,16),[0,1,0,0],rtol=1e-11,atol=1e-13,dense_output=True)
lm=brentq(lambda s:s*s+s*sum(g/(s+1/ta))-w0**2,1e-9,w0)
kp=[sol.sol(t)[0]*w0/math.sqrt(sol.sol(t)[1]**2-1) for t in (.5,2,6,16)]
assert abs(kp[-1]-lm/w0)<1e-6 and all(q_<=1+1e-9 for q_ in kp)
# 噪声方差恒等式：双重积分对闭式
t=2.; n_=1201; ss=np.linspace(0,t,n_); h=ss[1]-ss[0]; wgt=np.full(n_,h); wgt[0]=wgt[-1]=h/2
av=sol.sol(ss)[0]; Kd=abs(ss[:,None]-ss[None,:]); Gm=sum(gg*np.exp(-Kd/tt) for gg,tt in zip(g,ta))
var=(wgt*av)@Gm@(wgt*av); A2,C2=sol.sol(t)[:2]; assert abs(var-((C2**2-1)/w0**2-A2**2))<1e-4
la,mu_=.6,1/.6; T=30.; aa=(math.exp(la*T)-math.exp(-mu_*T))/(la+mu_); cc_=(mu_*math.exp(la*T)+la*math.exp(-mu_*T))/(la+mu_)
assert abs(aa/math.sqrt(cc_**2-1)-la)<1e-9
ok("RT-05/RT-11")

# ---------- RT-10
Lh=lambda r1,r2,s:math.log10(10**(r1*s)+10**(r2*s))
assert Lh(1,-1,1)+Lh(1,-1,-1)-2*Lh(1,-1,0)>0 and abs(Lh(2,2,1)+Lh(2,2,-1)-2*Lh(2,2,0))<1e-12
ok("RT-10"); print("全部断言通过；数值部分不能代替证明")
