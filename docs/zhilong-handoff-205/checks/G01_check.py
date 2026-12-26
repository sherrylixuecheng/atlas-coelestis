#!/usr/bin/env python3
"""G01 检验脚本。精确算术部分断言反例；浮点部分只作独立核对，不能代替证明。"""
import itertools, math
import numpy as np, sympy as sp
from fractions import Fraction as F
rng=np.random.default_rng(1)
def herm(n,real=False):
    a=rng.normal(size=(n,n))+(0 if real else 1j*rng.normal(size=(n,n))); return (a+a.conj().T)/2
def ok(s): print('ok  ',s)

# ---------- 费米子算符（占据数基, 与 lean_dft 的 jwSign 相同）
def fock(M):
    D=1<<M; cs=[]
    for i in range(M):
        c=np.zeros((D,D))
        for s in range(D):
            if not s>>i&1: c[s|1<<i,s]=(-1)**bin(s&((1<<i)-1)).count('1')
        cs.append(c)
    return cs   # 产生算符

# ---------- QM-01
def f_cubic(n): return (1+n[2]**3)/2
for _ in range(200):
    n=rng.normal(size=3); n/=np.linalg.norm(n)
    assert 0<=f_cubic(n)<=1 and abs(f_cubic(n)+f_cubic(-n)-1)<1e-12
r1,r2,r3=sp.symbols('r1:4'); S=sp.sqrt(3)/2; h=sp.Rational(1,2)
pts=[(0,0,1),(S,0,h),(-S,0,h)]
assert sp.solve([sum(a*b for a,b in zip((r1,r2,r3),p))-sp.Integer(1)*p[2]**3 for p in pts],[r1,r2,r3])==[]
# 仪器: Kraus 族的后态与顺序测量概率
K=[rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)) for _ in range(4)]
G=sum(k.conj().T@k for k in K); w,v=np.linalg.eigh(G); R=v@np.diag(w**-.5)@v.conj().T; K=[k@R for k in K]
rho=herm(3); rho=rho@rho; rho/=np.trace(rho).real
p=[np.trace(k@rho@k.conj().T).real for k in K]; assert abs(sum(p)-1)<1e-12
assert abs(sum(np.trace(l@k@rho@k.conj().T@l.conj().T).real for k in K for l in K)-1)<1e-12
ok('QM-01')

# ---------- QM-14  簇动能分解 + 阈值组合
for _ in range(50):
    N=5; m=rng.uniform(.2,4,N); q=rng.normal(size=(N,3)); cl=rng.integers(0,3,N)
    P=q.sum(0); Mt=m.sum(); lhs=sum(q[i]@q[i]/(2*m[i]) for i in range(N)); rhs=P@P/(2*Mt)
    for c in set(cl):
        I=cl==c; MC=m[I].sum(); PC=q[I].sum(0); k=PC-MC/Mt*P; rhs+=k@k/(2*MC)
        for i in np.where(I)[0]: k=q[i]-m[i]/MC*PC; rhs+=k@k/(2*m[i])
    assert abs(lhs-rhs)<1e-10
def partitions(s):
    if not s: yield []; return
    a,rest=s[0],s[1:]
    for r in range(len(rest)+1):
        for c in itertools.combinations(rest,r):
            for p_ in partitions([x for x in rest if x not in c]): yield [frozenset((a,)+c)]+p_
for _ in range(20):
    n=5; E={}
    for r in range(1,n+1):
        for c in itertools.combinations(range(n),r):
            c=frozenset(c); best=0.0 if r==1 else min(sum(E[b] for b in p_) for p_ in partitions(sorted(c)) if len(p_)>1)
            E[c]=best-(0 if r==1 else rng.uniform(0,1)*(rng.random()<.6))
    allp=[p_ for p_ in partitions(list(range(n))) if len(p_)>1]
    a=min(sum(E[b] for b in p_) for p_ in allp); b=min(sum(E[x] for x in p_) for p_ in allp if len(p_)==2)
    assert abs(a-b)<1e-12
ok('QM-14')

# ---------- QM-15  质量加权对项
for _ in range(20):
    mi,mj,m0=rng.uniform(.1,5,3); li,lj=math.sqrt(m0/mi),math.sqrt(m0/mj); lam=li*li+lj*lj
    y=rng.normal(size=(2,3)); u=np.zeros((3,6))
    for a in range(3): u[a,a]=li/math.sqrt(lam); u[a,3+a]=-lj/math.sqrt(lam)
    assert np.allclose(u@u.T,np.eye(3))
    assert abs(np.linalg.norm(li*y[0]-lj*y[1])-math.sqrt(lam*np.sum((u@y.ravel())**2)))<1e-12
ok('QM-15')

# ---------- MB-02  CAR 表示唯一性
M=3; C=fock(M); D=1<<M; kd=2
Q,_=np.linalg.qr(rng.normal(size=(D*kd,D*kd))+1j*rng.normal(size=(D*kd,D*kd)))
A=[Q@np.kron(c.T,np.eye(kd))@Q.conj().T for c in C]     # 任一表示的湮灭算符
Pv=np.eye(D*kd)
for a in A: Pv=Pv@(a@a.conj().T)
assert np.allclose(Pv@Pv,Pv) and round(np.trace(Pv).real)==kd
w,v=np.linalg.eigh(Pv); Kb=v[:,w>.5]
cols=[]
for s in range(D):
    X=Kb
    for i in reversed(range(M)):
        if s>>i&1: X=A[i].conj().T@X
    cols.append(X)
U=np.hstack(cols); assert np.allclose(U.conj().T@U,np.eye(D*kd))
for i in range(M): assert np.allclose(U.conj().T@A[i]@U,np.kron(C[i].T,np.eye(kd)))
ok('MB-02')

# ---------- MB-04  任意长度 Wick
def nord(word,C):   # word: (dag,i) ; 正规序(带符号)
    D=C[0].shape[0]; cr=[k for k,w in enumerate(word) if w[0]]; an=[k for k,w in enumerate(word) if not w[0]]
    perm=cr+an; sg=(-1)**sum(perm[i]>perm[j] for i in range(len(perm)) for j in range(i+1,len(perm)))
    X=np.eye(D)
    for k in perm: X=X@(C[word[k][1]] if word[k][0] else C[word[k][1]].T)
    return sg*X
def con(x,y): return 1. if (not x[0] and y[0] and x[1]==y[1]) else 0.
def wick(word,C):
    """按递推 φ·:w: = :φw: + Σ(-1)^k C(φ,w_k):w\\k: 展开成 {未收缩子序列:系数}"""
    if not word: return {():1.}
    out={}
    for rest,c in wick(word[1:],C).items():
        out[(word[0],)+rest]=out.get((word[0],)+rest,0)+c
        for k,y in enumerate(rest):
            z=con(word[0],y)
            if z: r=rest[:k]+rest[k+1:]; out[r]=out.get(r,0)+c*(-1)**k
    return out
for _ in range(60):
    n=int(rng.integers(0,8)); word=tuple((bool(rng.integers(2)),int(rng.integers(3))) for _ in range(n))
    X=np.eye(8)
    for dg,i in word: X=X@(C[i] if dg else C[i].T)
    Y=sum(c*nord(r,C) for r,c in wick(word,C).items())
    assert np.allclose(X,Y)
ok('MB-04')

# ---------- MB-10  秩 ≠ N+1
def rdm1(psi,C): return np.array([[psi.conj()@(ci@(cj.T@psi)) for cj in C] for ci in C])
for M_,N in ((4,3),(5,4),(3,2)):
    Cc=fock(M_); psi=np.array([rng.normal()+1j*rng.normal() if bin(s).count('1')==N else 0 for s in range(1<<M_)]); psi/=np.linalg.norm(psi)
    e=np.linalg.eigvalsh(rdm1(psi,Cc)); assert np.allclose(sorted(e),[0]+[1]*N)
Cc=fock(5); psi=np.zeros(32); psi[0b00111]=.6; psi[0b11001]=.8   # N=3, 秩 5=N+2 可实现
assert np.linalg.matrix_rank(rdm1(psi,Cc))==5
ok('MB-10')

# ---------- MB-18  η 配对 2-RDM 全谱
for L in (1,2,3,4):
    C2=fock(2*L) if L<4 else None
    for m in range(0,L+1):
        if L<4:
            psi=np.zeros(1<<2*L)
            for u in itertools.combinations(range(L),m):
                psi[sum((1<<i)|(1<<(L+i)) for i in u)]=(-1)**sum(u)/math.sqrt(math.comb(L,m))
            prs=list(itertools.product(range(2*L),repeat=2))
            V=np.array([C2[q].T@(C2[p_].T@psi) for p_,q in prs]); ev=np.linalg.eigvalsh(V@V.T)
            assert abs(ev[-1]-2*m*(L-m+1)/L)<1e-10
            if L>1:
                x=2*m*(m-1)/(L*(L-1)); exp_=sorted([0]*(L*(2*L+1))+[x]*(L*(2*L-1)-1)+[2*m*(L-m+1)/L])
                assert np.allclose(sorted(ev),exp_)
        if L>1: assert F(m*(m-1),L*(L-1))<=F(m*(L-m+1),L)
        if L>1: assert (F(m*(m-1),L*(L-1))==F(m*(L-m+1),L))==(m in(0,L))
ok('MB-18')

# ---------- MF-09
def pairform(V,A,B):
    M=A.shape[0]; W=V.reshape(M,M,M,M); return .5*(np.einsum('ijkl,ik,jl',W,A,B)-np.einsum('ijkl,il,jk',W,A,B))
for _ in range(10):
    M=3; V=herm(9); q,_=np.linalg.qr(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3))); x,y=q[:,0],q[:,1]
    r=lambda u:np.outer(u.conj(),u); w=(np.outer(x,y)-np.outer(y,x)).ravel()
    assert abs(pairform(V,r(y)-r(x),r(y)-r(x))+.5*w.conj()@V@w)<1e-12 and abs(np.vdot(w,w)-2)<1e-12
Vs=np.eye(4); Sw=np.eye(4)[[0,2,1,3]]; Vs=(Vs+Sw)/2          # 对称子空间投影
w=np.array([0,1,-1,0]); assert np.allclose(Vs@w,0) and np.linalg.eigvalsh(Vs)[0]>-1e-12
for _ in range(20):
    u=rng.normal(size=2)+1j*rng.normal(size=2); u/=np.linalg.norm(u); g=np.outer(u.conj(),u); assert abs(pairform(Vs,g,g))<1e-12
ok('MF-09')

# ---------- MF-07  反例: 半正定但非局部极小
t=sp.symbols('t',real=True); c,s_=sp.cos(t),sp.sin(t)
assert sp.simplify((2*c-2*c**2-s_**2)+(1-c)**2)==0
a1,b1=sp.symbols('a1 b1',real=True); En=lambda p,q:sp.cos(p)+sp.cos(q)-2*sp.cos(p)*sp.cos(q)-sp.sin(p)*sp.sin(q)
H2=sp.hessian(En(a1,b1),(a1,b1)).subs({a1:0,b1:0}); assert H2==sp.Matrix([[1,-1],[-1,1]])
# 嵌入四自旋轨道 (1,2|3,4), 含混合方向: 一般行列式上的数值 Hessian
C4=fock(4); n=[c_@c_.T for c_ in C4]; NA=n[0]+n[1]; I=np.eye(16)
sz=lambda a,b:n[a]-n[b]; sx=lambda a,b:C4[a]@C4[b].T+C4[b]@C4[a].T
for W in (8.,):
    H=sz(0,1)+sz(2,3)-2*sz(0,1)@sz(2,3)-sx(0,1)@sx(2,3)+W*(NA-I)@(NA-I)
    ref=np.zeros(16); ref[0b0101]=1
    ov=[(1,0),(3,2),(3,0),(1,2)]
    def en(z):
        X=sum(zz*C4[a]@C4[i].T for zz,(a,i) in zip(z,ov)); X=X-X.conj().T
        w,v=np.linalg.eigh(1j*X); psi=(v*np.exp(-1j*w))@(v.conj().T@ref); return (psi.conj()@H@psi).real
    f=lambda p:en(p[:4]+1j*p[4:]); hh=1e-3; E8=np.eye(8)*hh; f0=f(np.zeros(8))
    grad=np.array([(f(e)-f(-e))/(2*hh) for e in E8]); assert abs(grad).max()<1e-9
    He=np.array([[ (f(a+b)-f(a-b)-f(b-a)+f(-a-b))/(4*hh*hh) for b in E8] for a in E8]); ev=np.linalg.eigvalsh(He)
    assert ev[0]>-1e-4 and ev[1]>1; print('     MF-07 Hessian 本征值',np.round(ev,3))
    z=np.zeros(8); z[0]=z[1]=.1; assert f(z)<f0-1e-6 and abs(f(z)-f0+(1-math.cos(.2))**2)<1e-10
# 非正则稳定参考态的二阶展开 (随机复积分): Q = k^dag A k + Re k^dag B k^*
M_,No=5,2; hh_=herm(M_); W_=herm(M_*M_); Sw=np.zeros((M_*M_,)*2)
for i in range(M_):
    for j in range(M_): Sw[i*M_+j,j*M_+i]=1
W_=(W_+Sw@W_@Sw)/2; Wa=(W_-W_@Sw).reshape((M_,)*4)            # <pq||rs>
P0=np.diag([1.]*No+[0.]*(M_-No)).astype(complex); mf=lambda g:np.einsum('pqrs,sq->pr',Wa,g)
Fk=hh_+mf(P0); hh_[:No,No:]-=Fk[:No,No:]; hh_[No:,:No]-=Fk[No:,:No]; Fk=hh_+mf(P0); assert abs(Fk[:No,No:]).max()<1e-12
Eh=lambda g:(np.trace(hh_@g)+.5*np.trace(mf(g)@g)).real
from scipy.linalg import expm
o,vv=slice(0,No),slice(No,M_)
for _ in range(5):
    k=rng.normal(size=(M_-No,No))+1j*rng.normal(size=(M_-No,No)); KK=np.zeros((M_,M_),complex); KK[vv,o]=k; KK[o,vv]=-k.conj().T
    Q=(np.trace(Fk[vv,vv]@k@k.conj().T)-np.trace(Fk[o,o]@k.conj().T@k)+np.einsum('ajib,ai,bj',Wa[vv,o,o,vv],k.conj(),k)).real+np.einsum('abij,ai,bj',Wa[vv,vv,o,o],k.conj(),k.conj()).real
    e_=lambda t:Eh(expm(t*KK)@P0@expm(-t*KK)); t_=1e-3
    assert abs((e_(t_)+e_(-t_)-2*e_(0))/(2*t_*t_)-Q)<1e-3*max(1,abs(Q)) and abs(e_(t_)-e_(-t_))/(2*t_)<1e-3
ok('MF-07')

# ---------- CR-08 / ES-02  同一个 4×4 哈密顿量
Hm=sp.Matrix([[0,1,1,0],[1,2,0,2],[1,0,1,0],[0,2,0,10]]); tt=-sp.Rational(1,2)
X1=sp.zeros(4); X1[1,0]=1; X1[3,2]=1; X2=sp.zeros(4); X2[2,0]=1; X2[3,1]=1
assert X1*X2==X2*X1; T=tt*(X1+X2); assert T**3==sp.zeros(4)
Hb=(sp.eye(4)-T+T*T/2)*Hm*(sp.eye(4)+T+T*T/2)
assert Hb[1,0]==0 and Hb[2,0]==0 and Hb[0,0]==-1
B=Hb[1:3,1:3]; assert B==sp.Matrix([[sp.Rational(3,2),-h],[h,sp.Rational(3,2)]])
assert set(B.eigenvals())=={sp.Rational(3,2)+sp.I/2,sp.Rational(3,2)-sp.I/2}
assert [ (Hm+sp.eye(4))[:k,:k].det() for k in range(1,5)]==[1,2,1,7]     # H+1>0 ⇒ E_CCS=-1 < λ_min
print('     CR-08 H 本征值',np.round(np.linalg.eigvalsh(np.array(Hm,float)),5),' CCS',Hb[0,0],' <3|Hbar|0> =',Hb[3,0])
# 亏损版本 H_{10,11}=1: 收集 Jordan 块
Hd=sp.Matrix([[0,1,1,0],[1,sp.Rational(3,2),0,1],[1,0,1,0],[0,1,0,10]]); Hdb=(sp.eye(4)-T+T*T/2)*Hd*(sp.eye(4)+T+T*T/2)
assert Hdb[1:3,1:3]==sp.Matrix([[sp.Rational(3,2),0],[h,sp.Rational(3,2)]]); assert Hdb[1,0]==0 and Hdb[2,0]==0 and not Hdb[1:3,1:3].is_diagonalizable()
# 与 T=0 连续相连: H(λ)=diag + λ·offdiag 上的解
def res(t,l):
    Hl=np.array(Hm,float); d=np.diag(np.diag(Hl)); Hl=d+l*(Hl-d); TT=t[0]*np.array(X1,float)+t[1]*np.array(X2,float)
    return ((np.eye(4)-TT+TT@TT/2)@Hl@(np.eye(4)+TT+TT@TT/2))
from scipy.optimize import fsolve
sol=np.zeros(2)
for l in np.linspace(0,1,201): sol=fsolve(lambda t:res(t,l)[1:3,0],sol,xtol=1e-13)
print('     从 T=0 连续延拓到 λ=1 的振幅',sol); assert np.allclose(sol,[-.5,-.5],atol=1e-8)
ok('CR-08 ES-02')

# ---------- CR-10  Kronecker 和的投影残量
for _ in range(5):
    a,b=3,4; HA=rng.normal(size=(a,a)); HB=rng.normal(size=(b,b)); H=np.kron(HA,np.eye(b))+np.kron(np.eye(a),HB)
    r=H[:,0].reshape(a,b); r0=np.zeros((a,b)); r0[:,0]+=HA[:,0]; r0[0,:]+=HB[:,0]; assert np.allclose(r,r0)
d=sp.Symbol('d',real=True); H1=sp.Matrix([[0,1],[1,d]]); T1=lambda t:sp.Matrix([[1,0],[t,1]]); tq=sp.Symbol('tq')
Hq=(T1(-tq)*H1*T1(tq)).applyfunc(sp.expand); assert sp.expand(Hq[1,0]-(1+d*tq-tq**2))==0 and Hq[0,0]==tq   # 两个根之和 = d
ok('CR-10')

# ---------- RS-14
def lhs(e,mu,m,g,w):
    dv=lambda a,b:0 if b==0 else a/b; tr=0
    for n_ in range(len(e)):
        if n_!=g: tr+=dv(sum(mu[a][g,n_]*m[a][n_,g] for a in range(3)),e[n_]-e[g]-w)+dv(sum(mu[a][n_,g]*m[a][g,n_] for a in range(3)),e[n_]-e[g]+w)
    return w/2*complex(tr).imag
Rn=lambda mu,m,g,n_:complex(sum(mu[a][g,n_]*m[a][n_,g] for a in range(3))).imag
for w in (1.,-1.,2.,-3.,.7):
    e=[0.,1.,-1.,2.,3.]; mu=[herm(5) for _ in range(3)]; m=[herm(5) for _ in range(3)]
    r=sum(0 if (e[n_]**2==w*w) else w*w*Rn(mu,m,0,n_)/(e[n_]**2-w*w) for n_ in range(1,5)); d=-.25*sum(Rn(mu,m,0,n_) for n_ in range(1,5) if e[n_]**2==w*w)
    assert abs(lhs(e,mu,m,0,w)-r-d)<1e-12
# 去掉 Hermite 性: mu_01=mu_10=1, m_10=i, m_01=0, Delta=2, omega=1 -> 1/2 对 1/3
z=np.zeros((2,2),complex); mu_=[np.array([[0,1],[1,0]],complex),z,z]; m_=[np.array([[0,0],[1j,0]]),z,z]
assert abs(lhs([0.,2.],mu_,m_,0,1.)-.5)<1e-15 and Rn(mu_,m_,0,1)*1/(4-1)==1/3
ok('RS-14')

# ---------- ES-03
assert sp.Matrix([[0,-1],[1,0]]).eigenvals()=={sp.I:1,-sp.I:1}
N0=sp.Matrix([[h,-h],[h,-h]]); assert N0**2==sp.zeros(2) and N0!=sp.zeros(2)
for _ in range(10):
    n_=4; w=rng.uniform(.5,2,n_); Kk=herm(n_,True)*.3; A=np.diag(w)+Kk; s=np.diag(np.sqrt(w))
    assert np.allclose(s@(A+Kk)@s,np.diag(w**2)+2*s@Kk@s)
    ev=np.linalg.eigvals(np.block([[A,Kk],[-Kk,-A]])); psd=np.linalg.eigvalsh(A+Kk)[0]>0; assert psd==(abs(ev.imag).max()<1e-8)
ok('ES-03')

# ---------- ES-07
def loop(t):
    v=np.array([np.cos(.4)+0j,np.sin(.4)*np.exp(2j*np.pi*t)*np.cos(2*np.pi*t),np.sin(.4)*np.exp(4j*np.pi*t)*np.sin(2*np.pi*t)]); return v
def dl(t,h=1e-5): return (loop(t+h)-loop(t-h))/(2*h)
tg=(np.arange(4000)+.5)/4000; conn=np.mean([np.vdot(loop(t),dl(t)) for t in tg]); assert abs(conn.real)<1e-9
G=max(np.linalg.norm(dl(t)) for t in tg)
for L in (5,20,80,320):
    pr=np.prod([np.vdot(loop(k/L),loop((k+1)/L)) for k in range(L)]); err=abs(pr-np.exp(conn)); assert err<=G*G/L*(1+1e-6)
    print('     ES-07 L=%d 误差 %.2e 界 %.2e'%(L,err,G*G/L))
for s2 in (.2,.5,.9):
    for L in (1,2,7,50): assert abs((1-s2+s2*np.exp(2j*np.pi/L))**L-np.exp(2j*np.pi*s2))<=4*np.pi**2*s2/L+1e-12
ok('ES-07'); print('全部通过')
