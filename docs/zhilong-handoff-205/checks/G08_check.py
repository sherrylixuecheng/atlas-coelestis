"""G08 检验脚本：断言失败即报错。数值核对不是证明。"""
import numpy as np, sympy as sp, itertools, math
from scipy.linalg import expm
from scipy.integrate import solve_ivp, quad
rng=np.random.default_rng(8)
def z(e): assert sp.simplify(sp.expand(e))==0,e
def ok(n): print('ok',n)
# ---------- QA-12
a,b,p,q,g,sig=sp.symbols('a b p q gamma sigma',real=True); s=sp.symbols('s',real=True)
red=lambda e: sp.expand(sp.expand(e).subs(s**2,a**2+b**2))
psi=sp.Matrix([p*a-q*b,p*b+q*a,0]); e3=sp.Matrix([0,0,s]); phi=sp.Matrix([a,b,0])
for sg in (1,-1):
    A=sg*g*psi+q*e3; B=sp.Matrix([q*b,-q*a,sg*g*q*s])
    z(B.dot(phi)); z(red(A.dot(B)))
    C=A+sg*g*B
    z(C[0]-g*p*sg*a); z(C[1]-g*p*sg*b); z(C[2]-q*(1+g**2)*s)
X=1+0j; v=(1,0)
for P,Q in((5,2),(5,2),(7,3),(7,3)): v=(P*v[0]-Q*v[1],P*v[1]+Q*v[0])
assert v==(0,1682); assert 2*(1+4)==2*5
gg=(7+sp.sqrt(13))/6; z(3*(1+gg**2)-7*gg)
def ks2(x,t=1e-12):
    d=abs(x[0])-abs(x[1])
    if d>t: return 1
    if d<-t: return 0
    w=np.conj(x[0])*x[1]
    if w.real>t: return 1
    if w.real<-t: return 0
    return int(w.imag>0)
for k in range(4000):
    if k%2: th=np.pi/4
    else: th=rng.uniform(0,np.pi/2)
    ph=rng.choice([0,np.pi/2,np.pi,3*np.pi/2]) if k%4==1 else rng.uniform(0,2*np.pi)
    x=np.array([np.cos(th),np.sin(th)*np.exp(1j*ph)]); y=np.exp(1j*rng.uniform(0,6))*np.array([-np.conj(x[1]),np.conj(x[0])])
    assert ks2(x)+ks2(y)==1
# Lean 中 ksTwo_scalar 的线性组合
A,Ab,Bb,Bz,Cc,Cb,D,Db,N=sp.symbols('A Ab Bb B C Cb D Db N')
z(N*(Cb*D)-N*(-(Ab*Bz))-(Ab*D*(A*Cb+Bz*Db)-Cb*D*(Ab*A-N)-Ab*Bz*(Db*D-N)))
ok('QA-12')
# ---------- QA-03
n=7; S=np.eye(n+1,n,-1); x=rng.normal(size=n)+1j*rng.normal(size=n); y=rng.normal(size=n)+1j*rng.normal(size=n)
assert abs(np.vdot(S@x,S@y)-np.vdot(x,y))<1e-12 and np.allclose((S@x)[0],0); ok('QA-03')
# ---------- QA-21
a_,b_,c_,d_=sp.symbols('a b c d',real=True)
z(((a_+d_)**2+(b_-c_)**2-(a_-d_)**2-(b_+c_)**2)/4-(a_*d_-b_*c_))
R=lambda t: np.array([[np.cos(t),np.sin(t)],[-np.sin(t),np.cos(t)]])
qw=lambda k: np.array([[0,1/k],[-k,0]])
assert np.allclose(qw(2.)@qw(3.),np.diag([-3/2,-2/3])); 
for _ in range(50):
    M=rng.normal(size=(2,2)); 
    if np.linalg.det(M)<0: M=M[::-1]
    M/=math.sqrt(np.linalg.det(M)); U,sv,V=np.linalg.svd(M)
    if np.linalg.det(U)<0: U=U@np.diag([1,-1]); V=np.diag([1,-1])@V
    an=lambda K: np.arctan2(K[0,1],K[0,0])%(2*np.pi)
    out=R(an(U)+np.pi)@qw(1.)@qw(sv[0])@R(an(V))   # diag(-t,-1/t), t=sv0
    assert np.allclose(out,M,atol=1e-9)
qpot=lambda x: np.sin(3*x)+x*x-2
sol=solve_ivp(lambda x,u:[u[1],qpot(x)*u[0],u[3],qpot(x)*u[2]],(0,1.7),[1,0,0,1],rtol=1e-11,atol=1e-12).y[:,-1]
assert abs(sol[0]*sol[3]-sol[2]*sol[1]-1)<1e-8
sol=solve_ivp(lambda x,u:[u[1],(-1-0.5j)*u[0],u[3],(-1-0.5j)*u[2]],(0,1.),[1+0j,0,0,1],rtol=1e-11,atol=1e-12).y[:,-1]
C,Cp,Ss,Sp=sol; al=(C+Sp)/2+1j*(Cp*1-Ss)/2; be=None
# 右端出射波 e^{ix}: 反推左端系数, |入射|^2-|反射|^2-|透射|^2 != 0
L=np.linalg.solve(np.array([[C,Ss],[Cp,Sp]]),np.array([1,1j])); inc=(L[0]+L[1]/1j)/2; ref=(L[0]-L[1]/1j)/2
assert abs(abs(inc)**2-abs(ref)**2-1)>0.1; ok('QA-21')
# ---------- QA-24
G=0.8; sm=np.array([[0,1],[0,0]],complex)
gen=lambda r,ga: ga*(sm@r@sm.conj().T-.5*(sm.conj().T@sm@r+r@sm.conj().T@sm))
Phi=lambda r,t,ga: np.array([[r[0,0]+(1-np.exp(-ga*t))*r[1,1],np.exp(-ga*t/2)*r[0,1]],[np.exp(-ga*t/2)*r[1,0],np.exp(-ga*t)*r[1,1]]])
r=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2)); h=1e-5
assert np.allclose((Phi(r,.7+h,G)-Phi(r,.7-h,G))/(2*h),gen(Phi(r,.7,G),G),atol=1e-8)
P_,c__,B_=sp.symbols('p c b',real=True)
M=sp.Matrix([[1+(1-P_)*B_**2,c__*B_],[c__*B_,P_*B_**2]]); z(M.det()-B_**2*(P_-c__**2+P_*(1-P_)*B_**2))
for _ in range(2000):
    pp,cc=rng.uniform(0,1),rng.uniform(-1,1)
    ch=np.array([[1,0,0,cc],[0,0,0,0],[0,0,1-pp,0],[cc,0,0,pp]]); assert (np.linalg.eigvalsh(ch)[0]>-1e-12)==(cc*cc<=pp+1e-12)
ok('QA-24')
# ---------- QA-32
def gk(K,Ls,r): return -1j*(K@r-r@K)+sum(l@r@l.conj().T-.5*(l.conj().T@l@r+r@l.conj().T@l) for l in Ls)
cm=lambda m,k: rng.normal(size=(m,k))+1j*rng.normal(size=(m,k))
for _ in range(20):
    K=cm(5,5);K=K+K.conj().T; Ls=[cm(5,5) for _ in range(3)]; Rr=np.zeros((5,5),complex); Rr[:2]=cm(2,5); QQ=np.diag([0,0,1,1,1.])
    assert abs(np.trace(QQ@gk(K,Ls,Rr@Rr.conj().T))-sum(np.linalg.norm(QQ@l@Rr)**2 for l in Ls))<1e-9
sx=np.array([[0,1],[1,0]],complex); r0=np.diag([1,0]).astype(complex)
assert np.trace(np.diag([0,1])@gk(sx,[],r0))==0 and np.allclose(gk(sx,[],gk(sx,[],r0))[1,1],2)
# 有限时间不变性：QLP=0 且 Q(iH+½ΣL†L)P=0 -> e^{tL} 保持支撑；破坏第二条则泄漏
Pj=np.diag([1,1,0,0,0.]);Qj=np.eye(5)-Pj
Ls=[ (lambda l: l-Qj@l@Pj)(cm(5,5)) for _ in range(2)]; Kk=.5*sum(l.conj().T@l for l in Ls)
H=cm(5,5);H=H+H.conj().T; off=1j*Qj@Kk@Pj; H=Pj@H@Pj+Qj@H@Qj+off+off.conj().T
assert np.linalg.norm(Qj@(1j*H+Kk)@Pj)<1e-12
def sup(H,Ls):
    n=len(H); I=np.eye(n); L=-1j*(np.kron(H,I)-np.kron(I,H.T))
    for l in Ls: L=L+np.kron(l,l.conj())-.5*(np.kron(l.conj().T@l,I)+np.kron(I,(l.conj().T@l).T))
    return L
v_=cm(5,1); v_=Pj@v_; rh=v_@v_.conj().T
o=(expm(.3*sup(H,Ls))@rh.reshape(-1)).reshape(5,5); assert np.linalg.norm(Qj@o)<1e-9
o=(expm(.3*sup(H-off-off.conj().T,Ls))@rh.reshape(-1)).reshape(5,5); assert np.trace(Qj@o).real>1e-4
ok('QA-32')
# ---------- QA-09
E=np.diag([.5,1.,0]);M=np.sqrt(E);rh=cm(3,3);rh=rh@rh.conj().T
assert abs(np.trace(E@M@rh@M)-np.trace(E@E@rh))<1e-9; ok('QA-09')
# ---------- QA-06 Klein 变换：两个对易的费米模 -> 反对易
c=np.array([[0,1],[0,0]]); Z=np.diag([1,-1]); I=np.eye(2)
c1=np.kron(c,I); c2=np.kron(I,c); assert np.allclose(c1@c2,c2@c1); kl=np.kron(Z,I)@c2
assert np.allclose(c1@kl+kl@c1,0) and np.allclose(c1.T@kl+kl@c1.T,0) and np.allclose(kl@kl.T,c2@c2.T); ok('QA-06')
# ---------- QF-04
for N_ in (2,4,6):
    B1,B2=.3*sx,.4*np.array([[1,0],[0,-1]]); U=expm(-1j*B2)@expm(-1j*B1); 
    T=sum(np.linalg.matrix_power(-1j*B2,k)@np.linalg.matrix_power(-1j*B1,m)/math.factorial(k)/math.factorial(m) for k in range(N_+1) for m in range(N_+1-k))
    bd=sum(.7**k/math.factorial(k) for k in range(N_+1,40)); assert np.linalg.norm(U-T,2)<=bd+1e-14
ok('QF-04')
# ---------- QF-92/146
val=quad(lambda g:(1-math.sqrt(1+3*g*g))/g,1e-12,1)[0]; assert abs(val-(math.log(1.5)-1))<1e-9
aa=math.log(1.5)-1
def endpoint(eps):
    f=lambda t,y: -1j*np.array([[0,np.sqrt(3)*np.exp(eps*t)],[np.sqrt(3)*np.exp(eps*t),2]])@y
    T0=math.log(1e-9)/eps; so=solve_ivp(f,(T0,0),np.array([1+0j,0]),rtol=1e-9,atol=1e-11,method='DOP853').y[:,-1]
    return so
errs=[]
for eps in (.2,.1,.05):
    y_=endpoint(eps); y_=y_/abs(y_[0])*1.0; full=np.array([np.exp(-1j*aa/eps),*endpoint(eps)])
    full=full/((full[0]+full[1])/2); tgt=np.array([1,math.sqrt(3)/2,-.5])/((1+math.sqrt(3)/2)/2)
    errs.append(np.linalg.norm(full-tgt))
print('  GML 端点误差 ε=.2,.1,.05:',np.round(errs,4)); assert errs[2]<.6*errs[1]<.6*.8*errs[0]+1e-3 and errs[2]<.05
Hm=np.array([[aa,0,0],[0,0,math.sqrt(3)],[0,math.sqrt(3),2]]); w=np.array([1,math.sqrt(3)/2,-.5]); assert np.linalg.norm(Hm@w-(w@Hm@w)/(w@w)*w)>.2
ok('QF-92/146')
# ---------- QF-14
ts=np.array([.1,.4,1.]); Kc=np.array([[math.exp(s_+t_) for t_ in ts] for s_ in ts]); assert np.linalg.eigvalsh(Kc)[0]>-1e-12
ok('QF-14')
# ---------- QF-50
cnt=0
for _ in range(20000):
    k=rng.integers(1,5); x_=rng.uniform(0,.5,k); w_=rng.exponential(size=k); m=[(w_*x_**j).sum() for j in range(3)]
    assert m[1]**2<=m[0]*m[2]+1e-12 and 2*m[2]<=m[1]+1e-12
for _ in range(20000):
    A0=rng.uniform(.1,3); B0=rng.uniform(0,A0/2); C0=rng.uniform(0,B0/2)
    if B0*B0<=A0*C0 and 2*C0<B0-1e-6:
        y0=(B0/2-C0)/(A0/2-B0); p0=(A0/2-B0)/(.5-y0); r0_=A0-p0; cnt+=1
        assert 0<y0<.5 and p0>0 and r0_>-1e-9 and abs(p0*y0+r0_/2-B0)<1e-9 and abs(p0*y0*y0+r0_/4-C0)<1e-9
assert cnt>1000
Y,Pp,Aa,Bb_,Cc_=sp.symbols('y p a b c'); h1=Pp*(sp.Rational(1,2)-Y)-(Aa/2-Bb_); h2=Y*(Aa/2-Bb_)-(Bb_/2-Cc_)
z(Pp*Y+(Aa-Pp)/2-Bb_+h1); z(Pp*Y**2+(Aa-Pp)/4-Cc_+(Y+sp.Rational(1,2))*h1+h2); z((Aa-Pp)*(sp.Rational(1,2)-Y)-(Bb_-Aa*Y)+h1); z((Bb_-Aa*Y)*(Aa/2-Bb_)-(Aa*Cc_-Bb_**2)+Aa*h2)
m2,rho=sp.symbols('m rho',positive=True); xx=1/(2*m2**2); w0=2*rho/m2
z(w0*xx-rho/m2**3); z(w0*xx**2-rho/(2*m2**5)); z(w0*xx**3-rho/(4*m2**7)); ok('QF-50')
print('G08 全部断言通过')
