"""G11 数值/精确核对。断言失败即报错。数值检验不能代替证明。
运行: python -I G11_check.py"""
import itertools, math
from fractions import Fraction as Fr
import numpy as np, sympy as sp
rng=np.random.default_rng(11)
def rc(*s): return rng.normal(size=s)+1j*rng.normal(size=s)
def unitary(n): return np.linalg.qr(rc(n,n))[0]
def dens(n,r): a=rc(n,r); m=a@a.conj().T; return m/np.trace(m).real
X=np.array([[0,1],[1,0]],complex); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1,-1]).astype(complex); I2=np.eye(2)
def eta(x): x=np.asarray(x,float); return np.where(np.abs(x)<1e-14,0,-x*np.log(np.where(np.abs(x)<1e-14,1,np.abs(x))))
S=lambda r: eta(np.linalg.eigvalsh(r)).sum()

def qi01():
    for _ in range(200):
        d=rng.integers(2,6); k=rng.integers(2,4); p=rng.dirichlet(np.ones(k))
        rs=[dens(d,rng.integers(1,d+1)) for _ in p]; U=unitary(d)
        assert S(sum(a*b for a,b in zip(p,rs)))>=sum(a*S(b) for a,b in zip(p,rs))-1e-9
        assert S(rs[0])<=eta(np.diag(U.conj().T@rs[0]@U).real).sum()+1e-9
    v=rc(4); v/=np.linalg.norm(v); assert abs(S(np.outer(v,v.conj())))<1e-9
    assert .5*(eta(-1.)+eta(0.))>eta(-.5)      # 删去半正定
def expm(H,t):
    w,v=np.linalg.eigh(H); return v@np.diag(np.exp(1j*t*w))@v.conj().T
def qi06():
    n=5
    def op(A,i): 
        M=np.eye(1)
        for j in range(n): M=np.kron(M,A if j==i else I2)
        return M
    for al in (.5,1.,3.):
        H=sum(abs(i-j)**-al*op(Z,i)@op(Z,j) for i in range(n) for j in range(i))
        for t in (.3,1.1):
            U=expm(H,t); A=U@op(X,0)@U.conj().T
            for r in range(1,n):
                c=np.linalg.norm(A@op(X,r)-op(X,r)@A,2)
                assert abs(c-2*abs(math.sin(2*t*r**-al)))<1e-9
def ptB(r): return r.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
def qi14():
    # 正规形: 交替滤波得到 Bell 对角, PPT <=> |t1|+|t2|+|t3|<=1
    ok=[0,0]
    for _ in range(200):
        r=dens(4,4); r=.35*r+.65*dens(4,4) if rng.random()<.5 else r
        ppt=np.linalg.eigvalsh(ptB(r))[0]>=0; q=r.copy()
        for _ in range(3000):
            R=q.reshape(2,2,2,2); a=np.einsum('ikjk->ij',R)
            w,v=np.linalg.eigh(a); A=v@np.diag((w/np.sqrt(w[0]*w[1]))**-.5)@v.conj().T; q=np.kron(A,I2)@q@np.kron(A,I2).conj().T
            b=np.einsum('kikj->ij',q.reshape(2,2,2,2)); w,v=np.linalg.eigh(b); B=v@np.diag((w/np.sqrt(w[0]*w[1]))**-.5)@v.conj().T
            q=np.kron(I2,B)@q@np.kron(I2,B).conj().T
            if np.linalg.norm(a/np.trace(a)-I2/2)+np.linalg.norm(b/np.trace(b)-I2/2)<1e-11: break
        q/=np.trace(q).real
        T=np.array([[np.trace(q@np.kron(s,u)).real for u in (X,Y,Z)] for s in (X,Y,Z)])
        assert ppt==(np.linalg.svd(T)[1].sum()<=1+1e-7) or abs(np.linalg.eigvalsh(ptB(r))[0])<1e-6; ok[int(ppt)]+=1
    assert min(ok)>10
    t=sp.symbols('t1:4'); s=[sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.Matrix([[1,0],[0,-1]])]
    M=(sp.eye(4)+sum((t[i]*sp.kronecker_product(s[i],s[i]) for i in range(3)),sp.zeros(4)))/4
    for v,l in (([1,0,0,1],1+t[0]-t[1]+t[2]),([1,0,0,-1],1-t[0]+t[1]+t[2]),([0,1,1,0],1+t[0]+t[1]-t[2]),([0,1,-1,0],1-t[0]-t[1]-t[2])):
        assert sp.simplify(M*sp.Matrix(v)-l/4*sp.Matrix(v))==sp.zeros(4,1)
def qi16():
    ky=lambda P,k: np.sort(np.linalg.svd(P)[1]**2)[::-1][:k].sum()
    for _ in range(200):
        d=4; P=rc(d,d); P/=np.linalg.norm(P); leaves=[P]
        for _ in range(3):
            i=rng.integers(len(leaves)); L=leaves.pop(i); W=np.linalg.qr(rc(3*d,d))[0]
            Ms=[W[j*d:(j+1)*d] for j in range(3)]
            leaves+= [m@L for m in Ms] if rng.random()<.5 else [L@m.T for m in Ms]
        for k in range(1,d+1): assert ky(P,k)<=sum(ky(L,k) for L in leaves)+1e-10
        assert abs(sum(np.linalg.norm(L)**2 for L in leaves)-1)<1e-10
def qi18():
    n,k=3,3
    for f,lo,hi in ((lambda x:x*x+5,-2,2),(lambda x:1/x,.5,3),(lambda x:x*np.log(x),.1,3)):
        fm=lambda A:(lambda w,v:v@np.diag(f(w))@v.conj().T)(*np.linalg.eigh(A))
        for _ in range(50):
            W=np.linalg.qr(rc(k*n,n))[0]; a=[W[j*n:(j+1)*n] for j in range(k)]
            xs=[(lambda u:u@np.diag(rng.uniform(lo,hi,n))@u.conj().T)(unitary(n)) for _ in a]
            D=sum(b.conj().T@fm(x)@b for b,x in zip(a,xs))-fm(sum(b.conj().T@x@b for b,x in zip(a,xs)))
            assert np.linalg.eigvalsh((D+D.conj().T)/2)[0]>-1e-8
    K=k*n; V=np.block([[np.eye(K)-W@W.conj().T,W],[W.conj().T,np.zeros((n,n))]]); assert np.allclose(V@V,np.eye(K+n)) and np.allclose(V,V.conj().T)
def qi19():
    # 实值公式在支撑不相容时破坏联合凸性: rho=|0><0|, sigma1=|0><0|, sigma2=|1><1|, log 0:=0
    D=lambda x,y: sum((0 if a==0 else a*math.log(a))-(0 if b==0 else a*math.log(b)) for a,b in zip(x,y))
    assert D([1,0],[1,0])==0==D([1,0],[0,1]) and abs(D([1,0],[.5,.5])-math.log(2))<1e-12
def qi54():
    for p,d in ((5,3),(5,4),(7,3)):
        n=3
        for _ in range(6):
            al=rng.integers(0,p,n); c=rng.integers(0,p,n); w=rng.integers(0,p,n)
            D={tuple((i*c+j*w)%p) for i in range(p) for j in range(p)}; C=[tuple((i*c)%p) for i in range(p)]
            ph=lambda u: sum(int(a)*int(x)**d for a,x in zip(al,u))%p
            inv=all(ph(tuple((x+y)%p for x,y in zip(u,cc)))==ph(u) for u in D for cc in C)
            gen=[c,w]; df=all(sum(int(al[i])*int(c[i])*math.prod(int(g[i]) for g in us) for i in range(n))%p==0 for us in itertools.product(gen,repeat=d-1))
            assert inv==df
    p=3; assert all(((u+c)**3-(v+c)**3-(u**3-v**3))%p==0 for u in range(3) for v in range(3) for c in range(3))
def qi56():
    w=np.exp(2j*np.pi/3); Xs=np.roll(np.eye(3),1,axis=0).astype(complex); Zs=np.diag([1,w,w*w])
    F=np.array([[w**(i*j) for j in range(3)] for i in range(3)])/3**.5; P=np.diag([1,w,w]) 
    key=lambda U:(lambda V:tuple(np.round(V.ravel()*1e5).astype(complex)+0))(U/ (lambda z:z/abs(z))(U.ravel()[np.flatnonzero(abs(U.ravel())>1e-6)[0]]))
    G={key(np.eye(3,dtype=complex)):np.eye(3,dtype=complex)}; fr=list(G.values())
    while fr:
        nf=[]
        for g in fr:
            for h in (Xs,Zs,F,P):
                k=g@h; q=key(k)
                if q not in G: G[q]=k; nf.append(k)
        fr=nf
    assert len(G)==216
    def cnt(v):
        v=v/np.linalg.norm(v); return (sum(abs(abs(np.vdot(v,g@v))-1)<1e-9 for g in G.values()),sum(abs(abs(np.vdot(v,g@v.conj()))-1)<1e-9 for g in G.values()))
    assert cnt(np.array([0,5,-3-4j]))==(3,3) and cnt(np.array([0,1,-1j]))==(3,3) and cnt(np.array([0,13,-5-12j]))==(3,3)
    r=(cnt(np.array([0,1,-1.])),cnt(np.array([0,1,1.]))); assert r==((24,24),(6,6))
def qi58():
    n=8; w=(-2,2) # w=-2+2i
    def ip(a,b,ps):
        re=im=0
        for x in range(8):
            s=(-1)**bin(b&x).count('1'); (p,q),(u,v)=ps[x^a],ps[x]; re+=s*(p*u+q*v); im+=s*(p*v-q*u)
        return re*re+im*im
    ps=[(-1,2)]+[(1,0)]*7; assert sum(p*p+q*q for p,q in ps)==12
    v=[Fr(ip(a,b,ps),144) for a in range(8) for b in range(8)]
    assert v[0]==1 and all(x==Fr(1,9) for x in v[1:]) and sum(x*x for x in v)==Fr(16,9)==Fr(2*8,9)
    x,y,N=sp.symbols('x y N',real=True)   # 族 s+w e0 的平坦条件: y^2=x^2, |N+2x|=|2x|, |2x+2x^2|=|2x|
    assert {(r[x],r[N]) for r in sp.solve([N+2*x+2*x,2*x+2*x**2+2*x],[x,N],dict=True)}=={(-2,8),(0,0)}
def qi63():
    # 二元加法自对偶全偶重码: n 必为偶; 暴力 n<=3, 并核对零点计数
    for n in range(1,4):
        V=list(itertools.product(range(4),repeat=n)); wt=lambda u:sum(x>0 for x in u)
        assert sum((-1)**wt(u) for u in V)==(-2)**n
        om=lambda u,v:sum((a!=b and a>0 and b>0) for a,b in zip(u,v))%2; add=lambda u,v:tuple(a^b for a,b in zip(u,v))
        ev=[u for u in V if wt(u)%2==0 and any(u)]; found=False
        def ext(span,k):
            if k==0: return True
            for u in ev:
                if u not in span and all(om(u,s)==0 for s in span):
                    ns=span|{add(u,s) for s in span}
                    if all(wt(s)%2==0 for s in ns) and ext(ns,k-1): return True
            return False
        assert ext({(0,)*n},n)==(n%2==0)
def qi140():
    for T in (5,8,16):
        F=np.exp(2j*np.pi*np.outer(range(T),range(T))/T)/T**.5
        for ph in rng.random(20):
            P=abs(F.conj().T@np.exp(2j*np.pi*ph*np.arange(T))/T**.5)**2; m=(T*ph-np.arange(T)+T/2)%T-T/2
            assert all(p<=1/(4*x*x)+1e-9 for p,x in zip(P,m) if abs(x)>1e-9)
            for k in (.6,1,1.5,2,3,4): assert P[abs(m)>=k].sum()<=1/(2*k-1)+1e-9
        d=3; U=unitary(d); ev,V=np.linalg.eig(U); V=np.linalg.qr(V)[0]; phi=np.angle(ev)/(2*np.pi); c=rc(d); c/=np.linalg.norm(c)
        st=np.array([np.linalg.matrix_power(U,x)@(V@c) for x in range(T)])/T**.5; pr=(abs(F.conj().T@st)**2).sum(1)
        q=sum(abs(c[i])**2*abs(F.conj().T@np.exp(2j*np.pi*phi[i]*np.arange(T))/T**.5)**2 for i in range(d)); assert np.allclose(pr,q)
def qi77():
    H=np.diag([0,1]); assert H[1,1]==1 and np.linalg.eigvalsh(H)[0]==0
    J=np.array([[0,1],[-1,0]]); 
    for _ in range(20): v=rc(2); assert abs(np.vdot(v,J@v).real)<1e-10 and np.linalg.norm(J@v)>1e-6
    for _ in range(50):
        A=rc(4,4); A=A+A.conj().T; w,v=np.linalg.eigh(A); u=rc(4); u/=np.linalg.norm(u)
        assert np.vdot(u,A@u).real-w[0]>=(w[1]-w[0])*(1-abs(np.vdot(v[:,0],u))**2)-1e-9
def ss01():
    A=rng.normal(size=(3,3)); B=2*np.pi*np.linalg.inv(A).T
    for _ in range(50):
        G=B.T@rng.integers(-3,4,3); g=np.linalg.norm(G)
        if g<1e-9: continue
        k=-G/2+np.cross(G,rng.normal(size=3)); kp=k+G; assert abs(np.linalg.norm(k)-np.linalg.norm(kp))<1e-8
        lam=2*np.pi/np.linalg.norm(k); s=abs(k@G)/(np.linalg.norm(k)*g); assert abs(2*(2*np.pi/g)*s-lam)<1e-9
        assert np.allclose(np.exp(1j*A@(kp-k)),1)
def ss05():
    from scipy.integrate import quad
    I=lambda d: quad(lambda x:math.sqrt(math.sin(x)**2+d*d*math.cos(x)**2)-math.sin(x),0,math.pi/2,points=[min(d,1.5)],limit=200)[0]
    c=math.cos(1)**2/3
    for d in (.9,.5,.1,1e-2,1e-3,1e-4): assert I(d)>=c*d*d*math.log(1/d)
    for n in (3,5,4,6):
        x=np.pi*np.arange(n)/n; g=lambda d:4*(np.sqrt(np.cos(x)**2+d*d*np.sin(x)**2)-abs(np.cos(x))).sum()
        for d in (.01,.1,.7):
            if n%2: assert g(d)<=2*d*d*(np.sin(x)**2/abs(np.cos(x))).sum()+1e-12
            else: assert g(d)>=4*d-1e-12
            t1,t2=1+d,1-d; H=np.zeros((2*n,2*n))
            for j in range(2*n): H[j,(j+1)%(2*n)]+= t1 if j%2==0 else t2; H[(j+1)%(2*n),j]+= t1 if j%2==0 else t2
            H0=np.sort(np.linalg.eigvalsh(H))[:n].sum()*2; assert abs(-H0-4*np.sqrt(np.cos(x)**2+d*d*np.sin(x)**2).sum())<1e-9
def ss08():
    for _ in range(300):
        a=rng.integers(-60,60,2); b=rng.integers(-60,60,2); det=a[0]*b[1]-a[1]*b[0]
        if det==0: continue
        res=[]
        for (u,v) in ((a,b),(b-3*a,a+0),(5*a+2*b,2*a+b)):
            u,v=u.copy(),v.copy(); 
            if u@u>v@v: u,v=v,u
            n0=u@u; st=0
            while True:
                v=v-int(round(Fr(int(u@v),int(u@u))))*u; st+=1
                if v@v>=u@u: break
                u,v=v,u
            assert 2*abs(u@v)<=u@u<=v@v and st<=math.log2(n0/(u@u))+2+1e-9; res.append((u@u,v@v,abs(u@v)))
        assert len(set(res))==1
def ss48():
    def rot(n,e): 
        K=rng.normal(size=(n,n))*e; K=K-K.T; from scipy.linalg import expm as ex; return ex(K)
    N=lambda M:np.linalg.norm(M,2)
    for n in (2,3,4,5):
        for _ in range(60):
            A,B=rot(n,.2),rot(n,.02); a,b=rng.normal(size=n),rng.normal(size=n); E=np.eye(n); C=A@B@A.T@B.T
            assert N(C-E)<=2*N(A-E)*N(B-E)+1e-12
            # [alpha,beta](0)
            inv=lambda M,m:(M.T,-M.T@m); mul=lambda p,q:(p[0]@q[0],p[0]@q[1]+p[1])
            g=mul(mul((A,a),(B,b)),mul(inv(A,a),inv(B,b)))
            assert np.allclose(g[1],(A-E)@b+(E-C)@b+A@(E-B)@A.T@a)
def ss47():
    for s,want in ((Fr(1),8),(Fr(2),4),(Fr(1,4),4),(Fr(4),4)):
        c=0
        for p,q,r,w in itertools.product(range(-3,4),repeat=4):
            c+= abs(p*w-q*r)==1 and p*p+s*r*r==1 and q*q+s*w*w==s and p*q+s*r*w==0
        assert c==want
for f in (qi01,qi06,qi14,qi16,qi18,qi19,qi54,qi56,qi58,qi63,qi140,qi77,ss01,ss05,ss08,ss48,ss47): f(); print('ok',f.__name__,flush=True)
