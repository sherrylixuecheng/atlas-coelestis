#!/usr/bin/env python3
"""G09 各 ID 的精确/数值核对。断言失败即报错。数值检验不能代替 G09.md 里的证明。
运行：OMP_NUM_THREADS=2 <venv>/bin/python -I G09_check.py"""
import itertools, math, random
import numpy as np, sympy as sp, mpmath as mp
random.seed(9); np.random.seed(9); mp.mp.dps = 30
OK = []
def done(i, s): OK.append(i); print(f"[ok] {i}: {s}", flush=True)
zero = lambda e: sp.simplify(sp.expand(e)) == 0

# ---------- PP-01 jet 恒等式（非交换符号，整数矩阵精确）
def pp01():
    R = lambda: sp.Matrix(3, 3, lambda *_: random.randint(-3, 3))
    for _ in range(3):
        g = sp.Matrix([[1, 2, 0], [0, 1, 3], [0, 0, 1]]) * sp.Matrix([[1, 0, 0], [2, 1, 0], [1, -1, 1]])
        h = g.inv(); G = [R(), R()]; A = [R(), R()]; D = [[R(), R()], [R(), R()]]
        S = [[R(), R()], [R(), R()]]                        # 故意不对称
        Ap = [g*A[j]*h - G[j]*h for j in range(2)]
        H = [-h*G[i]*h for i in range(2)]
        Dp = lambda i, j: G[i]*A[j]*h + g*D[i][j]*h + g*A[j]*H[i] - S[i][j]*h - G[j]*H[i]
        F = lambda D, A, i, j: D(i, j) - D(j, i) + A[i]*A[j] - A[j]*A[i]
        lhs = F(Dp, Ap, 0, 1); rhs = g*F(lambda i, j: D[i][j], A, 0, 1)*h + (S[1][0] - S[0][1])*h
        assert lhs == rhs
    done("PP-01", "F' = gFh + (S_ji - S_ij)h（整数矩阵精确）")
pp01()

# ---------- PP-06
def pp06():
    t12, t13, t23, d = sp.symbols('a b c d', real=True)
    def V(t12, t13, t23, d, m=sp):
        c, s = m.cos, m.sin; e = m.exp(1j*d) if m is np else sp.exp(sp.I*d); eb = 1/e
        return [[c(t12)*c(t13), s(t12)*c(t13), s(t13)*eb],
                [-s(t12)*c(t23)-c(t12)*s(t13)*s(t23)*e, c(t12)*c(t23)-s(t12)*s(t13)*s(t23)*e, s(t23)*c(t13)],
                [s(t12)*s(t23)-c(t12)*s(t13)*c(t23)*e, -c(t12)*s(t23)-s(t12)*s(t13)*c(t23)*e, c(t23)*c(t13)]]
    v = V(t12, t13, t23, d)
    Q = v[0][1]*v[1][2]*sp.conjugate(v[0][2])*sp.conjugate(v[1][1])
    J = sp.cos(t12)*sp.cos(t13)**2*sp.cos(t23)*sp.sin(t12)*sp.sin(t13)*sp.sin(t23)*sp.sin(d)
    assert zero((sp.im(sp.expand(Q, complex=True)) - J).rewrite(sp.cos))
    def rephase(M, al, be): return np.array([[np.exp(1j*(al[i]-be[j]))*M[i][j] for j in range(3)] for i in range(3)])
    real = lambda M: np.abs(np.imag(M)).max() < 1e-13
    a, b, c, dd = .4, .7, 1.1, .9; h = np.pi/2
    for ang in [(0, b, c), (h, b, c)]:
        M = np.array(V(*ang, dd, np)); s = 1 if ang[0] == 0 else 0
        # 行 u 乘 e^{i d}；其余见正文，直接用通用算法核对可实化
        assert any(real(rephase(M, al, be)) for al, be in
                   [((dd, 0, 0), (dd, 0, 0)), ((dd, 0, 0), (0, dd, 0))])
    assert real(rephase(np.array(V(a, b, 0, dd, np)), (0, 0, -dd), (0, 0, -dd)))
    assert real(rephase(np.array(V(a, b, h, dd, np)), (0, -dd, 0), (0, 0, -dd)))
    # 无零元一般引理：用第 0 行、第 0 列相位作基准
    for _ in range(20):
        O = np.linalg.qr(np.random.randn(3, 3))[0]
        M = rephase(O, np.random.rand(3)*6, np.random.rand(3)*6)
        al = [-np.angle(M[i][0]) for i in range(3)]; be = [np.angle(M[0][j]) - np.angle(M[0][0]) for j in range(3)]
        assert real(rephase(M, al, be))
    # 具体见证：酉、四重积虚部非零
    I = sp.I; W = sp.Matrix([[3, 4, 0], [-4, 3, 0], [0, 0, 5]])/5
    s, cc = sp.Rational(3, 5), sp.Rational(4, 5)
    A = sp.Matrix([[1, 0, 0], [0, cc, s], [0, -s, cc]]); B = sp.Matrix([[cc, 0, -I*s], [0, 1, 0], [-I*s, 0, cc]])
    U = A*B*W; assert sp.simplify(U*U.H - sp.eye(3)) == sp.zeros(3)
    q = sp.im(sp.expand(U[0, 1]*U[1, 2]*sp.conjugate(U[0, 2])*sp.conjugate(U[1, 1])))
    assert q != 0; print("   见证 J =", q, "U =", U.tolist())
    done("PP-06", "J 公式的符号、退化角重相位、无零元引理、具体见证")
pp06()

# ---------- PP-09
def pp09():
    g, gp, W1, W2, W3, B, a, b, c, d, r, l, v = sp.symbols('g gp W1 W2 W3 B a b c d r lam v', real=True)
    s1, s2, s3 = sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)
    M = (g*(W1*s1 + W2*s2 + W3*s3) + gp*B*sp.eye(2))/2
    ph = sp.Matrix([a + sp.I*b, c + sp.I*d]); x = M*ph
    n2 = a*a + b*b + c*c + d*d; n = [sp.expand((ph.H*s*ph)[0]) for s in (s1, s2, s3)]
    lhs = sp.expand((x.H*x)[0])
    rhs = n2/4*(g**2*(W1**2+W2**2+W3**2) + gp**2*B**2) + g*gp*B/2*(W1*n[0]+W2*n[1]+W3*n[2])
    assert zero(lhs - rhs) and zero(sum(k*k for k in n) - n2**2)
    W = [W1, W2, W3]; dot = sum(p*q for p, q in zip(W, n))
    alt = (g**2*(sum(w*w for w in W)*n2**2 - dot**2) + (g*dot + gp*B*n2)**2)/(4*n2)
    assert sp.simplify(lhs - alt) == 0
    mu2 = sp.symbols('mu2', positive=True)
    h = sp.symbols('h', real=True); U = -mu2*h**2/2 + l*h**4/4
    v0 = sp.sqrt(mu2/l); assert zero(sp.diff(U, h).subs(h, v0)) and zero(sp.diff(U, h, 2).subs(h, v0) - 2*mu2)
    done("PP-09", "任意真空方向的质量型、|n|=|phi|^2、径向曲率 2mu^2")
pp09()

# ---------- PP-12
def pp12():
    q, u, d, l, e, y = sp.symbols('q u d l e y')
    for _ in range(4):
        A = sp.Matrix(3, 3, lambda *_: random.randint(-3, 3)); A -= sp.trace(A)/3*sp.eye(3)
        B = sp.Matrix(2, 2, lambda *_: random.randint(-3, 3)); B -= sp.trace(B)/2*sp.eye(2)
        K = sp.kronecker_product
        Xs = [K(A, sp.eye(2)) + K(sp.eye(3), B) + q*sp.eye(6), -A.T + u*sp.eye(3), -A.T + d*sp.eye(3),
              B + l*sp.eye(2), sp.Matrix([[e]])]
        t = sp.expand(sum((X**3).trace() for X in Xs)); T = lambda M, k: (M**k).trace()
        r = 3*T(A, 2)*(2*q+u+d) + 3*T(B, 2)*(3*q+l) + 6*q**3+3*u**3+3*d**3+2*l**3+e**3
        assert sp.expand(t - r) == 0 and T(B, 3) == 0
        t2 = sp.expand(t - (Xs[1]**3).trace())                 # 删去 u-bar
        assert sp.expand(t2.subs({q: 0, u: 0, d: 0, l: 0, e: 0}) - T(A, 3)) == 0
    s = {q: sp.Rational(1, 6), u: -sp.Rational(2, 3), d: sp.Rational(1, 3), l: -sp.Rational(1, 2), e: 1}
    for f in (2*q+u+d, 3*q+l, 6*q+3*u+3*d+2*l+e, 6*q**3+3*u**3+3*d**3+2*l**3+e**3): assert f.subs(s) == 0
    done("PP-12", "15 维 tr X^3 分解；删去 u-bar 余 tr A^3；标准超荷")
pp12()

# ---------- PP-15
def pp15():
    th = sp.symbols('th', positive=True)
    # J2 = k1, J4=(1-k0)^2（形状由 Lean 引理给出），k=(cos,-sin,0)
    val = -(sp.sin(th))**2/(4*(1-sp.cos(th))**2)
    assert all(abs(sp.N((val + sp.cot(th/2)**2/4).subs(th, t))) < 1e-12 for t in (.3, 1.1, 2.5)) and sp.limit(val, th, 0) == -sp.oo
    # 原势直接取值：2 Im<p1,p2> + |p1-p2|^4
    f = lambda p1, p2: 2*np.vdot(p1, p2).imag + np.linalg.norm(p1-p2)**4
    best = [min(f(K*np.array([1, 0j]), K*np.array([np.exp(-1j*t), 0j])) for K in np.linspace(.1, 5/t, 4000)) for t in (.5, .2, .1, .05)]
    assert all(x > y for x, y in zip(best, best[1:])) and best[-1] < -100
    # 加质量 m：J2 = m + k1；稳定 <=> m>0。sup J2^2/(4J4) 在 J2<0 上
    def sup(m):
        k0 = 1 - np.logspace(-10, 0, 4000); k1 = -np.sqrt(1-k0**2); J2 = m + k1
        return max([0]+list((J2[J2 < 0]**2/(4*(1-k0[J2 < 0])**2))))
    assert sup(.1) < 1e3 and sup(0) > 1e8 and sup(-.1) > 1e15
    done("PP-15", "极小值 -cot^2/4 -> -inf；加质量后稳定当且仅当 m>0（数值）")
pp15()

# ---------- PP-16
def pp16():
    me, mm, mpi = 0.51099895, 105.6583755, 139.57039
    R0 = (me/mm)**2*((mpi**2-me**2)/(mpi**2-mm**2))**2
    ex, se = 1.2344e-4, math.hypot(.0023e-4, .0019e-4); th = 1.2352e-4
    assert abs(R0-1.2833e-4) < 2e-8 and 15 < (R0-ex)/se < 18 and abs(th-ex)/se < .5
    print(f"   树图 {R0:.5e}; 离实验 {(R0-ex)/se:.1f} sigma; 理论/树图-1 = {(th/R0-1)*100:.2f}%; 理论-实验 {(th-ex)/se:.2f} sigma")
    done("PP-16", "树图比与测量、辐射修正后理论的比较")
pp16()

# ---------- PP-18
def pp18():
    mN, gA, F = 938.919, 1.2754, 92.28
    for g in (13.25, 13.11): print(f"   g={g}: 1 - mN gA/(F g) = {(1-mN*gA/(F*g))*100:.2f}%   (常数为常用值)")
    assert abs(1-mN*gA/(F*13.25)-.021) < .003 and abs(1-mN*gA/(F*13.11)-.010) < .003
    t, m, gA0, f, g0, g1, mp2 = sp.symbols('t m gA0 f g0 g1 M2')
    gg = g0 + g1*t; rhs = 2*mp2*f*gg/(mp2-t)
    assert zero(rhs.subs(t, 0) - 2*f*g0) and zero(sp.cancel((mp2-t)*rhs/(2*mp2*f)) - gg)
    # 去掉正则性的反例：gA=1, f=0, gP=-2m/t
    assert zero(2*m*1 + t*(-2*m/t))
    done("PP-18", "GT 偏差数量级与目录一致；t=0 的 PCAC 式；去正则性反例")
pp18()

# ---------- NP-02
def np02():
    br = lambda x: mp.acos(mp.sqrt(x)) - mp.sqrt(x*(1-x))
    for R, b in [(1, 4), (.3, 5), (2, 2.1)]:
        assert abs(mp.quad(lambda r: mp.sqrt(b/r-1), [R, b]) - b*br(mp.mpf(R)/b)) < 1e-10
    for i in range(1001):
        x = mp.mpf(i)/1000; s = mp.sqrt(x); D = mp.pi/2 - br(x)
        assert 2*s - 2*s**3/3 - 1e-25 <= D <= 2*s + 1e-25
    t = sp.symbols('t')
    assert zero(sp.diff(2*sp.sin(t)-t-sp.sin(t)*sp.cos(t), t) - 2*sp.cos(t)*(1-sp.cos(t)))
    assert zero(sp.diff(t+sp.sin(t)*sp.cos(t)-2*sp.sin(t)+sp.Rational(2, 3)*sp.sin(t)**3, t) - 2*sp.cos(t)**2*(1-sp.cos(t)))
    done("NP-02", "势垒积分、三次余项双侧界")
np02()

# ---------- NP-11
def np11():
    df = lambda n: sp.factorial2(n)
    W = lambda l: sp.Rational(2*(l+1), l)/df(2*l+1)**2*sp.Rational(3, l+3)**2
    for l in range(1, 30):
        r = W(l+1)/W(l)
        assert r == sp.Rational(l*(l+2), (l+1)**2)*sp.Rational(l+3, l+4)**2/(2*l+3)**2 and r < sp.Rational(1, 25)
    assert W(1) == sp.Rational(1, 4) and W(2) == sp.Rational(3, 625)
    print("   E2/E1 系数 =", W(2)/W(1), " 界 1/25")
    done("NP-11", "多极率比与 x^2/25 界")
np11()

# ---------- NP-15
def np15():
    for G in (1, 2, 3, 6):
        L = .5; be = np.random.rand(G)+.1; la = np.sort(np.random.rand(G)*5+.2)
        for rho in (-1.5, 0., .4, 3.):
            M = np.zeros((G+1, G+1)); M[0, 0] = (rho-be.sum())/L; M[0, 1:] = la
            M[1:, 0] = be/L; M[1:, 1:] -= np.diag(la)
            w = np.linalg.eigvals(M); assert np.abs(w.imag).max() < 1e-9; w = np.sort(w.real)
            assert np.diff(w).min() > 1e-6
            for x in w: assert abs(L*x + (be*x/(x+la)).sum() - rho) < 1e-6
            Lm = np.array([[1, *(la/(x+la))] for x in w]); Rm = np.array([[1, *(be/(L*(x+la)))] for x in w]).T
            P = Lm@Rm; assert np.abs(P-np.diag(np.diag(P))).max() < 1e-6*np.abs(P).max() and np.diag(P).min() > 0
    M = np.array([[-1., 1, 1], [.5, -1, 0], [.5, 0, -1]]); assert np.allclose(M@[0, 1, -1], [0, -1, 1])
    done("NP-15", "G=1,2,3,6：G+1 个不同实根、双正交；重 lambda 静默模")
np15()

# ---------- NP-04
def np04():
    f = lambda m, E0: mp.quad(lambda E: mp.sqrt(E*E-m*m)*E*(E0-E)**2, [m, E0])
    for E0, m in [(1, .2), (2, 1), (5, 4), (1, .001), (3, .5)]:
        m, E0 = mp.mpf(m), mp.mpf(E0); x = m/E0; r = mp.sqrt(1-x*x)
        cl = E0**5*(r*(mp.mpf(1)/30-3*x**2/20-2*x**4/15)+x**4/4*mp.log((1+r)/x))
        v = f(m, E0); assert abs(v-cl) < 1e-12*E0**5
        P = E0**5/30-(E0**2*m**3/3-E0*m**4/2+m**5/5); T = m*m*(E0-m)**3/3
        assert P-T-1e-20 <= v <= P-T/2+1e-20 and v < E0**5/30
    print("   m=1,E0=2:", mp.nstr(f(1, 2), 12), "< 16/15")
    done("NP-04", "闭式、双侧界、严格小于 E0^5/30")
np04()

# ---------- NP-06 / AM-53
def np06():
    for _ in range(200):
        de, E, Er = np.random.randn(3)*2; G = np.random.rand()*3+.1; x = E-Er
        S = np.exp(2j*de)*(x-.5j*G)/(x+.5j*G)
        assert abs(abs(1-S)**2/4 - (x*np.sin(de)-G/2*np.cos(de))**2/(x*x+G*G/4)) < 1e-12
        ep = np.random.randn()*3; b = np.exp(2j*de)
        F = abs(b*(ep-1j)/(ep+1j)-1)**2
        assert abs(F - 4*(np.sin(de)*ep-np.cos(de))**2/(1+ep*ep)) < 1e-11
        assert abs(F*(1+ep*ep) - ((2-2*b.real)*ep*ep - 4*b.imag*ep + 2+2*b.real)) < 1e-10
    done("NP-06/AM-53", "带背景相位的弹性谱形；B=1 给 4/(1+e^2)")
np06()

# ---------- AM-03：C^inf(R^3\0) 上的 Pauli 代数，环 Q(i)[x,y,z,r,1/r]，z^2=r^2-x^2-y^2
def am03():
    from collections import defaultdict
    from fractions import Fraction as Fr
    # 单项 (a,b,c,k)-> 系数 (re,im)；用 sympy 太慢，手写
    def add(p, q, s=(1, 0)):
        o = defaultdict(lambda: (Fr(0), Fr(0)), p)
        for m, (u, v) in q.items():
            x, y = o[m]; o[m] = (x+u*s[0]-v*s[1], y+u*s[1]+v*s[0])
        return {m: c for m, c in o.items() if c != (0, 0)}
    sc = lambda p, s: add({}, p, s)
    def red(p):
        while any(m[2] >= 2 for m in p):
            o = {}
            for (a, b, c, k), v in p.items():
                o = add(o, {(a, b, c, k): v} if c < 2 else {(a, b, c-2, k+2): v}) if c < 2 else \
                    add(add(add(o, {(a, b, c-2, k+2): v}), {(a+2, b, c-2, k): v}, (-1, 0)), {(a, b+2, c-2, k): v}, (-1, 0))
            p = o
        return p
    def X(i, p, k=0): return {tuple(m[j]+(j == i)+(k if j == 3 else 0) for j in range(4)): v for m, v in p.items()}
    def rk(k, p): return {(*m[:3], m[3]+k): v for m, v in p.items()}
    def dd(i, p):
        o = {}
        for m, v in p.items():
            if m[i]: o = add(o, {tuple(m[j]-(j == i) for j in range(4)): v}, (m[i], 0))
            if m[3]: n = list(m); n[i] += 1; n[3] -= 2; o = add(o, {tuple(n): v}, (m[3], 0))
        return o
    P = lambda i, p: sc(dd(i, p), (0, -1)); eps = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
    def L(i, p): _, j, k = eps[i]; return red(add(X(j, P(k, p)), X(k, P(j, p)), (-1, 0)))
    def A(i, p):
        _, j, k = eps[i]
        t = add(add(P(j, L(k, p)), P(k, L(j, p)), (-1, 0)), add(L(j, P(k, p)), L(k, P(j, p)), (-1, 0)), (-1, 0))
        return red(add(sc(t, (Fr(1, 2), 0)), rk(-1, X(i, p)), (-1, 0)))
    def H(p):
        o = {}
        for i in range(3): o = add(o, dd(i, dd(i, p)), (Fr(-1, 2), 0))
        return red(add(o, rk(-1, p), (-1, 0)))
    n = 0
    for m in [(1, 0, 0, 0), (1, 1, 0, -1), (0, 1, 1, 1), (2, 1, 0, -3), (1, 2, 1, 2), (0, 0, 0, 1), (0, 0, 1, -2)]:
        f = {m: (Fr(1), Fr(0))}; hf = H(f)
        for i, j, k in eps:
            assert red(add(A(i, A(j, f)), A(j, A(i, f)), (-1, 0))) == red(sc(L(k, hf), (0, -2)))
            assert red(add(L(i, A(j, f)), A(j, L(i, f)), (-1, 0))) == red(sc(A(k, f), (0, 1)))
            assert H(A(i, f)) == A(i, hf)
        a2, la, l2 = {}, {}, {}
        for i in range(3): a2 = add(a2, A(i, A(i, f))); la = add(la, L(i, A(i, f))); l2 = add(l2, L(i, L(i, hf)))
        assert red(la) == {} and red(a2) == red(add(add(sc(l2, (2, 0)), sc(hf, (2, 0))), f)); n += 1
    done("AM-03", f"[A,A]=-2iHL, [L,A]=iA, [H,A]=0, L.A=0, A^2=2H(L^2+1)+1 于 {n} 个测试函数精确成立")
am03()

# ---------- AM-02：nu 非整数的平方可积点态解
def am02():
    for nu in (.5, .75):
        k = 1/mp.mpf(nu); a = 1-mp.mpf(nu)
        u = lambda r: r*mp.exp(-k*r)*mp.hyperu(a, 2, 2*k*r)
        for r in (.3, 1, 2.5):
            assert abs(mp.diff(u, r, 2) - (-2/mp.mpf(r)+k*k)*u(r)) < 1e-9*(1+abs(u(r)))
            w = mp.quad(lambda t: mp.exp(-2*k*r*t)*t**(-nu)*(1+t)**nu, [0, 1, mp.inf])/mp.gamma(a)
            assert abs(w-mp.hyperu(a, 2, 2*k*r)) < 1e-7
        assert abs(u(mp.mpf(10)**-12) - 1/(mp.gamma(a)*2*k)) < 1e-8 and mp.isfinite(mp.quad(lambda r: u(r)**2, [0, 1, 40]))
    done("AM-02", "l=0, nu=1/2,3/4：u''=(k^2-2/r)u，平方可积，u(0+)=1/(2k Gamma(1-nu))≠0")
am02()

# ---------- AM-05
def am05():
    x, y, z = X = sp.symbols('x y z'); r2 = x*x+y*y+z*z
    lap = lambda f: sum(sp.diff(f, v, 2) for v in X)
    for l in range(1, 5):
        for P in (sp.expand((x+sp.I*y)**l), sp.expand((x+sp.I*y)**(l-1)*z)):
            assert sp.expand(lap(P)) == 0
            for v in X:
                assert sp.expand(lap(v*P-r2*sp.diff(P, v)/(2*l+1))) == 0 and sp.expand(lap(sp.diff(P, v))) == 0
        w = (x+sp.I*y)**l; assert sp.expand(sp.diff(w, x)-sp.I*sp.diff(w, y)-2*l*(x+sp.I*y)**(l-1)) == 0
    done("AM-05", "x_i P = h_{l+1} + r^2 d_iP/(2l+1)，两分量均调和、非零")
am05()

# ---------- AM-22
def am22():
    K = lambda b, t: (-t*t/2 if b == 0 else 1j/b*(t-(np.exp(-1j*b*t)-1)/(-1j*b)))
    # 直接在八维空间解相互作用绘景二阶项（E=(0,1), w=w'=1, D=D'=sx, i=f=0）
    e = [0., 1.]; st = [(n, a, b) for n in range(2) for a in (0, 1) for b in (0, 1)]
    En = np.array([e[n]+a+b for n, a, b in st]); sx = [[0, 1], [1, 0]]
    V = np.array([[sx[s[0]][t[0]]*((s[1] != t[1] and s[2] == t[2])+(s[2] != t[2] and s[1] == t[1])) for t in st] for s in st], float)
    fi, ii = st.index((0, 0, 1)), st.index((0, 1, 0))
    for T in (3., 8.):
        s = np.linspace(0, T, 40001); ds = s[1]-s[0]; tot = 0
        for r in range(8):
            c = V[fi, r]*V[r, ii]
            if c == 0: continue
            g = En[r]-En[ii]; inner = -1j*np.exp(1j*g*s); I = np.concatenate([[0], np.cumsum((inner[1:]+inner[:-1])/2)*ds])
            h = -1j*np.exp(-1j*g*s)*I; tot += c*((h[1:]+h[:-1])/2).sum()*ds
        assert abs(tot-(K(0, T)+K(2, T))) < 1e-6
    assert abs((K(0, 1e5)+K(2, 1e5))/1e10+.5) < 1e-4
    done("AM-22", "共振两能级：振幅 = -t^2/2 + 有界*t，除以 t 发散")
am22()

# ---------- AM-59 / AM-47
def am59():
    g = sp.symbols('g'); u = [1, -1]; w = [[0, 1], [1, 0]]
    for i in range(2): assert zero(-sum(w[i][j]*u[j] for j in range(2)) + g*u[i]**3 - (1+g)*u[i])
    w = [[0, 1, -1], [1, 0, 1], [-1, 1, 0]]; u = [0, 1, 1]; V = [0, 1, 1]   # 允许负跃迁
    for i in range(3): assert zero(V[i]*u[i]-sum(w[i][j]*u[j] for j in range(3))+g*u[i]**3-g*u[i])
    done("AM-59", "变号见证 mu=1+g；负跃迁见证 u=(0,1,1)")
am59()
def am47():
    x, s, g = sp.symbols('x s g', real=True); sp_ = sp.symbols('s', positive=True)
    u = sp.exp(-x**2/2); v = sp.sqrt(sp_)*sp.exp(-sp_**2*x**2/2)
    k = sp.integrate(sp.simplify((sp.diff(v, x)+x*v)**2), (x, -sp.oo, sp.oo))
    p = sp.integrate(sp.expand((v**2-u**2)**2), (x, -sp.oo, sp.oo))
    assert sp.simplify(k-sp.sqrt(sp.pi)*(1-sp_**2)**2/(2*sp_**2)) == 0
    assert abs(sp.N((p-sp.sqrt(sp.pi)*((sp_+1)/sp.sqrt(2)-2*sp_/sp.sqrt(1+sp_**2))).subs(sp_, 4))) < 1e-12
    thr = sp.N((2*k/p).subs(sp_, 4)); print("   s=4 时能量差变负的阈值 |g| >", thr); assert 8.8 < thr < 8.83
    q = sp.sech(x); assert zero((-sp.diff(q, x, 2)-2*q**3+q).rewrite(sp.exp))
    done("AM-47", "g=-10 的窄高斯竞争者使 E<0；sech 平移见证")
am47()
need = "PP-01 PP-06 PP-09 PP-12 PP-15 PP-16 PP-18 NP-02 NP-11 NP-15 NP-04 AM-03 AM-02 AM-05 AM-22 AM-59 AM-47 NP-06/AM-53".split()
assert sorted(need) == sorted(OK); print("全部通过", len(OK), "组")
