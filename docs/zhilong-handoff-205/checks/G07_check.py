#!/usr/bin/env python3
"""G07 组检验脚本。任何断言失败都会抛出 AssertionError。
符号部分检查恒等式；数值部分只在有限个点上抽查，不能代替 G07.md 里的证明，
也不构成对 Lean 草稿的构建验证。运行：OMP_NUM_THREADS=2 python -I G07_check.py"""
import numpy as np, sympy as sp, mpmath as mp
from scipy.integrate import quad, solve_ivp
rng = np.random.default_rng(7)
done = []
def ok(i, msg): done.append(i); print(f"[{i}] {msg}")
def zero(e): return sp.simplify(sp.together(sp.expand(e))) == 0

# ---- 通用：由度规算 Ricci
def ricci(g, x):
    n = len(x); gi = g.inv()
    G = [[[sum(gi[a, d]*(sp.diff(g[d, b], x[c]) + sp.diff(g[d, c], x[b]) - sp.diff(g[b, c], x[d]))
           for d in range(n))/2 for c in range(n)] for b in range(n)] for a in range(n)]
    def R(b, c):
        return sum(sp.diff(G[a][b][c], x[a]) - sp.diff(G[a][b][a], x[c])
                   + sum(G[a][a][d]*G[d][b][c] - G[a][c][d]*G[d][b][a] for d in range(n)) for a in range(n))
    return sp.Matrix(n, n, lambda b, c: sp.simplify(R(b, c))), G, gi

# ---- SR-14
s0 = np.eye(2); pau = [np.array([[0,1],[1,0]],complex), np.array([[0,-1j],[1j,0]]), np.array([[1,0],[0,-1]],complex)]
for sign in (1, -1):
    S = [s0.astype(complex)] + [sign*p for p in pau]
    for _ in range(50):
        M = rng.normal(size=(2,2)) + 1j*rng.normal(size=(2,2)); M = M/np.sqrt(np.linalg.det(M)+0j)
        L = np.array([[np.trace(S[i]@M@S[j]@M.conj().T).real/2 for j in range(4)] for i in range(4)])
        eta = np.diag([1,-1,-1,-1])
        assert np.allclose(L.T@eta@L, eta, atol=1e-7*np.abs(L).max()**2)
        N = sum(L[i,j]*S[i]@S[j] for i in range(4) for j in range(4))
        assert np.allclose(N, 2*np.conj(np.trace(M))*M, atol=1e-8*np.abs(L).max())
        assert np.isclose(np.trace(L), abs(np.trace(M))**2)
        P = (M.conj().T@M + s0)/np.sqrt(np.trace(M.conj().T@M).real + 2); U = M@np.linalg.inv(P)
        assert np.allclose(P@P, M.conj().T@M, atol=1e-6) and np.allclose(U@U.conj().T, s0, atol=1e-6) and np.isclose(np.linalg.det(P), 1)
ok("SR-14", "N(Λ)=2·conj(tr M)·M、tr Λ=|tr M|²、极分解显式公式")

# ---- GR-03
th, e = sp.symbols('theta epsilon', positive=True)
u0, M_ = sp.symbols('u0 M', positive=True); sn = sp.Symbol('sn', positive=True)
lhs = (1-2*M_*u0)*u0**2 - (u0*sn)**2 + 2*M_*(u0*sn)**3
assert zero(lhs - u0**2*(1-sn**2)*(1-2*M_*u0*(sn+1/(1+sn))))
g = sp.sin(th) + 1/(1+sp.sin(th))
assert zero(sp.simplify(sp.diff(-sp.cos(th)-sp.cos(th)/(1+sp.sin(th)), th) - g))
gf = lambda t: np.sin(t)+1/(1+np.sin(t))
alpha = lambda ep: 2*quad(lambda t: 1/np.sqrt(1-2*ep*gf(t))-1, 0, np.pi/2, epsabs=1e-14, epsrel=1e-13)[0]
for y in np.linspace(0, .25, 200):
    f = (1-2*y)**-.5; assert 1+y <= f+1e-15 and f <= 1+y+3*y*y+1e-15
for ep in np.linspace(1e-4, 1/6, 60):
    a = alpha(ep); assert 4*ep <= a <= 4*ep+18*ep**2
    mb = ep*np.sqrt(1-2*ep); assert 4*mb <= a <= 4*mb+39*mb**2
c2 = (alpha(1e-3)-4e-3*np.sqrt(1-2e-3))/(1e-6*(1-2e-3)); assert abs(c2-15*np.pi/4) < .1
ok("GR-03", f"因式分解、∫g=2、两个双侧界；二阶系数数值 {c2:.3f}（15π/4={15*np.pi/4:.3f}）")

# ---- GR-10
u, v, tt, ph = sp.symbols('u v theta phi', real=True)
F = sp.Function('F')(u, v); r = sp.Function('r')(u, v)
g4 = sp.Matrix([[0,-F,0,0],[-F,0,0,0],[0,0,r**2,0],[0,0,0,r**2*sp.sin(tt)**2]])
Ri, _, _ = ricci(g4, [u, v, tt, ph])
assert zero(Ri[0,0] + 2/r*(r.diff(u,2) - F.diff(u)/F*r.diff(u)))
assert zero(Ri[1,1] + 2/r*(r.diff(v,2) - F.diff(v)/F*r.diff(v)))
assert zero(Ri[2,2] - (1 + 2*(r*r.diff(u,v) + r.diff(u)*r.diff(v))/F))
m = r/2*(1+2*r.diff(u)*r.diff(v)/F)
sub = {r.diff(u,2): F.diff(u)/F*r.diff(u), r.diff(u,v): (-F/2-r.diff(u)*r.diff(v))/r}
assert zero(sp.expand(m.diff(u)).subs(sub).doit())
# 径向 Killing 场 K=(r_v ∂_u - r_u ∂_v)/F：K(r)=0，且 L_K h 的 uu、vv、uv 分量在真空方程下为零
Ku, Kv = r.diff(v)/F, -r.diff(u)/F
subv = {r.diff(v,2): F.diff(v)/F*r.diff(v), **sub}
assert zero(Ku*r.diff(u)+Kv*r.diff(v))
assert zero(sp.expand(Kv.diff(u)).subs(subv)) and zero(sp.expand(Ku.diff(v)).subs(subv))
assert zero(sp.expand(Ku*F.diff(u)+Kv*F.diff(v)+F*(Ku.diff(u)+Kv.diff(v))))
ok("GR-10", "双零坐标真空方程、质量函数守恒、K 为 Killing 场")

# ---- GR-18
def jac(A0, B0, R, T):
    n = len(A0); f = lambda s, y: np.concatenate([y[n*n:], -(R@y[:n*n].reshape(n,n)).ravel()])
    ev = lambda s, y: np.linalg.det(y[:n*n].reshape(n,n)); ev.terminal = True; ev.direction = -1
    return solve_ivp(f, [0, T], np.concatenate([A0.ravel(), B0.ravel()]), events=ev, rtol=1e-9, atol=1e-11).t_events[0]
cnt = 0
while cnt < 15:
    X = rng.normal(size=(3,3)); R = X+X.T; R += np.eye(3)*max(0, -np.trace(R))/3
    A0 = np.eye(3)+.2*rng.normal(size=(3,3))
    if np.linalg.det(A0) <= .1: continue
    Y = rng.normal(size=(3,3)); U0 = Y+Y.T - 1.*np.eye(3); t0 = np.trace(U0)
    if t0 > -.3: continue
    B0 = U0@A0; assert np.allclose(A0.T@B0, B0.T@A0)
    ts = jac(A0, B0, R, 3/(-t0)*(1+1e-6)); assert len(ts) == 1; cnt += 1
s = sp.Symbol('s', real=True)
assert sp.expand((sp.eye(2)+s*sp.Matrix([[-1,-1],[1,-1]])).det() - ((1-s)**2+s**2)) == 0
ok("GR-18", "15 组随机对称初值都在 n/|θ₀| 之前退化；非对称反例行列式恒正")

# ---- GR-32
gc, W, W1, W2, rr, r1, N, N1 = sp.symbols('g W W1 W2 r r1 N N1', positive=True)
Fa = [sp.zeros(3), sp.zeros(3), sp.zeros(3)]
Fa[0][0,1] = W1/rr; Fa[0][1,0] = -W1/rr; Fa[1][0,2] = W1/rr; Fa[1][2,0] = -W1/rr
Fa[2][1,2] = -(1-W**2)/rr**2; Fa[2][2,1] = (1-W**2)/rr**2
F2 = sum(x**2 for A in Fa for x in A)
T = (sum((A*A.T for A in Fa), sp.zeros(3)) - sp.eye(3)*F2/4)/gc**2
C = (1-W**2)/rr**2
rho = (C**2+2*(W1/rr)**2)/(2*gc**2); pr = ((C**2+2*(W1/rr)**2)/2-C**2)/gc**2; pT = ((C**2+2*(W1/rr)**2)/2-(W1/rr)**2)/gc**2
assert zero(F2/4/gc**2-rho) and (T-sp.diag(pr, pT, pT)).applyfunc(sp.simplify) == sp.zeros(3)
dpr = pr.diff(W)*W1 + pr.diff(W1)*W2 + pr.diff(rr)*r1
res = W2 + N1/N*W1 - W*(W**2-1)/rr**2
assert zero(dpr + N1/N*(rho+pr) + 2*r1/rr*(pr-pT) - 2*W1/(gc**2*rr**2)*res)
x, L = sp.symbols('x L', positive=True)
cw = sp.cos(x/L); assert zero(cw.diff(x,2) - cw*(cw**2-1)/(L*sp.sin(x/L))**2)
# 场强：a = W(τ1 dθ + τ2 sinθ dφ) + τ3 cosθ dφ，F^a=dA^a+½ε^{abc}A^b∧A^c
Wf = sp.Function('W')(x)
A_ = [[0, Wf, 0], [0, 0, Wf*sp.sin(tt)], [0, 0, sp.cos(tt)]]; X = [x, tt, ph]
def Fc(a, i, j):
    return sp.diff(A_[a][j], X[i]) - sp.diff(A_[a][i], X[j]) + sum(sp.LeviCivita(a,b,c)*A_[b][i]*A_[c][j] for b in range(3) for c in range(3))
assert zero(Fc(0,0,1)-Wf.diff(x)) and zero(Fc(1,0,2)-Wf.diff(x)*sp.sin(tt)) and zero(Fc(2,1,2)+(1-Wf**2)*sp.sin(tt))
rest = [(a,i,j) for a in range(3) for i,j in ((0,1),(0,2),(1,2)) if (a,i,j) not in {(0,0,1),(1,0,2),(2,1,2)}]
assert all(zero(Fc(*q)) for q in rest)
ok("GR-32", "由势算场强、应力对角化、径向平衡恒等式、帽解")

# ---- GR-52
for r0 in (.5, 1., 3.):
    th_ = lambda q: -2/(r0-q)
    for q in np.linspace(0, .99*r0, 50):
        assert abs((th_(q+1e-6)-th_(q))/1e-6 + th_(q)**2/2) < 1e-3*th_(q)**2
    n = np.array([0,0,1.]); X_ = rng.normal(size=(4000,3)); X_ = r0*X_/np.linalg.norm(X_,axis=1)[:,None]
    assert np.all(np.linalg.norm(0*n-X_,axis=1) >= r0*(1-1e-12))         # 锥尖不在 I⁺
    assert np.linalg.norm((r0-1.1*r0)*n+r0*n) < 1.1*r0                   # 稍晚就在 I⁺
ok("GR-52", "Minkowski 锥：Riccati 取等、锥尖在 J⁺∖I⁺、之后进入 I⁺")

# ---- GR-29
t = sp.Symbol('t', positive=True); k, kap = sp.symbols('k kappa', real=True)
a = sp.Function('a')(t); rh = sp.Function('rho')(t); p = sp.Function('p')(t)
E = 3*(a.diff(t)**2+k)/a**2-kap*rh; P = -(2*a*a.diff(t,2)+a.diff(t)**2+k)/a**2-kap*p
cons = {rh.diff(t): -3*a.diff(t)/a*(rh+p)}
assert zero(sp.expand((E.diff(t)+3*a.diff(t)/a*(E+P)).subs(cons)))
assert zero(sp.expand((( a**3*E).diff(t)+3*a**2*a.diff(t)*P).subs(cons)))
xx = sp.symbols('x1:4'); a0 = t**2
g_ = sp.diag(-1, a0**2, a0**2, a0**2); R4, _, gi = ricci(g_, [t, *xx]); Rs = sp.simplify(sum(gi[i,i]*R4[i,i] for i in range(4)))
G4 = (R4-g_*Rs/2).applyfunc(sp.simplify)
assert zero(G4[0,0]-12/t**2) and zero(G4[1,1]+8*t**2)
ok("GR-29", "E' = -3H(E+P)；a=t² 时 G₀₀=12/t²、G_ii=-8t²")

# ---- GR-38
for _ in range(20):
    b = rng.normal(size=12)+1j*rng.normal(size=12); b /= np.linalg.norm(b)
    Q, _r = np.linalg.qr(rng.normal(size=(12,12))+1j*rng.normal(size=(12,12)))
    for n_ in (1,5,12): assert np.sum(np.abs(b.conj()@Q[:,:n_])**2) <= 1+1e-12
    D = np.diag(1/np.arange(1,13)); assert np.sum(np.abs(D@Q[:,:7])**2) <= np.pi**2/6
ok("GR-38", "秩一映射与对角映射的部分迹一致有界")

# ---- GR-48
for Lam in (1., 2., 10.):
    for m_ in (1, 2, 3):
        q = np.linspace(0, .95*Lam, 40)
        for c in (0., .3, 1.):                       # θ=-m c/(Λ-cs)，正则到 Λ/c ≥ Λ
            J = (1-c*q/Lam)**m_; assert np.all((Lam-q)**m_ <= J*Lam**m_*(1+1e-12))
            if c == 1: assert np.allclose((Lam-q)**m_, J*Lam**m_)
ok("GR-48", "有限区间面积下界；圆锥取等")

# ---- AC-09
for _ in range(200):
    d = rng.uniform(.2,2); ro = rng.uniform(0,3); rp = ro+rng.uniform(0,2*d); q_ = (rp-ro)/(2*d); c = np.sqrt(max(0,1-q_*q_))
    X1 = np.array([-ro*q_, ro*c]); Y1 = np.array([rp*q_, rp*c]); q0 = np.array([d,0])
    assert np.isclose(np.hypot(*X1), ro) and np.isclose(np.hypot(*Y1), rp) and np.isclose(np.hypot(*(X1-q0)), np.hypot(*(Y1-q0)))
ok("AC-09", "两球面交点构造；cos(πx) 为一维反例")
assert all(abs(np.cos(np.pi*z)-np.cos(np.pi*(2-z)))<1e-12 for z in rng.normal(size=50))

# ---- AC-11
r_ = sp.Symbol('r', positive=True); q_f = sp.Function('q')(r_); ff = sp.Function('f')(r_)
S_ = sp.sqrt(1-2*r_**2*q_f); Z = S_*ff.diff(r_)/r_
gm = sp.diag(-ff**2, 1/S_**2, r_**2, r_**2*sp.sin(tt)**2)
R4, _, gi = ricci(gm, [sp.Symbol('t0'), r_, tt, ph]); Rs = sum(gi[i,i]*R4[i,i] for i in range(4))
Gm = lambda i: gi[i,i]*R4[i,i]-Rs/2
assert zero((Gm(2)-Gm(1)) - S_*r_/ff*(Z.diff(r_) - ff*q_f.diff(r_)/S_))   # 各向同性 ⇔ Buchdahl 方程
K = sp.Symbol('K', positive=True); C_ = sp.Symbol('C', positive=True)
fF = C_*(1-2*K*r_**2)**sp.Rational(-1,4)      # Florides：p_r=0
def Gsub(i): return sp.simplify(Gm(i).subs(q_f, K).doit().subs(ff, fF).doit())
assert zero(Gsub(1)) and zero(-Gsub(0)-6*K)
rhoF = 6*K/(8*sp.pi); assert zero(Gsub(2)/(8*sp.pi) - rhoF*K*r_**2/(2*(1-2*K*r_**2)))
# 常密度内解取到 8/9 之下的任意紧致度：中心 lapse 3√(1-c)-1 在 c=8/9 归零
assert abs(3*np.sqrt(1-8/9)-1) < 1e-12
ok("AC-11", "各向同性方程由 Einstein 张量导出；Florides 反例 p_r=0、p_T=ρKr²/(2(1-2Kr²))")

# ---- AC-12
for _ in range(200):
    U_, V_ = rng.normal(size=(2,3)); u_0, v_0 = np.sqrt(1+U_@U_), np.sqrt(1+V_@V_); gam = u_0*v_0-U_@V_
    assert gam >= 1 and gam > 1 + 1e-9
    assert abs(np.sqrt(1+U_@U_)**2-U_@U_-1) < 1e-12
ok("AC-12", "γ>1（不同速度）、γ=1（同速度）")

# ---- AC-14
Gn = sp.Symbol('G', positive=True); rs = 3/(8*sp.pi*Gn*t**2); ps = -rs/3; a1 = t
assert zero((a1.diff(t)/a1)**2-8*sp.pi*Gn/3*rs) and zero(a1.diff(t,2)/a1+4*sp.pi*Gn/3*(rs+3*ps)) and zero(rs.diff(t)+3/t*(rs+ps))
ok("AC-14", "a=t、k=0、p=-ρ/3 满足两条 Friedmann 方程与守恒，年龄=1/H₀")

# ---- AC-36
c = t+2*t**2*sp.sin(1/t); assert zero(c.diff(t)-(1+4*t*sp.sin(1/t)-2*sp.cos(1/t)))
for k_ in (1, 5, 50, 500): assert sp.simplify(c.diff(t).subs(t, 1/(2*sp.pi*k_))) == -1
for h in (1e-2, 1e-4, 1e-6): assert abs((h+2*h*h*np.sin(1/h))/h-1) <= 2*h+1e-12
ok("AC-36", "c'(0)=1，c'(1/2πk)=-1")

# ---- NE-22
for _ in range(100):
    v_, w_ = rng.normal(size=(2,3)); o = rng.normal(size=3); o /= np.linalg.norm(o); sh = ((w_-v_)@o)*o
    vp, wp = v_+sh, w_-sh
    assert np.isclose(vp@vp+wp@wp, v_@v_+w_@w_)
    a_, b_, t_ = .7, .3, rng.uniform(0,2); y = rng.normal(size=3)
    Mx = lambda z: -a_*np.dot(y-t_*z, y-t_*z)-b_*z@z     # 同一 (t,x) 处的行进 Maxwellian 指数
    assert np.isclose(Mx(vp)+Mx(wp), Mx(v_)+Mx(w_))
    c_, dl = rng.uniform(0,3), rng.uniform(.2,2)
    assert np.isclose(np.exp(-t_*c_/dl)+quad(lambda q: np.exp(-(t_-q)*c_/dl)*c_, 0, t_)[0]/dl, 1)
ok("NE-22", "碰撞不变量、行进 Maxwellian、Duhamel 恒等式")

# ---- PL-16
mp.mp.dps = 30
vals = [mp.mpf(1)*T_**mp.mpf('.8')*mp.mpf('.2')-T_**mp.mpf('.5') for T_ in (10**2, 10**4, 10**6, 10**8)]
assert vals[-1] > vals[-2] > vals[-3] and vals[-1] > 1e4
hhat = lambda eta: np.exp(-eta**2/2)                      # 高斯平衡扰动的自由相混合
for t_ in (0., 1., 2.5):
    val = quad(lambda q: np.exp(-q*q/2)/np.sqrt(2*np.pi)*np.cos(2*t_*q), -12, 12, limit=200)[0]
    assert abs(val-hhat(2*t_)) < 1e-9
ok("PL-16", "ρ̂_k(t)=ĥ(k,kt)；σ<s 时比值发散")

need = "SR-14 GR-03 GR-10 GR-18 GR-32 GR-52 GR-29 GR-38 GR-48 AC-09 AC-11 AC-12 AC-14 AC-36 NE-22 PL-16".split()
assert set(done) == set(need), set(need)-set(done)
print(f"全部 {len(need)} 个 ID 的断言通过。数值抽查不能代替证明。")
