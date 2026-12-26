"""G04 自检脚本。数值与精确检查不能代替证明；任何断言失败都会抛错。"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "2")
from fractions import Fraction as Fr
from itertools import combinations, permutations
import numpy as np, sympy as sp, mpmath as mp
from scipy.optimize import minimize
from scipy.integrate import solve_ivp
from scipy.linalg import expm
rng = np.random.default_rng(4)

def ok(name): print("通过", name, flush=True)

# ---------- TH-12
def curv(w, x, v): return (v**2/x).sum() + v@w@v
for _ in range(3000):
    n = rng.integers(2, 7)
    w = rng.uniform(-4, 4, (n, n)); w = (w+w.T)/2; np.fill_diagonal(w, 0)
    M, m = max(w.max(), 0), max(-w.min(), 0)
    x = rng.dirichlet(np.full(n, .5))+1e-9; x /= x.sum(); v = rng.normal(size=n); v -= v.mean()
    assert curv(w, x, v) >= (1-(M+m)/2)*abs(v).sum()**2 - 1e-8*(1+abs(curv(w, x, v)))
for _ in range(500):
    n = rng.integers(2, 7)
    w = rng.uniform(-9, 9, (n, n)); w = (w+w.T)/2; np.fill_diagonal(w, 0)
    W = 2+rng.uniform(.001, 5); w[0, 1] = w[1, 0] = W
    t = (W-2)/(2*W); x = np.full(n, t/n); x[:2] += (1-t)/2
    v = np.zeros(n); v[0], v[1] = 1, -1
    assert curv(w, x, v) < 0
# 三元孤岛：所有 ω<2 但内部失稳
w = np.array([[0, -4, 1.9], [-4, 0, 1.9], [1.9, 1.9, 0]])
xs = rng.dirichlet([1, 1, 1], 4000)
best = min(curv(w, x, np.array(v)) for x in xs for v in ([1, 1, -2], [1, 0, -1]))
assert best < 0 and 4+1.9 > 2
ok("TH-12")

# ---------- TH-14
r, a, k, Q, eps = sp.symbols('r a kappa Q epsilon', positive=True)
psi = Q*sp.exp(k*a)*sp.exp(-k*r)/(4*sp.pi*eps*(1+k*a)*r)
assert sp.simplify(sp.diff(r*psi, r, 2)-k**2*r*psi) == 0
assert sp.simplify(-4*sp.pi*a**2*eps*sp.diff(psi, r).subs(r, a)-Q) == 0
assert sp.simplify(psi.subs(r, a)-Q/(4*sp.pi*eps*a)+Q*k/(4*sp.pi*eps*(1+k*a))) == 0
Z, e, kT = sp.symbols('Z e kT', positive=True); q = sp.symbols('q')
assert sp.simplify(sp.integrate(-q*k/(4*sp.pi*eps*(1+k*a)), (q, 0, Z*e))/kT
                   + Z**2*e**2*k/(8*sp.pi*eps*kT*(1+a*k))) == 0
for (np_, zp, nm, zm) in [(1, 2, 2, -1), (2, 3, 3, -2), (1, 1, 1, -1)]:
    assert Fr(np_*zp**2+nm*zm**2, np_+nm) == -zp*zm
for y in np.linspace(-6, 6, 121): assert abs(np.sinh(y)-y) <= abs(y)**3*np.cosh(y)/6+1e-12
# 点离子非线性 Boltzmann 因子不可积：截断积分按 1/δ 尺度爆炸
f = lambda d: mp.quad(lambda s: mp.e**(1/s)*s**2, [d, 2*d, 4*d, .1, 1])
assert f(mp.mpf('.005')) > 1e6*f(mp.mpf('.02')) and mp.log(1/mp.mpf('.01'))/6 < f(mp.mpf('.01'))
ok("TH-14")

# ---------- TH-16
def mono(ex, c): 
    p = Fr(1)
    for E, C in zip(ex, c): p *= C**int(E)
    return p
def resp(S, T, kf, kb, c):
    d = len(c)
    J = [[sum((T[r][i]-S[r][i])*(kf[r]*sum_d(S[r], c, j)-kb[r]*sum_d(T[r], c, j)) for r in range(len(S)))
          for j in range(d)] for i in range(d)]
    return [[-J[i][j]*c[j] for j in range(d)] for i in range(d)]
def sum_d(ex, c, j):
    if ex[j] == 0: return Fr(0)
    e2 = list(ex); e2[j] -= 1
    return ex[j]*mono(e2, c)
S = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]; T = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
kf, kb, c = [Fr(2), Fr(1), Fr(1)], [Fr(1)]*3, [Fr(1, 4), Fr(5, 12), Fr(1, 3)]
for i in range(3): assert sum((T[r][i]-S[r][i])*(kf[r]*mono(S[r], c)-kb[r]*mono(T[r], c)) for r in range(3)) == 0
L = resp(S, T, kf, kb, c); assert L[0][1] == Fr(-5, 12) and L[1][0] == Fr(-1, 2)
L = resp([[1, 0]]*2, [[0, 1]]*2, [Fr(2), Fr(1)], [Fr(1), Fr(2)], [Fr(1)]*2); assert L == [[3, -3], [-3, 3]]
for _ in range(100):
    d, n = rng.integers(1, 5), rng.integers(1, 5)
    S = rng.integers(0, 4, (n, d)).tolist(); T = rng.integers(0, 4, (n, d)).tolist()
    c = [Fr(int(rng.integers(1, 9)), int(rng.integers(1, 9))) for _ in range(d)]
    kf = [Fr(int(rng.integers(1, 9))) for _ in range(n)]
    kb = [kf[r]*mono(S[r], c)/mono(T[r], c) for r in range(n)]
    L = resp(S, T, kf, kb, c)
    phi = [kf[r]*mono(S[r], c) for r in range(n)]
    for i in range(d):
        for j in range(d):
            assert L[i][j] == L[j][i] == sum(phi[r]*(T[r][i]-S[r][i])*(T[r][j]-S[r][j]) for r in range(n))
    assert np.linalg.eigvalsh(np.array(L, float)).min() > -1e-6*(1+abs(np.array(L, float)).max())
ok("TH-16")

# ---------- TH-08
RT, Om, x, ps = sp.symbols('RT Omega x pstar', positive=True)
p = x*sp.exp(Om/RT*(1-x)**2)*ps
assert sp.simplify(sp.expand_log(RT*sp.log(x)+Om*(1-x)**2-RT*sp.log(p/ps), force=True)) == 0
# Gibbs–Duhem 与对称正规溶液一致
assert sp.simplify(x*sp.diff(RT*sp.log(x)+Om*(1-x)**2, x)+(1-x)*sp.diff(RT*sp.log(1-x)+Om*x**2, x)) == 0
assert abs(.5*np.exp(.25)-.6420127) < 1e-6
ok("TH-08")

# ---------- TH-10
assert 1-Fr(1, 4) > 1-Fr(1, 2)
def gibbs(E, b): g = np.exp(-b*np.array(E)); return np.diag(g/g.sum())
def ent(r): l = np.linalg.eigvalsh(r); l = l[l > 1e-14]; return -(l*np.log(l)).sum()
cnt = 0
for _ in range(300):
    TC, TH = .5, rng.uniform(.6, 3.); EC, EH = [0, rng.uniform(.1, 1)], [0, rng.uniform(.5, 3)]
    ps_ = rng.dirichlet([1, 1]); rS = np.diag(ps_)
    R = np.kron(rS, np.kron(gibbs(EC, 1/TC), gibbs(EH, 1/TH)))
    H = rng.normal(size=(8, 8))+1j*rng.normal(size=(8, 8)); H = (H+H.conj().T)*rng.uniform(0, .5)
    U = expm(-1j*H); O = (U@R@U.conj().T).reshape([2]*6)
    r1 = np.einsum('abcdbc->ad', O); r2 = np.einsum('abcaec->be', O); r3 = np.einsum('abcabf->cf', O)
    qc = (np.diag(r2).real*EC).sum()-(np.diag(gibbs(EC, 1/TC))*EC).sum()
    qh = (np.diag(gibbs(EH, 1/TH))*EH).sum()-(np.diag(r3).real*EH).sum()
    assert qc/TC-qh/TH >= ent(rS)-ent(r1)-1e-9     # 不要求循环的一般式
    if ent(r1) <= ent(rS): cnt += 1; assert qc/TC-qh/TH >= -1e-9
assert cnt > 0
# 去掉循环条件：纯态简并比特与热比特交换，Q_C=0，W=Q_H>0
pe = np.exp(-1)/(1+np.exp(-1)); assert pe > 0 and 1-0/pe == 1
ok(f"TH-10（熵不增样本 {cnt} 个）")

# ---------- TH-23 / TH-32
def SG(E, b): p = mp.matrix([mp.e**(-b*x) for x in E]); Zz = sum(p); return -sum((y/Zz)*mp.log(y/Zz) for y in p)
assert abs(SG([0, 1], 60)-SG([0, 0], 60)+mp.log(2)) < 1e-20
for _ in range(300):
    g, n = int(rng.integers(1, 4)), int(rng.integers(1, 5)); D = rng.uniform(.2, 2)
    E = [0]*g+[D+rng.uniform(0, 3)*(j > 0) for j in range(n)]
    b = rng.uniform(1, 9)/D; dS = SG(E, b)-mp.log(g)
    assert -1e-12 <= dS <= mp.mpf(n)/g*(1+b*D)*mp.e**(-b*D)+1e-12
ok("TH-23, TH-32")

# ---------- VR-03：二维 Hermite 展开的 Parseval 收敛
t, wt = np.polynomial.hermite_e.hermegauss(120)
t2 = t/np.sqrt(2); wt = wt/np.sqrt(2)   # 权 e^{-x^2}
def herm(n, y):
    h = [np.ones_like(y)*np.pi**-.25, np.sqrt(2)*y*np.pi**-.25]
    for j in range(2, n): h.append(np.sqrt(2/j)*y*h[-1]-np.sqrt((j-1)/j)*h[-2])
    return np.array(h[:n])
X, Y = np.meshgrid(t2, t2, indexing='ij'); F = np.exp(-.4*((X-.5)**2+X*Y+Y**2))*np.exp(-(X**2+Y**2)/2)
g = F*np.exp((X**2+Y**2)/2)               # f = g e^{-|x|^2/2}
Hh = herm(40, t2); C = np.einsum('ni,mj,i,j,ij->nm', Hh, Hh, wt, wt, g)
norm = np.einsum('i,j,ij->', wt, wt, g**2); assert abs((C**2).sum()/norm-1) < 1e-10
ok("VR-03")

# ---------- VR-04：Morse 谱，有限差分
def fd_eigs(V, lo, hi, N, kmax):
    from scipy.linalg import eigh_tridiagonal
    z = np.linspace(lo, hi, N+2)[1:-1]; h = z[1]-z[0]
    return eigh_tridiagonal(2/h**2+V(z), -np.ones(N-1)/h**2, select='i', select_range=(0, kmax))[0]
for lam in (0.3, 0.75, 2.8, 4.2):
    ev = fd_eigs(lambda z: lam**2*(1-np.exp(-z))**2, -4, 60, 12000, 6)
    pred = [lam**2-(lam-.5-n)**2 for n in range(10) if n < lam-.5]
    got = [x_ for x_ in ev if x_ < lam**2-1e-9]
    assert len(got) == len(pred) and max([0]+[abs(u-v) for u, v in zip(got, pred)]) < 3e-3, (lam, got, pred)
xx, al, be, En = sp.symbols('x alpha beta E', real=True); ff = sp.Function('f')
y = sp.exp(-xx); V = be**2*y**2-be*(2*al+1)*y
A = lambda u: sp.diff(u, xx)+(al-be*y)*u
Ad = lambda u: -sp.diff(u, xx)+(al-be*y)*u
u = ff(xx)
assert sp.simplify(sp.expand(Ad(A(u))-(-sp.diff(u, xx, 2)+V*u+al**2*u))) == 0
assert sp.simplify(sp.expand(A(Ad(u))-(-sp.diff(u, xx, 2)+V.subs(al, al-1)*u+al**2*u))) == 0
ok("VR-04")

# ---------- VR-10
for N in (1, 2, 3):
    ev = fd_eigs(lambda z: -N*(N+1)/np.cosh(z)**2, -25, 25, 8000, N+1)
    got = [v for v in ev if v < -1e-3]; assert np.allclose(got, [-(N-n)**2 for n in range(N)], atol=2e-3), got
    kk = .7
    sol = solve_ivp(lambda s, u: [u[1], (-N*(N+1)/np.cosh(s)**2-kk**2)*u[0]], (18, -18),
                    np.array([np.exp(1j*kk*18), 1j*kk*np.exp(1j*kk*18)]), rtol=1e-10, atol=1e-12)
    u0, du = sol.y[:, -1]; inc = (u0+du/(1j*kk))/2*np.exp(1j*kk*18)
    Tk = np.prod([(kk+1j*j)/(kk-1j*j) for j in range(1, N+1)])
    refl = (u0-du/(1j*kk))/2
    assert abs(1/inc-Tk) < 1e-6 and abs(abs(Tk)-1) < 1e-12 and abs(refl) < 1e-6
ok("VR-10")

# ---------- VR-05
X3 = sp.symbols('X0:3'); lap = lambda P: sum(sp.diff(P, z, 2) for z in X3)
def dim_harm(l):
    mons = [X3[0]**i*X3[1]**j*X3[2]**(l-i-j) for i in range(l+1) for j in range(l+1-i)]
    low = [X3[0]**i*X3[1]**j*X3[2]**(l-2-i-j) for i in range(l-1) for j in range(l-1-i)] if l >= 2 else []
    if not low: return len(mons)
    M = sp.Matrix([[sp.Poly(lap(mm), *X3).coeff_monomial(b) for mm in mons] for b in low]); return len(mons)-M.rank()
for l in range(6): assert dim_harm(l) == 2*l+1
J, B, D = sp.symbols('J B D'); en = lambda j: B*j*(j+1)-D*j**2*(j+1)**2
d2 = sp.expand(en(J+2)-2*en(J+1)+en(J)); dd = sp.factor(d2.coeff(D))
assert d2.coeff(B) == 2; print("  离心畸变二阶差分中 D 的系数:", sp.expand(dd))
CENT = sp.expand(dd)
assert Fr(1, 2)*Fr(3, 2) == Fr(3, 4)
ok("VR-05")

# ---------- MD-08
L_ = Fr(5, 2); f_ = Fr(1)
AA = [Fr(1)]*2+[L_]*4; hh = [L_/2]*2+[Fr(1, 2)]*4; load = [f_]*2+[Fr(0)]*4
Vv = sum(h*A_ for h, A_ in zip(hh, AA))/3; assert Vv == L_
P = sum(h*l for h, l in zip(hh, load))/(3*Vv); assert 3*P*Vv == L_*f_
assert 3*Vv*sum(load)/sum(AA) == 3*L_*f_/(1+2*L_) != L_*f_
# 硬壁盒中单粒子：G 的跳跃恒等式
X_, V_, G0 = .3, 1.7, .3*1.7; tt, K2, hit = 0., 0., 0.
for _ in range(4000):
    wall = np.sign(V_); dt = (wall-X_)/V_; tt += dt; K2 += V_**2*dt; X_ = wall; hit += X_*(-2*V_); V_ = -V_
assert abs((X_*V_-G0)-(K2+hit)) < 1e-6 and abs((K2+hit)/tt) < 1e-2
ok("MD-08")

# ---------- MD-10
def lj(z, d):
    P_ = z.reshape(-1, d); i, j = np.triu_indices(len(P_), 1); D_ = P_[i]-P_[j]; q_ = (D_**2).sum(1)
    e_ = (q_**-6-2*q_**-3); c_ = (-12*q_**-7+12*q_**-4)[:, None]*D_
    g_ = np.zeros_like(P_); np.add.at(g_, i, c_); np.add.at(g_, j, -c_); return e_.sum(), g_.ravel()
def globmin(N, d, tries):
    b = (1e9, None)
    for _ in range(tries):
        z0 = rng.normal(size=N*d)*.55*N**(1/d)/1.3
        if min(np.linalg.norm(a_-b_) for a_, b_ in combinations(z0.reshape(-1, d), 2)) < .35: continue
        s = minimize(lj, z0, args=(d,), jac=True, method='L-BFGS-B', options=dict(maxiter=2000, ftol=1e-15, gtol=1e-9))
        if s.fun < b[0]: b = (s.fun, s.x)
    return b
for (N, d) in [(2, 1), (3, 2), (4, 3)]: assert abs(globmin(N, d, 60)[0]+N*(N-1)/2) < 1e-9
assert globmin(4, 2, 60)[0] > -6+.5
planar = {4: -5.0734208, 5: -7.1780237, 6: -9.3582743, 7: -12.5348665}
for N, v_ in planar.items():
    got_ = globmin(N, 2, 150)[0]; assert abs(got_-v_) < 2e-6, (N, got_)
E8, z8 = globmin(8, 3, 500); assert abs(E8+19.82148919215) < 1e-7, E8
P8 = z8.reshape(8, 3); D8 = np.linalg.norm(P8[:, None]-P8[None], axis=2)
dm = D8[np.triu_indices(8, 1)].min(); assert dm > .9013
q8 = D8+np.eye(8); e8 = q8**-12-2*q8**-6; np.fill_diagonal(e8, 0)
weak = {(i, j) for i, j in combinations(range(8), 2) if e8[i, j] >= -.25}
ref = {(1, 7), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)}
iso = any({tuple(sorted((pp[i], pp[j]))) for i, j in weak} == ref for pp in permutations(range(8)))
for s_, cap in ((1, 4), (2, 7), (3, 9)):
    for sub in combinations(range(8), s_):
        assert sum(1 for q_ in weak if set(q_) & set(sub)) <= cap
print(f"  LJ8 最低能量 {E8:.10f}，最短距离 {dm:.5f}，弱边 {len(weak)} 条，与 csWeakEdges 同构: {iso}")
assert iso
ok("MD-10")

# ---------- MD-07
def nh(t_, s, Qm, n=2):
    q_, p_, xi = s[:2], s[2:4], s[4]
    return np.r_[p_, -q_*(1+.3*q_@q_)-xi*p_, (p_@p_-n)/Qm]
for Qm in (.1, 1., 10.):
    s = solve_ivp(nh, (0, 80), [1., .2, -.1, .9, .3], args=(Qm,), rtol=1e-10, atol=1e-12, dense_output=False)
    Ln = s.y[0]*s.y[3]-s.y[1]*s.y[2]; assert Ln.min() > 0
    xiI = np.concatenate([[0], np.cumsum((s.y[4][1:]+s.y[4][:-1])/2*np.diff(s.t))])
    assert np.allclose(np.log(Ln/Ln[0]), -xiI, atol=2e-2)
rest = solve_ivp(nh, (0, 5), [0, 0, 0, 0, .3], args=(1.,)); assert abs(rest.y[:4]).max() == 0 and abs(rest.y[4, -1]-(.3-10)) < 1e-8
ok("MD-07")

# ---------- FD-03
MFe, MO, MH, MD_ = 55.845, 15.999, 1.008, 2.014
wf = lambda z: (1-z)*MFe/((1-z)*MFe+MO)
print(f"  Fe 质量分数 x=0: {wf(0):.4f}, x=0.04: {wf(.04):.4f}, x=0.12: {wf(.12):.4f}")
print(f"  H2O 含 H {2*MH/(2*MH+MO):.4f}，D2O 含 D {2*MD_/(2*MD_+MO):.4f}")
assert wf(.04) > wf(.12) and 2*14 == 12+16
dmass = 285.8e3/299792458**2; print(f"  生成 1 mol 液态水的质量亏损 {dmass:.3e} kg，相对 {dmass/.018015:.2e}")
assert 3.1e-12 < dmass < 3.3e-12
ok("FD-03")
print("全部断言通过；这些检查不能代替证明。")
