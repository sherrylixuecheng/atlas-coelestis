"""G10 组检验脚本。断言失败即报错退出。
精确部分用 sympy / Fraction；其余为浮点核对。数值核对不代替证明。
运行: OMP_NUM_THREADS=2 python -I G10_check.py
"""
import itertools, math
from fractions import Fraction as Fr
import mpmath as mp
import numpy as np
import sympy as sp

rng = np.random.default_rng(10)
def ok(name): print("通过", name)
def close(a, b, tol=1e-9): assert abs(a - b) <= tol * max(1, abs(a), abs(b)), (a, b)

# ---------------- NE-11 / NE-31
def tri(C, n): return n * C(0) + 2 * sum((n - k) * C(k) for k in range(1, n))
for n in range(0, 40):
    assert tri(lambda k: 1, n) == n * n
    assert Fr(tri(lambda k: (-1) ** k, n)) == Fr(1 - (-1) ** n, 2)
    c = [Fr(int(x), 7) for x in rng.integers(-9, 9, 41)]
    S = lambda j: sum(c[1:j + 1])
    assert sum((n - k) * c[k] for k in range(1, n)) == sum(S(j) for j in range(n))
# 平稳序列: 循环移位给出的内积只依赖间隔 -> 范数恒等式
N = 64; x = rng.normal(size=N); v = np.array([np.roll(x, i) for i in range(20)])
C = [float(v[0] @ v[k]) for k in range(20)]
for n in range(20):
    close(np.sum(v[:n].sum(axis=0) ** 2) if n else 0.0, tri(lambda k: C[k], n))
# 非平稳: v0=u, 其余 0
assert 1 != tri(lambda k: 1 if k == 0 else 0, 3)
ok("NE-11 NE-31")

# ---------------- CP-10
for aT, aH, l, t, h in [(.5, .75, 1.7, -.3, .4), (.8, .9, .6, -2., -1.1), (1.2, 1.5, 2., .7, .2)]:
    f = lambda t, h: -abs(h) * abs(t) ** ((1 - aH) / aT)
    close(f(l ** aT * t, l ** aH * h), l * f(t, h))
    close(-(f(t, 1e-6) - f(t, 0)) / 1e-6, abs(t) ** ((1 - aH) / aT), 1e-8)
    close(f(t, 1e-6) - f(t, -1e-6), 0)
ok("CP-10")

# ---------------- CP-37
z = sp.I / 2
assert sp.Abs(1 - z / (2 * sp.I)) == sp.Rational(3, 4)
assert sp.Abs(1 + z / (2 * sp.I)) == sp.Rational(5, 4)
xr = sp.symbols('x', real=True)
assert sp.simplify((1 - xr / (2 * sp.I)) * (1 + xr / (2 * sp.I)) - (1 + xr ** 2 / 4)) == 0
e1 = [math.log(abs(1 - 0.5j / (2 * np.exp(s * 1j)))) for s in (1, -1)]
print("   目录见证 2e^{±i} 在 z=i/2 的两值:", e1)
assert abs(e1[0] - e1[1]) > .3
ok("CP-37")

# ---------------- CP-55
def err(n):  # lam=0, z=1: log Z_hard + (N/2) log N - (N/2 + (N/2) log 2pi)
    logZ = math.log(2) + n / 2 * math.log(math.pi) - math.lgamma(n / 2)
    return logZ + n / 2 * math.log(n) - n / 2 - n / 2 * math.log(2 * math.pi)
close(err(2), math.log(2) - 1)
for n in (4, 10, 100, 10 ** 4):
    k = n // 2
    close(err(n), math.log(2 * k) + k * math.log(k) - k - math.lgamma(k + 1), 1e-7)
    assert err(n) >= math.log(2 * math.sqrt(k) / math.e) - 1e-9
print("   E_N - 0.5 log(N/pi), N=10^4:", err(10 ** 4) - .5 * math.log(10 ** 4 / math.pi))
ok("CP-55")

# ---------------- CP-57
m = math.sqrt(2) - 1
for f, val in [(lambda x: 1 / (m + 1 - mp.cos(2 * mp.pi * x)), 1),
               (lambda x: mp.log(m + 1 - mp.cos(2 * mp.pi * x)), math.log((1 + math.sqrt(2)) / 2)),
               (lambda x: mp.log(1 - mp.cos(2 * mp.pi * x)) if x not in (0, 1) else mp.mpf(0), -math.log(2))]:
    close(float(mp.quad(f, [0, .25, .5, .75, 1])), val, 1e-5)
for L in (200, 2000):
    g = 1 - np.cos(2 * np.pi * np.arange(L) / L)
    lo, hi = 1e-12, 5.
    for _ in range(200):
        mid = (lo + hi) / 2
        if np.mean(1 / (mid + g)) > 1: lo = mid
        else: hi = mid
    print("   d=1 beta=1 L=%d 每格点作用量 %.6f" % (L, lo - np.mean(np.log(lo + g))))
close(lo - np.mean(np.log(lo + g)), m - math.log((1 + math.sqrt(2)) / 2), 1e-6)
assert m - math.log((1 + math.sqrt(2)) / 2) < math.log(2)
ok("CP-57")

# ---------------- PL-61
t, s = sp.symbols('t s', positive=True)
g = sp.exp(-t) / 2 + sp.exp(-2 * t) * (sp.cos(t) + sp.sin(t)) / 2
rhs = sp.exp(-t) - sp.integrate(sp.expand((t - s) * sp.exp(-2 * (t - s)) * g.subs(t, s)), (s, 0, t))
assert sp.simplify(sp.expand(rhs - g)) == 0
for tt in (2, 3, 6): assert float(sp.exp(2 * tt) * g.subs(t, tt)) > 1 and float(sp.exp(tt) * g.subs(t, tt)) <= 1
p, a, b, w = sp.symbols('p a b w', positive=True)
rho = (p + a) ** 2 / ((p + b) * ((p + a) ** 2 + w ** 2))
assert sp.simplify(sp.limit(rho * (p + b), p, -b) - (a - b) ** 2 / ((a - b) ** 2 + w ** 2)) == 0
# 冷平衡 a_eq=0: 1/(p+a) * p^2/(p^2+w^2), 无阻尼部分
und = w * (w * p - a * w) / ((a ** 2 + w ** 2) * (p ** 2 + w ** 2))
dec = a ** 2 / ((a ** 2 + w ** 2) * (p + a))
assert sp.simplify(p ** 2 / ((p + a) * (p ** 2 + w ** 2)) - und - dec) == 0
ok("PL-61")

# ---------------- PL-37
X, V, ep, A, B = sp.symbols('X V ep A B', real=True)
f = 1 + ep * (sp.cos(2 * sp.pi * X) + V * sp.sin(2 * sp.pi * X))
En = ep / (2 * sp.pi) * (sp.sin(2 * sp.pi * X) - sp.cos(2 * sp.pi * X) / 2)
rho_ = sp.integrate(f, (V, 0, 1)); assert sp.simplify(sp.diff(En, X) - (rho_ - 1)) == 0
assert sp.simplify(sp.integrate(En, (X, 0, 1))) == 0
work = sp.integrate(En * sp.integrate(V * f, (V, 0, 1)), (X, 0, 1))
# df/dt = -V f_x - E f_v
dK = sp.integrate(sp.integrate(sp.expand(V ** 2 / 2 * (-V * sp.diff(f, X) - En * sp.diff(f, V))), (V, 0, 1)), (X, 0, 1))
flux = sp.integrate(sp.expand(En * f.subs(V, 1) / 2), (X, 0, 1))
assert sp.simplify(dK - work + flux) == 0
print("   PL-37 自洽边界通量:", sp.simplify(flux)); assert sp.simplify(flux) != 0
ok("PL-37")

# ---------------- FL-01
M = sp.symbols('M', positive=True)
J = (M ** -2 - M ** 2) / 2 + 2 * sp.log(M)
assert J.subs(M, 1) == 0 and sp.simplify(sp.diff(J, M) + (M ** 2 - 1) ** 2 / M ** 3) == 0
x, y, z3, T = sp.symbols('x y z3 T', real=True)
phi = T * (x ** 2 - y ** 2) + x * sp.sin(T); q = [x, y]
vel = [sp.diff(phi, c) for c in q]
Hp = sp.Function('c')(T) - sp.diff(phi, T) - sum(c ** 2 for c in vel) / 2
for i, c in enumerate(q):
    assert sp.simplify(sp.diff(vel[i], T) + sum(vel[j] * sp.diff(vel[i], q[j]) for j in (0, 1)) + sp.diff(Hp, c)) == 0
# 刚体旋转
vel = [-y, x]; pr = (x ** 2 + y ** 2) / 2
for i, c in enumerate(q):
    assert sp.simplify(sum(vel[j] * sp.diff(vel[i], q[j]) for j in (0, 1)) + sp.diff(pr, c)) == 0
assert sp.simplify((x ** 2 + y ** 2) / 2 + pr - (x ** 2 + y ** 2)) == 0
ok("FL-01")

# ---------------- CD-02
mp.mp.dps = 20
def Fj(j, eta): return mp.quad(lambda u: 2 * u ** (2 * j + 1) / (1 + mp.exp(u * u - eta)), [0, 1, 2, 4, 6, 9, 14])
C0 = mp.mpf(1)
def dens(T, e): return C0 * T ** 1.5 * Fj(.5, e)
def ener(T, e): return C0 * T ** 2.5 * Fj(1.5, e)
T0, e0 = mp.mpf('1.3'), mp.mpf('2.1'); n0 = dens(T0, e0)
hat = lambda T: mp.findroot(lambda e: dens(T, e) - n0, e0)
h = mp.mpf('1e-4')
cv = (ener(T0 + h, hat(T0 + h)) - ener(T0 - h, hat(T0 - h))) / (2 * h)
hc = 2.5 * Fj(1.5, e0) / Fj(.5, e0) - 4.5 * Fj(.5, e0) / Fj(-.5, e0)
close(float(cv / n0), float(hc), 1e-6)
close(float((hat(T0 + h) - hat(T0 - h)) / (2 * h)), float(-3 * Fj(.5, e0) / (T0 * Fj(-.5, e0))), 1e-6)
cmu_deg = lambda e: (2.5 * Fj(1.5, e) - e * 1.5 * Fj(.5, e)) / Fj(.5, e)   # 固定 mu=kT eta
e = mp.mpf(60); r = float(((2.5 * mp.quad(lambda u: 2*u**4/(1+mp.exp(u*u-e)), mp.linspace(0, 12, 25)) - e*1.5*mp.quad(lambda u: 2*u**2/(1+mp.exp(u*u-e)), mp.linspace(0, 12, 25)))
     / mp.quad(lambda u: 2*u**2/(1+mp.exp(u*u-e)), mp.linspace(0, 12, 25))) * e)
print("   固定 mu 时 (dU/dT)/(nk) / (T/T_F) ->", r, " 3*pi^2/4 =", .75 * math.pi ** 2, " 固定 N: pi^2/2 =", math.pi ** 2 / 2)
assert abs(r / (.75 * math.pi ** 2) - 1) < .01
mp.mp.dps = 15
ok("CD-02")

# ---------------- CD-03
for n in range(1, 5):
    for th in (.3, 1., 2.2):
        ww, bb, qw = 1.0, .7, th; qb = (n * math.pi - qw * ww) / bb
        if qb <= 0: continue
        s_ = (qb / qw + qw / qb) / 2
        D = math.cos(qb * bb) * math.cos(qw * ww) - s_ * math.sin(qb * bb) * math.sin(qw * ww)
        close(D, (-1) ** n * (1 + (s_ - 1) * math.sin(qw * ww) ** 2)); assert abs(D) > 1
qw, qb, ww, bb = math.pi, 2 * math.pi, 1., 1.   # 两者皆为 pi 的整数倍: 能隙闭合
close(abs(math.cos(qb) * math.cos(qw) - 1.25 * math.sin(qb) * math.sin(qw)), 1)
ok("CD-03")

# ---------------- CD-06
def bcsF(x, xi, g, be): 
    E_ = np.sqrt(xi ** 2 + x); return x / g - 2 / be * np.sum(np.log(2 * np.cosh(be * E_ / 2)))
xi = np.array([-1., -.2, 0., .4, 1.3]); be = 3.
crit = sum(be / 2 if q_ == 0 else math.tanh(be * abs(q_) / 2) / abs(q_) for q_ in xi)
for g_, has in ((2 / crit * 1.2, True), (2 / crit * .8, False)):
    xs = np.linspace(0, 40, 200001); ys = np.array([xs / g_ - 2 / be * sum(np.log(2 * np.cosh(be * np.sqrt(q_ ** 2 + xs) / 2)) for q_ in xi)])[0]
    k = int(np.argmin(ys)); assert (k > 0) == has
    assert np.all(np.diff(ys, 2) > -1e-10)
    if has: close(sum(math.tanh(be * math.sqrt(q_**2+xs[k])/2)/math.sqrt(q_**2+xs[k]) for q_ in xi), 2 / g_, 1e-3)
ok("CD-06")

# ---------------- CD-10
Xs, U, tt = sp.symbols('Xs U tt', real=True)
H = sp.Matrix([[U, -tt, -tt, 0], [-tt, 0, 0, -tt], [-tt, 0, 0, -tt], [0, -tt, -tt, U]])
assert sp.expand((Xs * sp.eye(4) - H).det() - Xs * (Xs - U) * (Xs ** 2 - U * Xs - 4 * tt ** 2)) == 0
R = sp.sqrt(U ** 2 + 16 * tt ** 2); gv = sp.Matrix([(R - U) / 2 * 1, 2 * tt, 2 * tt, (R - U) / 2])
assert sp.simplify(H * gv - (U - R) / 2 * gv) == sp.zeros(4, 1)
# 全 Fock 空间 (Jordan-Wigner) 的谱
a_ = np.array([[0, 1], [0, 0]]); Z = np.diag([1, -1]); I2 = np.eye(2)
def c_(i):
    m_ = np.eye(1)
    for k in range(4): m_ = np.kron(m_, Z if k < i else a_ if k == i else I2)
    return m_
c4 = [c_(i) for i in range(4)]; num = [q_.T @ q_ for q_ in c4]; tv, Uv = .7, 2.3
Hf = -tv * (c4[0].T @ c4[1] + c4[1].T @ c4[0] + c4[2].T @ c4[3] + c4[3].T @ c4[2]) + Uv * (num[0] @ num[2] + num[1] @ num[3])
Rn = math.sqrt(Uv ** 2 + 16 * tv ** 2)
expect = [0] + [tv, -tv] * 2 + [0, 0, 0, Uv, (Uv + Rn) / 2, (Uv - Rn) / 2] + [Uv + tv, Uv - tv] * 2 + [2 * Uv]
assert np.allclose(np.sort(np.linalg.eigvalsh(Hf)), np.sort(expect))
ok("CD-10")

# ---------------- CD-12
D = 6
def herm():
    m_ = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D)); return m_ + m_.conj().T
for lev in (np.array([0., 1, 2, 5, 6, 7]), np.array([0., 0, 1, 5, 5, 7])):   # 第二组: 占据带内部简并
    X_, Y_ = herm(), herm(); occ = 3; Ef = .37; no = np.array([1] * occ + [0] * (D - occ))
    dxP = np.zeros((D, D), complex); r1 = np.zeros((D, D), complex)
    for i in range(D):
        for j in range(D):
            if no[i] != no[j]:
                dxP[i, j] = X_[i, j] * (no[j] - no[i]) / (lev[j] - lev[i])
                r1[i, j] = -1j * Ef * dxP[i, j] / (lev[i] - lev[j])
    H0 = np.diag(lev); assert np.allclose(H0 @ r1 - r1 @ H0, -1j * Ef * dxP)
    assert np.allclose(dxP, dxP.conj().T) and np.allclose(r1, r1.conj().T)
    P0 = np.diag(no.astype(complex)); eps = 1e-5
    ev, U_ = np.linalg.eigh(H0 + eps * X_); Pp = U_[:, :occ] @ U_[:, :occ].conj().T
    ev, U_ = np.linalg.eigh(H0 - eps * X_); Pm = U_[:, :occ] @ U_[:, :occ].conj().T
    assert np.allclose((Pp - Pm) / 2 / eps, dxP, atol=1e-7)
    cur = np.trace(Y_ @ r1); kub = 2 * Ef * sum((X_[i, j] * Y_[j, i]).imag / (lev[i] - lev[j]) ** 2 for i in range(occ) for j in range(occ, D))
    assert abs(cur - kub) < 1e-10; 
    if len(set(lev)) == D:
        Om = [-2 * sum((X_[n, m_] * Y_[m_, n]).imag / (lev[n] - lev[m_]) ** 2 for m_ in range(D) if m_ != n) for n in range(occ)]
        close(cur.real, -Ef * sum(Om))
ok("CD-12")

# ---------------- CD-15
def zak(v, w, L, ph=None):
    zk = v + w * np.exp(2j * np.pi * np.arange(L) / L)
    u = np.stack([-zk.conj() / abs(zk), np.ones(L)]) / math.sqrt(2)
    if ph is not None: u = u * ph
    lk = [np.vdot(u[:, k], u[:, (k + 1) % L]) for k in range(L)]
    return min(abs(q_) for q_ in lk), -np.angle(np.prod(lk))
for L in (4, 6, 8, 20):
    for v_, w_ in ((1, 2), (1, 1.01), (2, 1), (.1, 3), (1.01, 1)):
        mn, th = zak(v_, w_, L, np.exp(1j * rng.uniform(0, 6, L))); assert mn > 1e-6
        close(math.cos(th), -1 if v_ < w_ else 1); 
mn, th = zak(1, 2, 2); assert mn < 1e-15; print("   L=2, w>v: 两条连接为零")
assert zak(2, 1, 2)[0] > .9
for L in (3, 5, 7):
    assert zak(2 * math.cos(math.pi / L), 2, L)[0] < 1e-12 and zak(2 * math.cos(math.pi / L) + .01, 2, L)[0] > 1e-4
ok("CD-15")

# ---------------- CD-56
Nn = lambda a, b: 1 + a * b - 2 * a
def sgn(p_): return (-1) ** sum(p_[i] > p_[j] for i in range(len(p_)) for j in range(i + 1, len(p_)))
def wave(zz, xx):
    tot = 0
    for p_ in itertools.permutations(range(len(zz))):
        amp = sgn(p_)
        for i in range(len(zz)):
            for j in range(i + 1, len(zz)): amp = amp * Nn(zz[p_[i]], zz[p_[j]])
            amp = amp * zz[p_[i]] ** xx[i]
        tot = tot + amp
    return tot
z0 = np.exp(1j * np.pi / 4); assert abs(z0 ** 4 + 1) < 1e-14 and abs(Nn(z0, z0) - (1 - z0) ** 2) < 1e-14
# 两磁子 Bethe 方程 z0^L N(z1,z0) = - z1... : 等根时恒为 z^L=-1
for xx in itertools.combinations(range(4), 2): assert abs(wave([z0, z0], xx)) < 1e-13
a1, a2 = sp.symbols('a1 a2')
assert sp.expand(wave([a1, a2], (0, 1)) - (a2 - a1) * (1 + a1 * a2)) == 0
for _ in range(20):
    zz = list(rng.normal(size=3) + 1j * rng.normal(size=3))
    q1 = wave(zz, (0, 2, 5)); q2 = wave([zz[1], zz[0], zz[2]], (0, 2, 5)); assert abs(q1 + q2) < 1e-9 * max(1, abs(q1))
    assert abs(wave([zz[0], zz[1], zz[0]], (0, 2, 5))) < 1e-9 * max(1, abs(q1))
aa = 2 + 1j; bb_ = (2 * aa - 1) / aa; assert abs(Nn(aa, bb_)) < 1e-14
close(abs(1 / (bb_ - 1) - 1 / (aa - 1) - 1), 0)
# 奇异对也成立: z 互异, N=0, L>=9 时波函数非零
zz = [aa, bb_, (2 * bb_ - 1) / bb_]; assert max(abs(wave(zz, xx)) for xx in itertools.combinations(range(9), 3)) > 1e-6
ok("CD-56")

# ---------------- NE-06
def eps_(f): return f / math.expm1(f) if f else 1.
for T_ in (5., 50., 500.):   # T_: 线长参数, h=1/T_
    hh = 1 / T_; a0, b0 = 0, 3
    rs = hh * sum(eps_(k * hh) for k in range(int(a0 * T_), int(b0 * T_)))
    assert abs(rs - float(mp.quad(lambda f: f / mp.expm1(f) if f else 1, [a0, 1, b0]))) <= .5 * hh * (b0 - a0) + 1e-12
assert all(abs((eps_(f + 1e-5) - eps_(f)) / 1e-5) <= .5 + 1e-6 for f in np.linspace(0, 20, 400))
R1, R2, S_ = sp.symbols('R1 R2 S_', positive=True)
Pw = S_ * R2 / (R1 + R2) ** 2
assert sp.simplify(Pw.subs(R2, R1) - Pw - S_ * (R1 - R2) ** 2 / (4 * R1 * (R1 + R2) ** 2)) == 0
ok("NE-06")
print("全部断言通过（数值核对不代替证明）")
