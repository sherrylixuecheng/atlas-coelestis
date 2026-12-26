"""G05 数值/精确算术检验。断言失败即报错。数值检验不能代替证明。"""
import math, itertools, random
from fractions import Fraction as F
import numpy as np, sympy as sp, mpmath as mp
from scipy.integrate import quad, solve_ivp
from scipy.optimize import linprog
mp.mp.dps = 30
random.seed(5); rng = np.random.default_rng(5)
def ok(name): print("通过", name)

# ---- EC-08 ----
s, t, nu, a, b = sp.symbols('s t nu a b', real=True)
e = sp.sinh(t)*(1-nu+nu*sp.cosh(s)) - sp.sinh(s)*(1-nu+nu*sp.cosh(t)) - (1-nu)*(sp.sinh(t)-sp.sinh(s)) - nu*sp.sinh(t-s)
assert sp.simplify(sp.expand(e.rewrite(sp.exp))) == 0
x = sp.symbols('x', positive=True); q = sp.exp(-x)/2
psi = 2*(sp.log(1+q)-sp.log(1-q)); dpsi = -4*q/(1-q**2)
assert sp.simplify(sp.diff(psi, x)-dpsi) == 0
for v in (0.0, 0.3, 1.0):
    assert abs(float((sp.diff(dpsi, x)-sp.sinh(psi)).subs(x, sp.Float(v, 30)))) < 1e-12
b0 = float((dpsi/psi).subs(x, 0)); b1 = float((dpsi/psi).subs(x, 1)); assert b0 < 0 and b1 < 0
# F 单调的数值旁证：柱几何、2:1 电解质、任意两解
g = lambda u: -2*np.exp(-2*u)+2*np.exp(u)
def shoot(u0, p0):
    r = solve_ivp(lambda y, w: [w[1], g(w[0])-w[1]/y], (1, 1.5), [u0, p0], rtol=1e-10, atol=1e-12, dense_output=True); return r.sol
A_, B_ = shoot(.2, -.3), shoot(-.1, .1); X = np.linspace(1, 1.5, 200)
Fv = (A_(X)[0]-B_(X)[0])*X*(A_(X)[1]-B_(X)[1]); assert (np.diff(Fv) > 0).all()
ok("EC-08")

# ---- EC-09 ----
def red(rho, lam, eta): return quad(lambda y: rho(y)*math.exp(-(y-lam+eta)**2/(4*lam))/(1+math.exp(y)), -60, 60, limit=400, points=[lam-eta, 0])[0]
def ox(rho, lam, eta): return quad(lambda y: rho(y)*math.exp(-(y+lam+eta)**2/(4*lam))/(1+math.exp(-y)), -60, 60, limit=400, points=[-lam-eta, 0])[0]
for rho in (lambda y: 1., lambda y: 1+.5*math.tanh(y), lambda y: math.exp(.3*y)):
    for lam, eta in ((5., 1.3), (8., -2.)):
        assert abs(red(rho, lam, eta)/(math.exp(eta)*ox(rho, lam, eta))-1) < 1e-7
        assert abs(ox(rho, lam, eta)/red(lambda y: rho(-y), lam, -eta)-1) < 1e-7
r1 = lambda y: 1+math.exp(y)
assert all(abs(red(r1, 4., h)-math.sqrt(16*math.pi)) < 1e-7 for h in (0, 1, 3))
sat = red(lambda y: 1+.5*math.tanh(y), 5., 45.); assert abs(sat/(.5*math.sqrt(20*math.pi))-1) < 1e-6
band = [red(lambda y: 1. if y > -10 else 0., 5., h) for h in (15, 25, 35)]; assert band[0] > 100*band[1] > 1e4*band[2]
ok("EC-09")

# ---- EC-13 ----
for L, a0 in ((7., 1.), (7., 3.4), (2., 2.)):
    l = quad(lambda r: r*r*math.exp(L/r), a0, L/2)[0]; r = L**3*quad(lambda y: math.exp(y)/y**4, 2, L/a0)[0]
    assert abs(l-r) < 1e-8*max(1, abs(l))
for K in (F(2), F(6), F(15, 4)):
    al = 2/(1+sp.sqrt(1+4*sp.Rational(K.numerator, K.denominator))); assert sp.simplify(1-al-sp.Rational(K.numerator, K.denominator)*al**2) == 0
f = lambda K, y: K*y**4*mp.e**(-2*y)+y**2
assert f(100, 0) < 30 < f(100, 2) and f(100, 4) < 30 < f(100, 6)
assert F(27182818286, 10**10)**4 < 60 and F(27182818283, 10**10)**8 > 2500
rts = [mp.findroot(lambda y: f(100, y)-30, p) for p in ((0.1, 2), (2, 4), (4, 6))] if False else [mp.findroot(lambda y: f(100, y)-30, p, solver='anderson') for p in ((1, 2), (2, 4), (4, 6))]
assert rts[0] < 2 < rts[1] < 4 < rts[2] and all(abs(f(100, y)-30) < mp.mpf(10)**-20 for y in rts)
ts = (7+mp.sqrt(17))/4; h = lambda y: mp.e**(2*y)/(y**2*(y-2)); Ks = h(ts)
assert abs(mp.diff(h, ts)) < 1e-15 and abs(Ks-mp.mpf('43.1015')) < 1e-3
grid = [mp.mpf(i)/1000 for i in range(1, 12000)]
def mono(K): 
    v = [f(K, y) for y in grid[::10]]; return all(v[i] < v[i+1] for i in range(len(v)-1))
assert mono(Ks*0.999) and not mono(Ks*1.05)
print("  EC-13 三个 t:", [mp.nstr(y, 8) for y in rts], " t*=", mp.nstr(ts, 8), " K*=", mp.nstr(Ks, 8))
ok("EC-13")

# ---- EC-14 ----
X = sp.symbols('X'); h_ = 1+X
cur = lambda h, k, ph: sp.simplify(3*(h*sp.diff(ph, X)+sp.diff(h, X))+(k*sp.diff(ph, X)+sp.diff(k, X))+((h+k)*sp.diff(ph, X)-sp.diff(h+k, X)))
kA, pA = 2-X, -sp.log(4+X); kB, pB = 20/(5-X)-2*(1+X), -(X/4-X**2/40)
assert cur(h_, kA, pA) == 0 and cur(h_, kB, pB) == 0
assert [kA.subs(X, 0), kA.subs(X, 1)] == [kB.subs(X, 0), kB.subs(X, 1)] == [2, 1]
assert min(float(kB.subs(X, i/50)) for i in range(51)) > 0
dA, dB = pA.subs(X, 1)-pA.subs(X, 0), pB.subs(X, 1)-pB.subs(X, 0)
assert dB == -sp.Rational(9, 40) and 1+F(9, 40)+F(9, 40)**2/2 > F(5, 4)
print("  EC-14 两条路径的电势差:", float(dA), float(dB)); ok("EC-14")

# ---- EC-01 ----
u, lam = sp.symbols('u lam', positive=True)
l = sp.exp(-(lam-u)**2/(4*lam))-sp.exp(-(lam+u)**2/(4*lam)); r = sp.exp(-lam/4)*sp.exp(-u**2/(4*lam))*(sp.exp(u/2)-sp.exp(-u/2))
for uu, ll in ((1, 3), (7, 2), (30, 5)): assert abs(sp.N((l-r).subs({u: uu, lam: ll}), 40)) < 1e-35
assert sp.expand((u-2*lam)**2-((lam-u)**2-4*lam*(u/2-lam))) == -lam**2  # (lam-u)^2-4lam(u/2-lam) = (u-2lam)^2+lam^2
assert (math.e+1)*(1/math.e+1) > 4+1
ok("EC-01")

# ---- SF-07 ----
def tov(A, Ap, B, Bp, al, be, y):
    k1, m1, k2, m2 = A*np.exp(al*y), Ap*np.exp(-(1-al)*y), B*np.exp(-be*y), Bp*np.exp((1-be)*y); return (k1*k2-m1*m2)/(k1+m1+k2+m2)
Y = np.linspace(-60, 60, 24001)
for _ in range(60):
    A, B = np.exp(rng.uniform(-2, 3, 2)); Ap, Bp = np.exp(rng.uniform(-4, 1, 2)); al, be = rng.uniform(.15, .85, 2)
    if Ap*Bp >= .9*A*B: continue
    v = tov(A, Ap, B, Bp, al, be, Y); d = np.sign(np.diff(v)[np.abs(np.diff(v)) > 1e-13*v.max()]); assert (np.diff(d) != 0).sum() == 1 and d[0] > 0
    y0 = rng.uniform(-3, 3); D = Bp*np.exp((1-al)*y0)+A*np.exp(be*y0)+B*np.exp(-al*y0)+Ap*np.exp(-(1-be)*y0); assert abs(tov(A, Ap, B, Bp, al, be, y0)/((A*B-Ap*Bp)/D)-1) < 1e-10
assert (np.diff(tov(2, 1, 2, 1, 1., 0., np.linspace(-5, 5, 101))) > 0).all()
for _ in range(200):
    k = np.exp(rng.uniform(-8, 8, 5)); r = 1/np.sum(1/k); assert k.min()/5 <= r <= k.min()
ok("SF-07")

# ---- SP-07 ----
p, q1, q2 = sp.symbols('p q1 q2', real=True)
kap = (sp.sin(q1)*sp.sin(q2)*sp.cos(p)-2*sp.cos(q1)*sp.cos(q2))**2
I = sp.integrate(sp.expand(kap), (p, 0, 2*sp.pi)); I = sp.integrate(sp.expand(I*sp.sin(q2)), (q2, 0, sp.pi)); I = sp.integrate(sp.expand(sp.expand(I)*sp.sin(q1)), (q1, 0, sp.pi))
assert sp.simplify(I/(8*sp.pi)-sp.Rational(2, 3)) == 0
C, k, m, R = sp.symbols('C k m R', positive=True); E = lambda z: C*z/(C*z+R)
assert sp.simplify(E(m)+C*R/(C*m+R)**2*(k-m)-E(k)-C**2*R*(k-m)**2/((C*m+R)**2*(C*k+R))) == 0
assert F(1, 2)*0+F(1, 2)*F(4, 5) == F(2, 5) and F(2, 3) > F(2, 5)
n = 400000; cD, cA, ph = rng.uniform(-1, 1, n), rng.uniform(-1, 1, n), rng.uniform(0, 2*np.pi, n)
K2 = (np.sqrt(1-cD**2)*np.sqrt(1-cA**2)*np.cos(ph)-2*cD*cA)**2; assert abs(K2.mean()-2/3) < .01
stat = (1.5*K2/(1.5*K2+1)).mean(); assert stat < .5; print("  SP-07 R=R0(2/3) 时静态各向同性平均效率:", round(float(stat), 4), "动态 0.5"); ok("SP-07")

# ---- SP-10 ----
fr = lambda kr, ki, y: F(kr)/(F(kr)+F(y)*F(ki))
assert fr(1, 100, F(1, 1000)) == F(10, 11) and F(1) <= F(1, 100)*100 and F(10, 11) > F(1, 101)
for _ in range(500):
    kr, ki, y, ep = F(random.randint(0, 50), 7), F(random.randint(1, 50), 3), F(random.randint(1, 20), 20), F(random.randint(0, 30), 11)
    assert (fr(kr, ki, y) <= ep/(1+ep)) == (kr <= ep*y*ki)
ok("SP-10")

# ---- AN-04 ----
for ep in (1., .1, .01):
    N = 1/ep**2+1/ep
    for y in (N*1.0001, 2*N, 10*N): 
        T = mp.mpf(ep)*y; assert -y*y/mp.mpf(2)+2*T**4 >= 0 and T+mp.e**(min(T**4, 1e6)) >= mp.e**(min(T**4, 1e6))/2
z = sp.symbols('z'); fz = z+sp.exp(z**4); assert sp.diff(fz, z).subs(z, 0) == 1 and sp.diff(fz, z, 2).subs(z, 0) == 0
# 正面结果旁证：f = sin x + 2x（全局 Lipschitz）、高斯输入
gh, gw = np.polynomial.hermite_e.hermegauss(80); gw = gw/gw.sum()
var = lambda fun: (gw*fun(gh)**2).sum()-(gw*fun(gh)).sum()**2
assert abs(var(lambda y: np.sin(1e-3*y)+2e-3*y)/1e-6-9) < 1e-4
ok("AN-04")

# ---- AN-08 ----
xs = [F(0), F(1), F(3), F(7)]; mbar = sum(xs)/4; S = sum((v-mbar)**2 for v in xs); w = [(v-mbar)/S for v in xs]
assert sum(w) == 0 and sum(a_*b_ for a_, b_ in zip(w, xs)) == 1 and sum(a_**2 for a_ in w) == 1/S
wi = [F(1, 4)-mbar*a_ for a_ in w]; assert sum(a_**2 for a_ in wi) == F(1, 4)+mbar**2/S
assert sum(a_*b_ for a_, b_ in zip(w, wi)) == -mbar/S
ok("AN-08")

# ---- OR-07 ----
def seq(rules, a_, b_):
    if not rules: return True
    r = rules[0]; return r[a_][b_] and (not r[b_][a_] or seq(rules[1:], a_, b_))
for _ in range(300):
    rk = [[random.randint(0, 2) for _ in range(4)] for _ in range(3)]
    rules = [[[r[i] >= r[j] for j in range(4)] for i in range(4)] for r in rk]
    for i, j in itertools.product(range(4), repeat=2):
        assert seq(rules, i, j) == (tuple(r[i] for r in rk) >= tuple(r[j] for r in rk))
cyc = [[i == j or j == (i+1) % 3 for j in range(3)] for i in range(3)]
assert all(cyc[i][j] or cyc[j][i] for i in range(3) for j in range(3)) and cyc[0][1] and cyc[1][2] and not cyc[0][2]
ok("OR-07")

# ---- OR-05 / OR-06 ----
M = lambda l_, d: (l_+d)**2/(4*l_)
assert M(F(1), F(-1)) == 0 and M(F(1), F(-2)) == F(1, 4)
for _ in range(500):
    l_, x_, y_ = F(random.randint(1, 9)), F(random.randint(-40, 40), 3), F(random.randint(-40, 40), 3)
    if x_ < y_: assert (M(l_, x_) < M(l_, y_)) == (x_+y_ > -2*l_)
    z_ = F(random.randint(-40, 40), 7)
    if len({x_, y_, z_}) == 3: assert (y_-x_)*(M(l_, z_)-M(l_, x_)) != (z_-x_)*(M(l_, y_)-M(l_, x_))
for _ in range(100):
    R_, P_ = rng.normal(size=30), rng.normal(size=30); d1, d2 = sorted(rng.normal(size=2)); b1_, b2_ = np.minimum(R_, P_+d1).max(), np.minimum(R_, P_+d2).max(); assert -1e-12 <= b2_-b1_ <= d2-d1+1e-12
l_, de = 2., 1.5; xx = np.linspace(-de, de, 301); mm = (l_+xx)**2/(4*l_)
res = linprog([0, 0, 1], A_ub=np.r_[np.c_[xx, np.ones(301), -np.ones(301)], np.c_[-xx, -np.ones(301), -np.ones(301)]], b_ub=np.r_[mm, -mm], bounds=[(None, None)]*3)
assert abs(res.fun-de**2/(8*l_)) < 1e-8 and abs(res.x[0]-.5) < 1e-6; ok("OR-05、OR-06")

# ---- IC-08 ----
cnt = lambda g_, c, l__, x_: g_+2*l__+x_-c
assert (cnt(5, 0, 6, 0), cnt(5, -1, 6, 0), cnt(9, 0, 3, 1)) == (17, 18, 16)
for g_ in range(0, 25): assert any(cnt(g_, 0, l__, 0) == 18 for l__ in range(20)) == (g_ % 2 == 0 and g_ <= 18)
ok("IC-08")

# ---- IC-12 ----
cat, an, wt = [0, 0, 1], [0, 1, 1], [F(2), F(1), F(1)]; zC, zA = [F(3), F(1)], [F(2), F(2)]
assert [sum(w_ for w_, c in zip(wt, cat) if c == v) for v in (0, 1)] == zC and [sum(w_ for w_, c in zip(wt, an) if c == v) for v in (0, 1)] == zA
pa = [zC[c]/cat.count(c) for c in cat]; P = [sum(w_ for w_, c in zip(pa, an) if c == v) for v in (0, 1)]
assert P == [F(3, 2), F(5, 2)] and sum(P)-sum(zA) == 0
# 连通二部图：关联矩阵秩 = |C|+|A|-1，故实键价存在 <=> 电中性；Hall 型条件对应非负键价
for _ in range(60):
    nc, na = 2, 3; E_ = [(c, a_) for c in range(nc) for a_ in range(na) if random.random() < .7]
    M_ = sp.zeros(nc+na, max(len(E_), 1))
    for j, (c, a_) in enumerate(E_): M_[c, j] = 1; M_[nc+a_, j] = 1
    comp = list(range(nc+na))
    def find(i):
        while comp[i] != i: i = comp[i]
        return i
    for c, a_ in E_: comp[find(c)] = find(nc+a_)
    ncomp = len({find(i) for i in range(nc+na)}); assert M_.rank() == nc+na-ncomp
    if ncomp == 1:
        zc = [random.randint(1, 5) for _ in range(nc)]; tot = sum(zc)
        if tot < na: continue
        cuts = sorted(random.sample(range(1, tot), na-1)); za = [y-x_ for x_, y in zip([0]+cuts, cuts+[tot])]
        Aeq = np.array(M_.tolist(), float); feas = linprog(np.zeros(len(E_)), A_eq=Aeq, b_eq=zc+za, bounds=(0, None)).status == 0
        hall = all(sum(zc[c] for c in T) <= sum(za[a_] for a_ in {a_ for c, a_ in E_ if c in T}) for n_ in range(1, nc+1) for T in itertools.combinations(range(nc), n_))
        assert feas == hall
ok("IC-12")
print("全部通过")
