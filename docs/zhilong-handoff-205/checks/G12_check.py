"""G12 组检验：断言失败即报错。数值检验不能代替 G12.md 里的证明。"""
import math, sys
from fractions import Fraction as Q
import numpy as np, sympy as sp, mpmath as mp
from scipy.integrate import quad
from scipy.optimize import brentq, fsolve
def ok(c, m):
    if not c: raise AssertionError(m)
    print("ok", m)
def close(a, b, t, m): ok(abs(a-b) <= t, f"{m}: {a} ~ {b}")
gx, gw = np.polynomial.legendre.leggauss(400)

# ---------- EA-22 ----------
a, p0, E, R = 1.3, 0.7, 2.1, 5.0
def u_out(r, p0=p0, a=a, E=E): return p0/(2*a*E)*((2*a*a-r*r)*math.asin(a/r)+a*math.sqrt(r*r-a*a))
for r in (1.35, 2.0, 6.0):       # 直接对圆盘作二维积分（盘心极坐标，核用完全椭圆积分）
    f = lambda s: p0*math.sqrt(1-s*s/a/a)*s*4*float(mp.ellipk(4*r*s/(r+s)**2))/(r+s)
    close(quad(f, 0, a, limit=200)[0]/(math.pi*E), u_out(r), 1e-7, f"EA-22 outer displacement r={r}")
P = 2*a*E/(math.pi*R)
for r in np.linspace(a*1.0001, 20, 300):
    t = math.acos(a/r); gap = u_out(r, P)-(a*a/R-r*r/2/R)
    if not (gap > 0 and abs(gap-a*a/math.pi/R*(t*math.tan(t)**2+math.tan(t)-t)) < 1e-9*max(1, gap)): raise AssertionError("gap")
print("ok EA-22 gap positive and closed form")
c = 0.3                           # 奇异项：盘内位移为常数 pi a c/E，盘外 2ac/E*arcsin(a/r)
for r in (0.2, 0.9):
    # 弦积分：每个方向上 int a/sqrt(h^2-s^2) ds = pi a
    f = lambda s: c/math.sqrt(1-s*s/a/a)*s*4*float(mp.ellipk(4*r*s/(r+s)**2))/(r+s)
    v = (quad(f, 0, r, limit=300)[0]+quad(f, r, a, limit=300)[0])/(math.pi*E)
    close(v, math.pi*a*c/E, 1e-5, f"EA-22 singular pressure gives constant r={r}")
close(quad(lambda s: 2*math.pi*s*c/math.sqrt(1-s*s/a/a), 0, a)[0], 2*math.pi*a*a*c, 1e-6, "EA-22 singular load")

# ---------- EA-18 ----------
rng = np.random.default_rng(0)
for n in (2, 3, 4):
    for lam, mu in ((-1., 1.), (.5, .2), (-2*.7/n, .7)):
        m = min(lam*np.trace(e)**2/2+mu*(e*e).sum() for e in [np.eye(n)]+[(x+x.T)/2 for x in rng.normal(size=(300, n, n))])
        ok((m >= -1e-12) == (mu >= 0 and n*lam+2*mu >= -1e-12), f"EA-18 positivity n={n} lam={lam:.3f}")
ok(Q(-1)*9/2+3 == Q(-3, 2), "EA-18 3D witness -3/2")

# ---------- EA-19 ----------
x, y, r_, R_, k = sp.symbols('x y rho R k', positive=True)
Phi = (1-x**2)*(4-y**2)*(1+x*y/5+y/7)
I2 = lambda g: sp.integrate(sp.integrate(sp.expand(g), (y, -2, 2)), (x, -1, 1))
ok(sp.simplify(I2(-x*sp.diff(Phi, x)-y*sp.diff(Phi, y))-2*I2(Phi)) == 0, "EA-19 rectangle T=2 int Phi")
F = -k*(x**2-R_**2); T = sp.integrate(-x*sp.diff(F, x)*2*sp.pi*x, (x, r_, R_))
M = sp.integrate(F*2*sp.pi*x, (x, r_, R_)); hole = 2*F.subs(x, r_)*sp.pi*r_**2
ok(sp.simplify(T-2*M-hole) == 0 and sp.simplify(T-2*M) != 0, "EA-19 annulus needs 2 Phi_in A_hole")

# ---------- MR-13 ----------
Ec, wc = np.linspace(1, 2, 200), np.full(200, 1/200); Ev, wv = np.linspace(-1, 0, 200), np.full(200, .5/200)
def net(mu, b): return (wc/(1+np.exp(np.clip(b*(Ec-mu), -700, 700)))).sum()-(wv/(1+np.exp(np.clip(b*(mu-Ev), -700, 700)))).sum()
g = np.array([net(m, 5) for m in np.linspace(-15, 15, 600)])
ok((np.diff(g) >= 0).all() and -.5 < g[0]+1e-12 and g[-1] < 1+1e-12, "MR-13 monotone, range (-0.5,1)")
for N in (-.49, 0, .3, .99): close(net(brentq(lambda m: net(m, 5)-N, -30, 30), 5), N, 1e-9, f"MR-13 solution N={N}")

# ---------- MR-16 ----------
def count(hx, hy, n=200001):
    th = np.linspace(0, 2*math.pi, n)[:-1]+1e-7; T = np.sin(th)*np.cos(th)+hx*np.sin(th)-hy*np.cos(th)
    return int((np.sign(T) != np.sign(np.roll(T, 1))).sum())
for al, be in ((.5, .5), (.3, .9), (.1, .2), (.8, .7), (1, 1), (.2, 1.)):
    ok(count(al**3, be**3) == (4 if al*al+be*be < 1 else 2), f"MR-16 critical count a={al} b={be}")
A, B, C, S = sp.symbols('A B C S'); T = S*C+A**3*S-B**3*C
ok(sp.expand((A+C)**2*(2*A-C)*S+(B-S)**2*(2*B+S)*(-C)-2*T-3*S*C*(A**2+B**2-1)+S*C*(S**2+C**2-1)) == 0, "MR-16 identity at astroid")

# ---------- MR-08 ----------
w = lambda z: 1/(4*mp.cosh(z/2)**2)
M2, M4 = (mp.quad(lambda z: z**n*w(z), [-60, 0, 60]) for n in (2, 4))
close(M2, mp.pi**2/3, 1e-12, "MR-08 M2"); close(M4, 7*mp.pi**4/15, 1e-10, "MR-08 M4"); close(M4/M2, 7*mp.pi**2/5, 1e-10, "MR-08 ratio")
Sg = lambda e: 1+abs(e-.3)**.5+e*e      # 在 mu=0.3 只连续、不可导
def L(T):
    K = [mp.quad(lambda z: Sg(.3+T*z)*z**n*w(z), [-60, -5, 0, 5, 60]) for n in (0, 1, 2)]; return (K[2]-K[1]**2/K[0])/K[0]
d = [abs(L(t)-mp.pi**2/3) for t in (1e-2, 1e-4, 1e-6)]; ok(d[0] > d[1] > d[2] and d[2] < 5e-3, "MR-08 limit with merely continuous Sigma")
for z in np.linspace(-80, 80, 4001):
    if z**4*float(w(z))*(1+z*z) > 744: raise AssertionError("MR-08 bound")

# ---------- DD-04 ----------
def nF(N, Np, q): return 2*q*N*Np/(q*(N+Np)+math.sqrt(q*q*(N-Np)**2+4*q*N*Np))
s = math.exp(-2); close(nF(1, 1, s*s)/s, 1/(1+s), 1e-14, "DD-04 equal sites"); close(1/(1+s), .8808, 1e-4, "DD-04 0.881")
for _ in range(3000):
    N, Np, q = 10**rng.uniform(-3, 3), 10**rng.uniform(-3, 3), 10**rng.uniform(-6, 2)
    n, nd = nF(N, Np, q), math.sqrt(N*Np*q); e = nd*(1/N+1/Np)
    if not (1-e-1e-9 <= n/nd < 1 and n*n >= nd*nd*(1-n*(1/N+1/Np))-1e-9*nd*nd): raise AssertionError("DD-04")
print("ok DD-04 error bound random"); q = 1e-12
close(nF(1, q, q)/math.sqrt(q*q), (math.sqrt(5)-1)/2, 1e-5, "DD-04 E/kT->inf with N'/N=e^{-E/kT} stays 0.618")

# ---------- DD-15 ----------
def sec(M, ma, mb): return (math.sqrt((mb+M)/(ma+M))-1)/(math.sqrt(mb/ma)-1)
close(sec(1, 4, 1), .7351, 1e-4, "DD-15 note number")
for _ in range(3000):
    M, m1, m2 = 10**rng.uniform(-2, 2, 3)
    if abs(m1/m2-1) < 1e-3: continue
    f = sorted((m1/(m1+M), m2/(m2+M)))
    if not f[0] < sec(M, m1, m2) < f[1]: raise AssertionError("DD-15")
print("ok DD-15 bracket random")

# ---------- PT-02 ----------
ys = np.linspace(0, 1, 201); g1, g2 = ys, (ys-.5)**2
ok(min(g1.min(), g2.min()) == 0 and g1[0] == 0 and g2[100] == 0, "PT-02 supporting line 0")

# ---------- PT-06 ----------
def zel(sig, dmu, b, M):
    n = np.arange(1, M); ns = (2*sig/3/dmu)**3; G = -n*dmu+sig*n**(2/3)-4*sig**3/27/dmu**2
    return 1/((np.exp(G)/b(n, ns)).sum()*math.sqrt(dmu/6/math.pi/ns))
close(zel(3, .2, lambda n, ns: (n/ns)**(2/3), 2000), .99860, 1e-5, "PT-06 note 0.99860")
close(zel(12, .2, lambda n, ns: 1+(n % 2), 128000), 4/3, 5e-3, "PT-06 alternating, beta*=1")
close(zel(12, .2, lambda n, ns: 1+(n % 2), 128000)/2, 2/3, 5e-3, "PT-06 alternating, beta*=2")
close(zel(12, .2, lambda n, ns: np.where(abs(n-ns) < 1e-3, 1., 2.), 128000), 2, 1e-2, "PT-06 isolated point gives 2")

# ---------- PS-04 ----------
D = ((1, 0), (-1, 0), (0, 1), (0, -1))
def enum(N, bridge):
    cnt = [1]+[0]*N
    def go(px, py, vis, n, turned, mx):
        if not bridge or px == mx: cnt[n] += 2 if turned else 1
        if n == N or (bridge and mx-px > N-n): return
        for dx, dy in D:
            if not turned and dy < 0: continue
            v = (px+dx, py+dy)
            if v in vis or (bridge and v[0] <= 0): continue
            vis.add(v); go(*v, vis, n+1, turned or dy != 0, max(mx, v[0])); vis.discard(v)
    go(1, 0, {(0, 0), (1, 0)}, 1, False, 1)
    return cnt if bridge else [1]+[4*z for z in cnt[1:]]
cn, bn = enum(15, False), enum(15, True)
ok(cn[:8] == [1, 4, 12, 36, 100, 284, 780, 2172] and cn[15] == 6416596, "PS-04 c_n")
for m in range(1, 15):
    for n in range(1, 16-m):
        if 4*cn[m+n-1] > cn[m]*cn[n]: raise AssertionError("PS-04 submultiplicative")
ok(Q(27749, 10000)**14 >= Q(cn[15], 4), "PS-04 mu <= 2.7749")
la = [0]*16
for n in range(1, 16): la[n] = bn[n]-sum(la[j]*bn[n-j] for j in range(1, n))
ok(min(la) >= 0 and sum(Q(la[j])/Q(25388, 10000)**j for j in range(1, 16)) >= 1, "PS-04 mu >= 2.5388")

# ---------- PS-47 ----------
P2 = (3*gx*gx-1)/2
def Sent(t): u = 1+t*P2; return (gw*u*np.log(u)).sum()/2
close(Sent(1.), math.log(2)-1+2*math.pi/(9*math.sqrt(3)), 1e-9, "PS-47 S(1) closed form")
ts = np.linspace(.005, .5, 400); rat = np.array([Sent(t)/t/t for t in ts])
ok((rat >= .1-ts/105+ts**2/210-1e-9).all() and (np.diff(rat) < 0).all(), "PS-47 ratio bound, decreasing")
al = rat[-1]; close(al, .0968, 5e-5, "PS-47 alpha"); close(Sent(.9)-al*.81, -5.4e-4, 1e-5, "PS-47 t=0.9"); close(Sent(1.)-al, -5.7e-4, 1e-5, "PS-47 t=1")
ok(Sent(1.) < 27/280, "PS-47 S(1)<27/280")
dS = lambda t: (gw*P2*np.log(1+t*P2)).sum()/2
def eq(v):
    c1, c2, t = v; e = 1-t*t/40
    return [dS(t)-c2*t/20, c1+c1**2-c2-c2**2*e, math.log(c1)+2*c1-math.log(c2)-Sent(t)-2*c2*e]
v = fsolve(eq, [3.8, 3.9, .95]); ok(max(map(abs, eq(v))) < 1e-10, "PS-47 coexistence residual")
close(v[0], 3.827, 1e-3, "c1"); close(v[1], 3.867, 1e-3, "c2"); close(v[2], .963, 1e-3, "t2")

# ---------- PS-22 ----------
F = lambda R, b, d: R*R+b/R**d
ok(all(F(R/2, b, 3) < F(R, b, 3) for b in (0, -.3, -5) for R in (.1, 1, 7)), "PS-22 halving"); close(.6-.587597, .012403, 1e-9, "PS-22 0.6-nu")

# ---------- PS-35 ----------
h = sp.symbols('h')
ok(sp.expand((1+2*h)**2-(1+8*h+30*h**2)*(1-h)**4-h**3*(76-149*h+112*h**2-30*h**3)) == 0, "PS-35 remainder")
b4 = mp.mpf(2707)/4480+219*mp.sqrt(2)/(2240*mp.pi)-4131*mp.acos(mp.mpf(1)/3)/(4480*mp.pi)
close(b4, .2869495, 1e-7, "PS-35 B4"); close(256*b4, 73.459, 1e-3, "PS-35 true coefficient")
ok(256*(2707*3.1416+438*1.4143-4131*1.2) < 76*4480*3.1416 and 256*2707 > 76*4480, "PS-35 rational bound")

# ---------- MK-11 ----------
Lk = lambda t: math.sqrt(1+2*math.log(1+t))
for t in (0., 1., 50.): close((Lk(t+1e-5)-Lk(max(t-1e-5, 0)))/(1e-5+min(t, 1e-5)), 1/(1+t)/Lk(t), 1e-4, f"MK-11 ODE t={t}")
ok(Lk(1e12)/1e6 < 1e-5, "MK-11 L/sqrt t -> 0")
# ---------- PS-05 ----------
X, Dd, Bb, kT, qq = sp.symbols('X D B kT q', positive=True); ph = sp.Function('phi')(X); nn = sp.exp(-qq*ph/kT)
ok(sp.simplify(-Dd*sp.diff(nn, X)-Bb*nn*qq*sp.diff(ph, X)-nn*qq*sp.diff(ph, X)*(Dd/kT-Bb)) == 0, "PS-05 flux factorization")
print("ALL PASSED")
