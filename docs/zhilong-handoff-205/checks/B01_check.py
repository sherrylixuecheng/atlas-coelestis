"""首批五条的独立检验（不调用 Lean）。用法: python3 B01_check.py
精确部分用 Fraction / sympy，随机部分固定种子。任何一项不成立都会触发 AssertionError。"""
from fractions import Fraction as Fr
from itertools import combinations
from math import comb, factorial, log
import numpy as np, sympy as sp
rng = np.random.default_rng(20261225)
cat = lambda n: comb(2*n, n)//(n+1)
opn = lambda A: np.linalg.norm(A, 2)

def rs(e, V, g, K):
    """rsState / rsEnergy 的递推，逐字对应 WignerTwoNPlusOne.lean"""
    n = len(e); psi = [np.eye(n, dtype=complex)[g]]; E = [complex(e[g])]
    for k in range(K):
        Vp = [V @ p for p in psi]; E.append(Vp[k][g])
        num = Vp[k] - sum((Vp[j][g]*psi[k-j] for j in range(k)), np.zeros(n, complex))
        psi.append(np.array([0 if i == g else num[i]/(e[g]-e[i]) for i in range(n)]))
    return psi, E

def qm06():
    worst = 0
    for t in range(300):
        n = rng.integers(2, 7); e = rng.normal(size=n)*3; g = rng.integers(n)
        V = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
        if t % 2: V = V + V.conj().T
        d = min(abs(e[i]-e[g]) for i in range(n) if i != g); v = opn(V)
        psi, E = rs(e, V, g, 14)
        for k in range(14):
            b = cat(k)*(v/d)**k
            worst = max(worst, np.linalg.norm(psi[k])/b, abs(E[k+1])/(v*b))
        lam = 0.8*d/(4*v)*np.exp(2j*np.pi*rng.random())
        psi, E = rs(e, lam*V, g, 150)   # 系数对 λV 齐次; 先吸收 λ, 避免小间隙时浮点溢出
        x = sum(psi); En = sum(E)
        H = np.diag(e)+lam*V
        assert np.linalg.norm(H@x-En*x) < 1e-8*(1+opn(H)) and abs(En-e[g]) <= 2*abs(lam)*v
        lam = 0.98*d/(2*v)*np.exp(2j*np.pi*rng.random())   # 大盘内恰有一个本征值
        assert sum(abs(np.linalg.eigvals(np.diag(e)+lam*V)-e[g]) < d/2) == 1
    assert worst <= 1+1e-9
    print(f"QM-06  Catalan 界 实际/上界 最大 = {worst:.6f}; 300 例级数求和满足本征方程, 盘内本征值唯一")
    d, w, l = sp.symbols('d w l', positive=True)          # 最优性
    ser = sp.series((d-sp.sqrt(d**2+4*l**2*w**2))/2, l, 0, 9).removeO()
    _, E = rs([0., 2.], np.array([[0, .7], [.7, 0]]), 0, 9)
    for k in range(1, 9): assert abs(E[k]-float(ser.coeff(l, k).subs({d: 2, w: sp.Rational(7, 10)}))) < 1e-12
    print("QM-06  2x2 例的 RS 系数与 (d-sqrt(d^2+4λ²w²))/2 一致, 支点 λ=±i d/(2w)")

def expm_eig(H, b):
    w = np.linalg.eigvals(H); return np.exp(-b*w).sum()

def log_coeffs(e, V, beta, K, r, M=256):
    """kappa_n = [λ^n] log(Z/Z0), 先由围道求 Z 的 Taylor 系数再做形式对数"""
    z = r*np.exp(2j*np.pi*np.arange(M)/M); e = np.array(e)
    F = np.array([expm_eig(np.diag(e)+l*V, beta) for l in z])/np.exp(-beta*e).sum()
    a = [np.mean(F*z**(-n)) for n in range(K+1)]; k = [0]*(K+1)
    for n in range(1, K+1): k[n] = a[n]-sum(j*k[j]*a[n-j] for j in range(1, n))/n
    return a, k

def cr07():
    fub = [1, 1, 3, 13, 75, 541]; maj = [None, 1]+[2*fub[n-1] for n in range(2, 7)]
    x = sp.symbols('x'); s = sp.series(-sp.log(2-sp.exp(x)), x, 0, 7).removeO()
    assert [s.coeff(x, n)*factorial(n) for n in range(1, 7)] == maj[1:]
    ra = rk = rz = 0
    for t in range(60):
        n = rng.integers(2, 7); e = np.sort(rng.normal(size=n)*2); e[0] -= .7
        V = rng.normal(size=(n, n)); V = V+V.T if t % 2 else V+1j*rng.normal(size=(n, n))
        V = V/opn(V); d = e[1]-e[0]
        for beta in (.5, 1.5):
            a, k = log_coeffs(e, V, beta, 6, 1/beta)
            for m in range(1, 7):
                ra = max(ra, abs(a[m])*factorial(m)/beta**m); rk = max(rk, abs(k[m])*factorial(m)/(beta**m*maj[m]))
        _, E = rs(e, V, 0, 4)
        for beta in (6/d, 9/d):
            if 2*(n-1)*np.exp(-beta*d/2) > 1: continue
            _, k = log_coeffs(e, V, beta, 4, d/8)
            for m in range(1, 5):
                rz = max(rz, abs(-k[m]/beta-E[m])/((2*(n-1)/beta)*(4/d)**m*np.exp(-beta*d/2)+1e-9*(8/d)**m))
    assert max(ra, rk, rz) <= 1+1e-6
    print(f"CR-07  实际/上界 最大: Dyson 系数 {ra:.4f}, 对数系数 {rk:.4f}, 零温误差 {rz:.4f}")
    b, l = sp.symbols('beta lambda', positive=True)
    s = sp.series(sp.log((1+sp.exp(-b*l))/2), l, 0, 3).removeO()
    assert sp.simplify(-s.coeff(l, 1)/b-sp.Rational(1, 2)) == 0 and sp.simplify(-s.coeff(l, 2)/b+b/8) == 0
    print("CR-07  简并反例: -κ1/β = 1/2, -κ2/β = -β/8 发散")

def fock(h, V, D):
    n = len(h); V = V.reshape(n, n, n, n)      # V[i,j,k,l] = V (i,j) (k,l)
    return h+.5*(np.einsum('iakb,ik->ab', V, D)+np.einsum('aibk,ik->ab', V, D)
                 - np.einsum('iabk,ik->ab', V, D)-np.einsum('aikb,ik->ab', V, D))

def ehf(h, V, D):
    n = len(h); W = V.reshape(n, n, n, n)
    return (h*D).sum()+.5*(np.einsum('ijkl,ik,jl', W, D, D)-np.einsum('ijkl,il,jk', W, D, D))

def mf12():
    U = 1.0; V = np.zeros((4, 4, 4, 4))
    for i, j in ((0, 1), (1, 0), (2, 3), (3, 2)): V[i, j, i, j] = U
    A, B, z = np.diag([1., 1, 0, 0]), np.diag([0., 0, 1, 1]), np.zeros((4, 4))
    assert np.array_equal(fock(z, V, A), np.diag([U, U, 0, 0])) and np.array_equal(fock(z, V, B), np.diag([0, 0, U, U]))
    assert ehf(z, V, A) == U and ehf(z, V, B) == U and ehf(z, V, np.diag([1., 0, 0, 1])) == 0
    m = V.reshape(16, 16); assert np.linalg.eigvalsh(m).min() >= 0
    print("MF-12  排斥两周期: F(A)=diag(U,U,0,0), F(B)=diag(0,0,U,U); E(A)=E(B)=U, 另有 E=0 的行列式")
    for hop in (.05, .2):                         # 有跃迁时仍振荡（仅数值）
        h = np.zeros((4, 4)); h[0, 2] = h[2, 0] = h[1, 3] = h[3, 1] = -hop
        D = A.copy(); tr = []
        for _ in range(400):
            w, C = np.linalg.eigh(fock(h, V, D)); D = C[:, :2]@C[:, :2].T; tr.append(D)
        print(f"MF-12  t/U={hop}: |D_k+1-D_k|={np.linalg.norm(tr[-1]-tr[-2]):.4f}, |D_k+2-D_k|={np.linalg.norm(tr[-1]-tr[-3]):.1e}")
    mn = 9
    for _ in range(500):                         # N=1, V>=0: Φ(A,A)=0, Φ(A,B)=Φ(B,A)>=0
        n = rng.integers(2, 5); M = rng.normal(size=(n*n, n*n)); M = M@M.T
        a, b = (x/np.linalg.norm(x) for x in rng.normal(size=(2, n))); P, Q = np.outer(a, a), np.outer(b, b); z = np.zeros((n, n))
        ph = lambda X, Y: (fock(z, M, X)*Y).sum()
        assert abs(ph(P, P)) < 1e-9 and abs(ph(P, Q)-ph(Q, P)) < 1e-9; mn = min(mn, ph(P, Q))
    assert mn >= -1e-9; print("MF-12  N=1 排斥时 Φ(A,A)=0, Φ 对称且非负: 500 例")

def df13():
    def psd(n, cap):
        Q, _ = np.linalg.qr(rng.normal(size=(n, n))); return Q@np.diag(rng.random(n)*cap)@Q.T
    def X(V, A, B): n = len(A); return .5*np.einsum('ijkl,il,jk', V.reshape(n, n, n, n), A, B)
    def sq(A): w, C = np.linalg.eigh(A); return C@np.diag(np.sqrt(np.clip(w, 0, None)))@C.T
    n = 2; I = np.eye(4); g = np.eye(2)/2
    J = .5*np.trace(g)**2
    print(f"DF-13  V=1, γ=I/2: E_HF={J-X(I,g,g):.4f}, E_M={J-X(I,sq(g),sq(g)):.4f}")
    assert abs(J-X(I, g, g)-.25) < 1e-12 and abs(J-X(I, sq(g), sq(g))) < 1e-12
    for _ in range(500):                         # 正定型核 V=Σ_r G_r⊗G_r (G 对称): X(A,B)=½Σtr(A G B G)>=0
        n = rng.integers(2, 6); V = np.zeros((n, n, n, n))
        for _ in range(3): G = rng.normal(size=(n, n)); G = G+G.T; V += np.einsum('ik,jl->ijkl', G, G)
        g = psd(n, 1); assert X(V, sq(g), sq(g)) >= X(V, g, g)-1e-9
    print("DF-13  0≤γ≤1 且交换型非负时 E_M≤E_HF: 500 例")

def df02():
    def H(H0, occ, v): return sp.Matrix(H0)+sp.diag(*[sum(sp.Rational(v[i])*occ[i][c] for i in range(len(v))) for c in range(len(occ[0]))])
    sq = [[4,-1,0,0,1,0],[-1,4,-1,-1,0,1],[0,-1,4,0,-1,0],[0,-1,0,4,-1,0],[1,0,-1,-1,4,-1],[0,1,0,0,-1,4]]
    o4 = [[1,1,1,0,0,0],[1,0,0,1,1,0],[0,1,0,1,0,1],[0,0,1,0,1,1]]
    tri = [[4,-1,1],[-1,4,-1],[1,-1,4]]; o3 = [[1,1,0],[1,0,1],[0,1,1]]
    q = Fr
    for nm, H0, o, v1, v2, psi in (
        ('方形', sq, o4, [q(3,4),q(-3,4),q(-3,4),q(3,4)], [q(5,4),q(-1,4),q(-5,4),q(1,4)], [0,2,1,4,2,0]),
        ('三角', tri, o3, [0,-1,0], [0,-2,0], [1,0,-1])):
        p = sp.Matrix(psi)
        for v in (v1, v2):
            M = H(H0, o, v); E = (p.T*M*p)[0]/(p.T*p)[0]
            assert M*p == E*p
            ev = sorted(M.eigenvals(multiple=True), key=lambda z: sp.re(sp.N(z, 30)))
            assert abs(sp.N(ev[0]-E, 25)) < 1e-15 and sp.re(sp.N(ev[1]-E, 25)) > .2
        w = [a-b for a, b in zip(v1, v2)]
        W = {sum(w[i]*o[i][c] for i in range(len(w))) for c in range(len(psi)) if psi[c]}
        assert len(W) == 1 and len(set(w)) > 1
        print(f"DF-02  {nm}: 共同基态非简并; w=v-v'={[str(x) for x in w]} 在支撑上 W 恒为 {W.pop()}, 即 hsupp 不成立")

if __name__ == '__main__':
    for f in (qm06, cr07, mf12, df13, df02): f()
    print('全部通过')
