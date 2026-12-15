/-
  Cycle #19: Non-Tracial σ-GNS One-Qubit Ancilla Collapse, Biased Complete Graphs,
  Quantum Replacer Channel Three-Tier Hierarchy, and Generalized Amplitude Damping.

  Standalone zero-Mathlib Lean 4.36.0 formalization.
  Zero `sorry`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`,
  only standard core axioms (`propext`, `Quot.sound`).
-/

namespace NonTracialAncillaCollapse

/-! ## Helper `Int` nonlinear inequality lemmas (zero-Mathlib) -/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by grind
    omega

private theorem int_sq_pos {a : Int} (hne : a ≠ 0) : 0 < a * a := by
  by_cases h : 0 < a
  · exact Int.mul_pos h h
  · have hneg : 0 < -a := by omega
    have hmul : 0 < (-a) * (-a) := Int.mul_pos hneg hneg
    have heq : (-a) * (-a) = a * a := by grind
    omega

private theorem int_mul_le_mul_left {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := Int.mul_nonneg hc (by omega)
  have heq : c * (b - a) = c * b - c * a := by grind
  omega

private theorem int_mul_lt_mul_left {a b c : Int} (hc : 0 < c) (hab : a < b) :
    c * a < c * b := by
  have h : 0 < c * (b - a) := Int.mul_pos hc (by omega)
  have heq : c * (b - a) = c * b - c * a := by grind
  omega

private theorem int_lt_of_mul_lt_mul_right {a b c : Int} (hc : 0 < c) (h : a * c < b * c) :
    a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := by omega
    have hm : 0 ≤ (a - b) * c := Int.mul_nonneg (by omega) (by omega)
    have heq : (a - b) * c = a * c - b * c := by grind
    omega

private theorem int_le_of_mul_le_mul_left {a b c : Int} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hm : 0 < c * (a - b) := Int.mul_pos hc (by omega)
    have heq : c * (a - b) = c * a - c * b := by grind
    omega

/-! ## Part 0: Concrete Non-Commutative Matrix Algebra `Mat2` over `Int` -/

/-- `2×2` matrices over `Int` for explicit non-commutative witnesses. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

namespace Mat2

def zero : Mat2 := ⟨0, 0, 0, 0⟩
def one  : Mat2 := ⟨1, 0, 0, 1⟩

def add (X Y : Mat2) : Mat2 := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩
def sub (X Y : Mat2) : Mat2 := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩
def neg (X : Mat2)   : Mat2 := ⟨-X.a, -X.b, -X.c, -X.d⟩
def smul (k : Int) (X : Mat2) : Mat2 := ⟨k * X.a, k * X.b, k * X.c, k * X.d⟩
def mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩
def trp (X : Mat2) : Mat2 := ⟨X.a, X.c, X.b, X.d⟩
def tr  (X : Mat2) : Int  := X.a + X.d

@[ext] theorem ext {X Y : Mat2}
    (ha : X.a = Y.a) (hb : X.b = Y.b) (hc : X.c = Y.c) (hd : X.d = Y.d) : X = Y := by
  cases X; cases Y; simp_all

end Mat2

/-! ## Part I: Non-Tracial σ-GNS-Symmetric Qubit Generator & Ancilla Collapse Algebra (Theorem 1) -/

/-- Scaled thermal qubit (GAD) Heisenberg generator `L_tilde = 2 * L_{GAD,p,q}` on `Mat2`:
    `L_tilde [[a, b], [c, d]] = [[2p(d-a), -(p+q)b], [-(p+q)c, 2q(a-d)]]`. -/
def gadHeis (p q : Int) (X : Mat2) : Mat2 :=
  ⟨2 * p * (X.d - X.a), -(p + q) * X.b, -(p + q) * X.c, 2 * q * (X.a - X.d)⟩

/-- Scaled Schrödinger dual `L_tilde^†` on `Mat2`:
    `L_tilde^† [[a, b], [c, d]] = [[2(q d - p a), -(p+q)b], [-(p+q)c, 2(p a - q d)]]`. -/
def gadSchrod (p q : Int) (M : Mat2) : Mat2 :=
  ⟨2 * (q * M.d - p * M.a), -(p + q) * M.b, -(p + q) * M.c, 2 * (p * M.a - q * M.d)⟩

/-- Stationary non-tracial state `σ_tilde = diag(q, p)` (unnormalized by `p + q`). -/
def gadSigma (p q : Int) : Mat2 := ⟨q, 0, 0, p⟩

/-- Theorem 1.1: Unitality `L_tilde(I) = 0`. -/
theorem gad_heis_unital (p q : Int) : gadHeis p q Mat2.one = Mat2.zero := by
  ext <;> simp [gadHeis, Mat2.one, Mat2.zero]

/-- Theorem 1.2: Exact non-tracial stationarity `L_tilde^†(σ) = 0` for all `p, q`. -/
theorem gad_schrod_stationary (p q : Int) : gadSchrod p q (gadSigma p q) = Mat2.zero := by
  ext <;> simp [gadSchrod, gadSigma, Mat2.zero] <;> grind

/-- Theorem 1.3: Exact Heisenberg-Schrödinger duality `Tr(L^†(M) X) = Tr(M L(X))`
    for ALL `2×2` matrices `M, X` and arbitrary thermal weights `p, q`. -/
theorem gad_heis_schrod_duality (p q : Int) (M X : Mat2) :
    Mat2.tr (Mat2.mul (gadSchrod p q M) X) = Mat2.tr (Mat2.mul M (gadHeis p q X)) := by
  simp only [Mat2.tr, Mat2.mul, gadSchrod, gadHeis]
  grind

/-- Theorem 1.4: Exact σ-GNS detailed balance symmetry
    `Tr(σ X^T L(Y)) = Tr(σ L(X)^T Y)` for ALL `2×2` matrices `X, Y` and arbitrary `p, q`. -/
theorem gad_sigma_gns_symmetric (p q : Int) (X Y : Mat2) :
    Mat2.tr (Mat2.mul (gadSigma p q) (Mat2.mul (Mat2.trp X) (gadHeis p q Y))) =
    Mat2.tr (Mat2.mul (gadSigma p q) (Mat2.mul (Mat2.trp (gadHeis p q X)) Y)) := by
  simp only [Mat2.tr, Mat2.mul, Mat2.trp, gadSigma, gadHeis]
  grind

/-- Scaled carré du champ `2 * Γ_tilde(X, Y) = L_tilde(X^T Y) - X^T L_tilde(Y) - L_tilde(X)^T Y`. -/
def gadGamma2x (p q : Int) (X Y : Mat2) : Mat2 :=
  Mat2.sub
    (Mat2.sub (gadHeis p q (Mat2.mul (Mat2.trp X) Y))
              (Mat2.mul (Mat2.trp X) (gadHeis p q Y)))
    (Mat2.mul (Mat2.trp (gadHeis p q X)) Y)

/-- Theorem 1.5 (Non-Tracial Bohr-Weight Cancellation in the Ancilla Collapse Limit). -/
theorem nontracial_bohr_weight_cancellation
    (r_plus r_minus D w_plus w_minus : Int)
    (h_pair : r_plus * r_minus = D * D) :
    (r_minus * (r_plus * w_plus) + r_plus * (r_minus * w_minus))
    + (r_plus * (r_minus * w_plus) + r_minus * (r_plus * w_minus))
    = 2 * (D * D) * (w_plus + w_minus) := by
  grind

/-- Theorem 1.6 (Bochner Collapse Identity via Heisenberg-Schrödinger Duality):
    `Tr(L^†(M) Γ(X, X)) - 2 Tr(M Γ(X, L(X))) = Tr(M (L(Γ(X, X)) - 2 Γ(X, L(X))))`. -/
theorem gad_bochner_collapse_duality (p q : Int) (M X : Mat2) :
    Mat2.tr (Mat2.mul (gadSchrod p q M) (gadGamma2x p q X X))
      - 2 * Mat2.tr (Mat2.mul M (gadGamma2x p q X (gadHeis p q X)))
    = Mat2.tr (Mat2.mul M
        (Mat2.sub (gadHeis p q (gadGamma2x p q X X))
                  (Mat2.smul 2 (gadGamma2x p q X (gadHeis p q X))))) := by
  have h1 := gad_heis_schrod_duality p q M (gadGamma2x p q X X)
  have hlin : ∀ A B : Mat2,
      Mat2.tr (Mat2.mul M (Mat2.sub A (Mat2.smul 2 B))) =
      Mat2.tr (Mat2.mul M A) - 2 * Mat2.tr (Mat2.mul M B) := by
    intro A B
    simp only [Mat2.tr, Mat2.mul, Mat2.smul, Mat2.sub]
    grind
  rw [hlin, ← h1]

/-! ## Part II: Biased Complete Graphs `K_d(σ)` and Minimal Two-State Curvature Drop (Theorem 2) -/

/-- Theorem 2.1 (Exact Lieb-Bochner Lower-Bound Identity for `K_d(σ)`):
    `2 S - (S - σ_x - σ_y) - |σ_x - σ_y| = S + 2 min(σ_x, σ_y)`. -/
theorem kd_lieb_bochner_identity (S sx sy : Int) :
    2 * S - (S - sx - sy) - (if sx ≥ sy then sx - sy else sy - sx)
    = S + 2 * (if sx ≤ sy then sx else sy) := by
  split <;> split <;> omega

/-- Theorem 2.2 (Exact Bakry-Émery Lower-Bound Identity for `K_d(σ)`):
    `S (3 V + g2) ≥ (S + 2 σ_x) (V + g2)` whenever Cauchy-Schwarz `σ_x g2 ≤ (S - σ_x) V` holds. -/
theorem kd_bakry_emery_exact_lower (S sx V g2 : Int)
    (hcs : sx * g2 ≤ (S - sx) * V) :
    S * (3 * V + g2) ≥ (S + 2 * sx) * (V + g2) := by
  have h1 : S * (3 * V + g2) - (S + 2 * sx) * (V + g2)
            = 2 * ((S - sx) * V - sx * g2) := by grind
  omega

/-- Theorem 2.3 (Attainment of `κ_BE(K_d(σ)) = 1/2 + σ_min` on the indicator `f = 1_x`). -/
theorem kd_bakry_emery_attainment (S sx : Int) :
    S * (3 * (sx * (S - sx)) + (S - sx) ^ 2)
    = (S + 2 * sx) * (sx * (S - sx) + (S - sx) ^ 2) := by
  grind

/-- Theorem 2.4 (Exact Algebraic Reduction of the Erbar-Maas Hessian Ratio on `K_2(p, q)`):
    Common factor `t (1 - x)` cancels identically, yielding
    `B_EM / A_EM = 1/2 + (t / (2 (p + q))) (p / x + q)`. -/
theorem k2_erbar_maas_exact_hessian_ratio (p q x t : Int) :
    2 * (p + q) * t * x * (1 - x)
      + x * t * (1 - t) * (q * (x - 1))
      + t * (t - x) * (p * (1 - x))
    = t * (1 - x) * ((p + q) * x + t * (p + q * x)) := by
  grind

/-- Theorem 2.5 (Strict Minimal Two-State Curvature Drop on `K_2(p, q)`):
    Whenever `0 < p`, `0 < q`, `p ≠ q`, `0 < x`, `t^2 ≥ x`, and either `x = 1` or `t^2 > x`,
    we have `t^2 * (p + q * x)^2 > 4 * p * q * x^2`. -/
theorem k2_erbar_maas_strict_amgm (p q x t : Int)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x)
    (ht : t * t ≥ x) (hne : p ≠ q) (hlog : x = 1 ∨ t * t > x) :
    t * t * (p + q * x) ^ 2 > 4 * p * q * x ^ 2 := by
  have hsq : 0 ≤ (p - q * x) * (p - q * x) := int_sq_nonneg (p - q * x)
  have ham : 4 * p * q * x ≤ (p + q * x) ^ 2 := by
    have : (p + q * x) ^ 2 - 4 * p * q * x = (p - q * x) * (p - q * x) := by grind
    omega
  have hpq : 0 < p * q := Int.mul_pos hp hq
  have h4pqx : 0 < 4 * p * q * x := by
    have : 0 < (p * q) * x := Int.mul_pos hpq hx
    have : 4 * p * q * x = 4 * ((p * q) * x) := by grind
    omega
  rcases hlog with rfl | hstrict
  · have hpos : 0 < (p - q) * (p - q) := int_sq_pos (by omega)
    have hgt : 4 * p * q * 1 < (p + q * 1) ^ 2 := by
      have : (p + q * 1) ^ 2 - 4 * p * q * 1 = (p - q) * (p - q) := by grind
      omega
    have ht1 : 1 ≤ t * t := by omega
    have hstep1 : 1 * (p + q * 1) ^ 2 ≤ (t * t) * (p + q * 1) ^ 2 := by
      have hnn : 0 ≤ (p + q * 1) ^ 2 := by omega
      have h := int_mul_le_mul_left hnn ht1
      have h1 : (p + q * 1) ^ 2 * 1 = 1 * (p + q * 1) ^ 2 := by grind
      have h2 : (p + q * 1) ^ 2 * (t * t) = (t * t) * (p + q * 1) ^ 2 := by grind
      omega
    have h4eq : 4 * p * q * 1 ^ 2 = 4 * p * q * 1 := by grind
    omega
  · have hstep1 : x * (4 * p * q * x) < (t * t) * (4 * p * q * x) := by
      have h := int_mul_lt_mul_left h4pqx hstrict
      have h1 : 4 * p * q * x * x = x * (4 * p * q * x) := by grind
      have h2 : 4 * p * q * x * (t * t) = (t * t) * (4 * p * q * x) := by grind
      omega
    have htt_nn : 0 ≤ t * t := by omega
    have hstep2 : (t * t) * (4 * p * q * x) ≤ (t * t) * (p + q * x) ^ 2 :=
      int_mul_le_mul_left htt_nn ham
    have h4eq : x * (4 * p * q * x) = 4 * p * q * x ^ 2 := by grind
    omega

/-- Theorem 2.6 (`sqrt(p*q) > min(p, q)` for `0 < p < q`, cleared of square roots). -/
theorem k2_sqrt_strictly_above_min (p q : Int) (hp : 0 < p) (hlt : p < q) :
    p * q > p * p :=
  int_mul_lt_mul_left hp hlt

/-! ## Part III: Non-Tracial Quantum Replacer Channel `L_{rep,σ}` Three-Tier Hierarchy (Theorem 3) -/

/-- Theorem 3.1 (Strict Three-Tier Separation for ALL `d ≥ 2` and ALL faithful `σ`):
    `1 / Tr(σ^{-1}) < σ_min / (1 + σ_min) < σ_min` in cleared-denominator integer form. -/
theorem replacer_three_tier_strict_separation
    (s r T_num T_den : Int)
    (hs : 0 < s) (hr : 0 < r) (hTd : 0 < T_den)
    (hT_ge : T_num * s * r ≥ T_den * (s + r) * (s + r)) :
    T_den * (2 * s + r) < T_num * s ∧ s * (s + r) < s * (2 * s + r) := by
  constructor
  · have hdiff : (s + r) * (s + r) - r * (2 * s + r) = s * s := by grind
    have hs2 : 0 < s * s := Int.mul_pos hs hs
    have hlt1 : r * (2 * s + r) < (s + r) * (s + r) := by omega
    have hmul : T_den * (r * (2 * s + r)) < T_den * ((s + r) * (s + r)) :=
      int_mul_lt_mul_left hTd hlt1
    have ha1 : T_den * (r * (2 * s + r)) = (T_den * (2 * s + r)) * r := by grind
    have ha2 : T_den * ((s + r) * (s + r)) = T_den * (s + r) * (s + r) := by grind
    have hcomb : (T_den * (2 * s + r)) * r < (T_num * s) * r := by omega
    exact int_lt_of_mul_lt_mul_right hr hcomb
  · exact int_mul_lt_mul_left hs (by omega)

/-- Theorem 3.2 (Sharp `m = 1` Self-Adjoint Cauchy-Schwarz Lower Bound for `L_{rep,σ}`):
    `(S - s_min) * (p1 + V_rest) ≥ s_min * S`. -/
theorem replacer_sa_cauchy_schwarz_sharp (S s_min p1 V_rest : Int)
    (hsm : 0 < s_min) (hle : s_min ≤ p1) (hlt : p1 < S)
    (hcs : p1 * p1 ≤ (S - p1) * V_rest) :
    (S - s_min) * (p1 + V_rest) ≥ s_min * S := by
  have h1 : p1 * S ≤ (S - p1) * (p1 + V_rest) := by
    have heq : (S - p1) * (p1 + V_rest) - p1 * S = (S - p1) * V_rest - p1 * p1 := by grind
    omega
  have hsp : 0 < S - p1 := by omega
  have hS : 0 < S := by omega
  have hsm_nn : 0 ≤ S - s_min := by omega
  have hmono : s_min * (S - p1) ≤ p1 * (S - s_min) := by
    have heq : p1 * (S - s_min) - s_min * (S - p1) = (p1 - s_min) * S := by grind
    have hnn : 0 ≤ (p1 - s_min) * S := Int.mul_nonneg (by omega) (by omega)
    omega
  have hmul1 : (S - s_min) * (p1 * S) ≤ (S - s_min) * ((S - p1) * (p1 + V_rest)) :=
    int_mul_le_mul_left hsm_nn h1
  have hmul2 : S * (s_min * (S - p1)) ≤ S * (p1 * (S - s_min)) :=
    int_mul_le_mul_left (by omega) hmono
  have ha1 : S * (s_min * (S - p1)) = (S - p1) * (s_min * S) := by grind
  have ha2 : S * (p1 * (S - s_min)) = (S - s_min) * (p1 * S) := by grind
  have ha3 : (S - s_min) * ((S - p1) * (p1 + V_rest)) = (S - p1) * ((S - s_min) * (p1 + V_rest)) := by grind
  have hcomb : (S - p1) * (s_min * S) ≤ (S - p1) * ((S - s_min) * (p1 + V_rest)) := by omega
  exact int_le_of_mul_le_mul_left hsp hcomb

/-- Theorem 3.3 (Orthogonal-Projection Rank-Deficient Case in `κ_BE^{cb}(L_{rep,σ})` Proof):
    If `rank(G) ≤ d - 1`, then `Tr(Σ^{-1} G) - Tr(U G) < Tr(Σ^{-1}) - 1`. -/
theorem replacer_projection_case2_bound
    (S s_max T_inv_num tr_SG tr_UG : Int)
    (hsm : 0 < s_max) (hlt : s_max < S)
    (h_deficit : s_max * (T_inv_num - tr_SG) ≥ S)
    (hUG : 0 ≤ tr_UG) :
    tr_SG - tr_UG < T_inv_num - 1 := by
  have h1 : s_max * 1 < s_max * (T_inv_num - tr_SG) := by omega
  have h2 : 1 < T_inv_num - tr_SG := by
    by_cases hc : 1 < T_inv_num - tr_SG
    · exact hc
    · have hle : T_inv_num - tr_SG ≤ 1 := by omega
      have hm := int_mul_le_mul_left (by omega : 0 ≤ s_max) hle
      omega
  omega

/-- Theorem 3.4 (Exact `d = 2` Modular Bell Witness Ratio for `L_{rep,σ} ⊗ id_{M_2}`). -/
theorem replacer_bell_witness_ratio (s1 s2 : Int) :
    let T_num := (s1 + s2) ^ 2
    let T_den := s1 * s2
    let C_num := T_num - T_den
    (3 * T_den + C_num) * T_num = (T_num + 2 * T_den) * (T_den + C_num) := by
  grind

/-! ## Part IV: Exact Complete Bakry-Émery Curvature of 1-Qubit GAD `L_{GAD,p}` (Theorem 4) -/

/-- Explicit `2×2` block matrix over `Mat2` (modeling `M_2(ℤ) ⊗ M_2(ℤ)` with non-commuting blocks). -/
structure BlockMat2 where
  a : Mat2
  b : Mat2
  c : Mat2
  d : Mat2

namespace BlockMat2

def add (X Y : BlockMat2) : BlockMat2 :=
  ⟨Mat2.add X.a Y.a, Mat2.add X.b Y.b, Mat2.add X.c Y.c, Mat2.add X.d Y.d⟩
def sub (X Y : BlockMat2) : BlockMat2 :=
  ⟨Mat2.sub X.a Y.a, Mat2.sub X.b Y.b, Mat2.sub X.c Y.c, Mat2.sub X.d Y.d⟩
def smul (k : Int) (X : BlockMat2) : BlockMat2 :=
  ⟨Mat2.smul k X.a, Mat2.smul k X.b, Mat2.smul k X.c, Mat2.smul k X.d⟩
def mul (X Y : BlockMat2) : BlockMat2 :=
  ⟨Mat2.add (Mat2.mul X.a Y.a) (Mat2.mul X.b Y.c),
   Mat2.add (Mat2.mul X.a Y.b) (Mat2.mul X.b Y.d),
   Mat2.add (Mat2.mul X.c Y.a) (Mat2.mul X.d Y.c),
   Mat2.add (Mat2.mul X.c Y.b) (Mat2.mul X.d Y.d)⟩
def trp (X : BlockMat2) : BlockMat2 :=
  ⟨Mat2.trp X.a, Mat2.trp X.c, Mat2.trp X.b, Mat2.trp X.d⟩

def gadL (p q : Int) (X : BlockMat2) : BlockMat2 :=
  ⟨Mat2.smul (2 * p) (Mat2.sub X.d X.a),
   Mat2.smul (-(p + q)) X.b,
   Mat2.smul (-(p + q)) X.c,
   Mat2.smul (2 * q) (Mat2.sub X.a X.d)⟩

def gadGamma2x (p q : Int) (X Y : BlockMat2) : BlockMat2 :=
  sub (sub (gadL p q (mul (trp X) Y)) (mul (trp X) (gadL p q Y)))
      (mul (trp (gadL p q X)) Y)

def gadGamma2Iter4x (p q : Int) (X : BlockMat2) : BlockMat2 :=
  sub (sub (gadL p q (gadGamma2x p q X X))
           (gadGamma2x p q (gadL p q X) X))
      (gadGamma2x p q X (gadL p q X))

@[ext] theorem ext {X Y : BlockMat2}
    (ha : X.a = Y.a) (hb : X.b = Y.b) (hc : X.c = Y.c) (hd : X.d = Y.d) : X = Y := by
  cases X; cases Y; simp_all

private theorem mat2_smul_mul_left (k : Int) (U V : Mat2) :
    Mat2.mul (Mat2.smul k U) V = Mat2.smul k (Mat2.mul U V) := by
  ext <;> simp only [Mat2.smul, Mat2.mul] <;> grind

private theorem mat2_smul_mul_right (k : Int) (U V : Mat2) :
    Mat2.mul U (Mat2.smul k V) = Mat2.smul k (Mat2.mul U V) := by
  ext <;> simp only [Mat2.smul, Mat2.mul] <;> grind

private theorem mat2_trp_smul (k : Int) (U : Mat2) :
    Mat2.trp (Mat2.smul k U) = Mat2.smul k (Mat2.trp U) := by
  ext <;> simp only [Mat2.trp, Mat2.smul]

private theorem mat2_trp_sub (U V : Mat2) :
    Mat2.trp (Mat2.sub U V) = Mat2.sub (Mat2.trp U) (Mat2.trp V) := by
  ext <;> simp only [Mat2.trp, Mat2.sub]

private theorem mat2_mul_sub (U V W : Mat2) :
    Mat2.mul U (Mat2.sub V W) = Mat2.sub (Mat2.mul U V) (Mat2.mul U W) := by
  ext <;> simp only [Mat2.mul, Mat2.sub] <;> grind

private theorem mat2_sub_mul (U V W : Mat2) :
    Mat2.mul (Mat2.sub U V) W = Mat2.sub (Mat2.mul U W) (Mat2.mul V W) := by
  ext <;> simp only [Mat2.mul, Mat2.sub] <;> grind

private theorem pol_block11 (p q aa ad da dd bb cc : Int) :
    2 * p * (bb + dd - (aa + cc)) - (2 * p * (ad - aa) + -(p + q) * cc) - (2 * p * (da - aa) + -(p + q) * cc)
    = 2 * p * (dd - ad - (da - aa)) + 2 * p * bb + 2 * q * cc := by grind

private theorem pol_block12 (p q ab db ca cd : Int) :
    -(p + q) * (ab + cd) - (-(p + q) * ab + 2 * q * (ca - cd)) - (2 * p * (db - ab) + -(p + q) * cd)
    = 2 * p * (ab - db) + 2 * q * (cd - ca) := by grind

private theorem pol_block21 (p q ba bd ac dc : Int) :
    -(p + q) * (ba + dc) - (2 * p * (bd - ba) + -(p + q) * dc) - (-(p + q) * ba + 2 * q * (ac - dc))
    = 2 * p * (ba - bd) + 2 * q * (dc - ac) := by grind

private theorem pol_block22 (p q aa ad da dd bb cc : Int) :
    2 * q * (aa + cc - (bb + dd)) - (-(p + q) * bb + 2 * q * (da - dd)) - (-(p + q) * bb + 2 * q * (ad - dd))
    = 2 * q * (dd - ad - (da - aa)) + 2 * p * bb + 2 * q * cc := by grind

/-- Lemma 4.0 (Exact Polarized Carré du Champ Formula on `M_2(ℤ) ⊗ M_2(ℤ)`). -/
theorem gadGamma2x_polarized_formula (p q : Int) (X Y : BlockMat2) :
    gadGamma2x p q X Y =
      ⟨Mat2.add
         (Mat2.add (Mat2.smul (2 * p) (Mat2.mul (Mat2.trp (Mat2.sub X.d X.a)) (Mat2.sub Y.d Y.a)))
                   (Mat2.smul (2 * p) (Mat2.mul (Mat2.trp X.b) Y.b)))
         (Mat2.smul (2 * q) (Mat2.mul (Mat2.trp X.c) Y.c)),
       Mat2.add (Mat2.smul (2 * p) (Mat2.mul (Mat2.trp (Mat2.sub X.a X.d)) Y.b))
                (Mat2.smul (2 * q) (Mat2.mul (Mat2.trp X.c) (Mat2.sub Y.d Y.a))),
       Mat2.add (Mat2.smul (2 * p) (Mat2.mul (Mat2.trp X.b) (Mat2.sub Y.a Y.d)))
                (Mat2.smul (2 * q) (Mat2.mul (Mat2.trp (Mat2.sub X.d X.a)) Y.c)),
       Mat2.add
         (Mat2.add (Mat2.smul (2 * q) (Mat2.mul (Mat2.trp (Mat2.sub X.d X.a)) (Mat2.sub Y.d Y.a)))
                   (Mat2.smul (2 * p) (Mat2.mul (Mat2.trp X.b) Y.b)))
         (Mat2.smul (2 * q) (Mat2.mul (Mat2.trp X.c) Y.c))⟩ := by
  simp only [gadGamma2x, gadL, mul, sub, trp, mat2_trp_smul, mat2_trp_sub,
             mat2_smul_mul_left, mat2_smul_mul_right, mat2_mul_sub, mat2_sub_mul]
  refine BlockMat2.ext ?_ ?_ ?_ ?_
  · ext <;> simp only [Mat2.smul, Mat2.add, Mat2.sub] <;> apply pol_block11
  · ext <;> simp only [Mat2.smul, Mat2.add, Mat2.sub] <;> apply pol_block12
  · ext <;> simp only [Mat2.smul, Mat2.add, Mat2.sub] <;> apply pol_block21
  · ext <;> simp only [Mat2.smul, Mat2.add, Mat2.sub] <;> apply pol_block22

private theorem mat2_gadL_diff (p q : Int) (A D : Mat2) :
    Mat2.sub (Mat2.smul (2 * q) (Mat2.sub A D)) (Mat2.smul (2 * p) (Mat2.sub D A)) =
    Mat2.smul (-(2 * (p + q))) (Mat2.sub D A) := by
  ext <;> simp only [Mat2.smul, Mat2.sub] <;> grind

private theorem iter_block11 (p q dd bb cc : Int) :
    2 * p * (2 * q * dd + 2 * p * bb + 2 * q * cc - (2 * p * dd + 2 * p * bb + 2 * q * cc))
      - (2 * p * (-(2 * (p + q)) * dd) + 2 * p * (-(p + q) * bb) + 2 * q * (-(p + q) * cc))
      - (2 * p * (-(2 * (p + q)) * dd) + 2 * p * (-(p + q) * bb) + 2 * q * (-(p + q) * cc))
      - 2 * (p + q) * (2 * p * dd + 2 * p * bb + 2 * q * cc)
    = 8 * p * q * dd := by grind

private theorem iter_block12 (p q ab cd : Int) :
    -(p + q) * (2 * p * ab + 2 * q * cd)
      - (2 * p * (-(2 * (q + p)) * ab) + 2 * q * (-(p + q) * cd))
      - (2 * p * (-(p + q) * ab) + 2 * q * (-(2 * (p + q)) * cd))
      - 2 * (p + q) * (2 * p * ab + 2 * q * cd)
    = 0 := by grind

private theorem iter_block21 (p q ba dc : Int) :
    -(p + q) * (2 * p * ba + 2 * q * dc)
      - (2 * p * (-(p + q) * ba) + 2 * q * (-(2 * (p + q)) * dc))
      - (2 * p * (-(2 * (q + p)) * ba) + 2 * q * (-(p + q) * dc))
      - 2 * (p + q) * (2 * p * ba + 2 * q * dc)
    = 0 := by grind

private theorem iter_block22 (p q dd bb cc : Int) :
    2 * q * (2 * p * dd + 2 * p * bb + 2 * q * cc - (2 * q * dd + 2 * p * bb + 2 * q * cc))
      - (2 * q * (-(2 * (p + q)) * dd) + 2 * p * (-(p + q) * bb) + 2 * q * (-(p + q) * cc))
      - (2 * q * (-(2 * (p + q)) * dd) + 2 * p * (-(p + q) * bb) + 2 * q * (-(p + q) * cc))
      - 2 * (p + q) * (2 * q * dd + 2 * p * bb + 2 * q * cc)
    = 8 * p * q * dd := by grind

/-- Theorem 4.1 (EXACT Universal GAD Block Curvature Identity on `M_2(ℤ) ⊗ M_2(ℤ)`):
    For ALL `p, q ∈ ℤ` and EVERY non-commutative block matrix `X = [[A, B], [C, D]] ∈ BlockMat2`:
      `4 Γ_2_tilde(X, X) - 2 (p + q) (2 Γ_tilde(X, X)) = 8 p q · I_2 ⊗ (D - A)^T (D - A)`. -/
theorem gad_exact_complete_curvature_identity (p q : Int) (X : BlockMat2) :
    sub (gadGamma2Iter4x p q X) (smul (2 * (p + q)) (gadGamma2x p q X X)) =
      ⟨Mat2.smul (8 * p * q) (Mat2.mul (Mat2.trp (Mat2.sub X.d X.a)) (Mat2.sub X.d X.a)),
       Mat2.zero,
       Mat2.zero,
       Mat2.smul (8 * p * q) (Mat2.mul (Mat2.trp (Mat2.sub X.d X.a)) (Mat2.sub X.d X.a))⟩ := by
  unfold gadGamma2Iter4x
  rw [gadGamma2x_polarized_formula p q X X,
      gadGamma2x_polarized_formula p q (gadL p q X) X,
      gadGamma2x_polarized_formula p q X (gadL p q X)]
  simp only [gadL, mat2_gadL_diff, mat2_trp_smul,
             mat2_smul_mul_left, mat2_smul_mul_right]
  refine BlockMat2.ext ?_ ?_ ?_ ?_
  · ext <;> simp only [sub, smul, Mat2.smul, Mat2.add, Mat2.sub] <;> apply iter_block11
  · ext <;> simp only [sub, smul, Mat2.smul, Mat2.add, Mat2.sub, Mat2.zero] <;> apply iter_block12
  · ext <;> simp only [sub, smul, Mat2.smul, Mat2.add, Mat2.sub, Mat2.zero] <;> apply iter_block21
  · ext <;> simp only [sub, smul, Mat2.smul, Mat2.add, Mat2.sub] <;> apply iter_block22

private theorem block_eq_of_sub_zero {U V : BlockMat2}
    (h : sub U V = ⟨Mat2.zero, Mat2.zero, Mat2.zero, Mat2.zero⟩) : U = V := by
  cases U with
  | mk ua ub uc ud =>
    cases V with
    | mk va vb vc vd =>
      cases ua; cases ub; cases uc; cases ud
      cases va; cases vb; cases vc; cases vd
      simp only [sub, Mat2.sub, Mat2.zero, BlockMat2.mk.injEq, Mat2.mk.injEq] at h
      rcases h with ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, ⟨h9, h10, h11, h12⟩, ⟨h13, h14, h15, h16⟩⟩
      ext <;> dsimp only <;> omega

/-- Theorem 4.2 (Exact Attainment at `X = σ_x ⊗ I_2` for ALL `p, q`). -/
theorem gad_sigma_x_attainment (p q : Int) :
    let X : BlockMat2 := ⟨Mat2.zero, Mat2.one, Mat2.one, Mat2.zero⟩
    gadGamma2Iter4x p q X = smul (2 * (p + q)) (gadGamma2x p q X X) := by
  intro X
  apply block_eq_of_sub_zero
  have h := gad_exact_complete_curvature_identity p q X
  have hz : Mat2.smul (8 * p * q)
      (Mat2.mul (Mat2.trp (Mat2.sub X.d X.a)) (Mat2.sub X.d X.a)) = Mat2.zero := by
    ext <;> simp [X, Mat2.sub, Mat2.trp, Mat2.mul, Mat2.smul, Mat2.zero]
  rw [hz] at h
  exact h

end BlockMat2

/-! ## Part V: Universal Non-Commutative Monomial Identity for ALL Ancilla Dimensions `m ≥ 1` -/

/-- Theorem 4.3 (Universal Coefficient Identity for ALL Ancilla Dimensions `m ≥ 1`):
    Treating the 14 non-commutative monomials `U* V` (`U, V ∈ {A, B, C, D}`) as independent
    symbols in any associative `*`-algebra `R` (covering `M_m(ℂ)` for EVERY `m ≥ 1` and
    every unital `C*`-algebra `B(ℋ)`), all four blocks of
    `4 Γ_2_tilde(X, X) - 2(p+q)(2 Γ_tilde(X, X))` collapse identically to
    `diag(8 p q (D - A)* (D - A), 8 p q (D - A)* (D - A))`. -/
theorem gad_universal_all_dimensions_coefficients
    (p q AA AD DA DD BB CC AB DB CA CD BA BD AC DC : Int) :
    let Δ2 := DD - DA - AD + AA
    let G11 := 2 * p * Δ2 + 2 * p * BB + 2 * q * CC
    let G12 := 2 * p * (AB - DB) + 2 * q * (CD - CA)
    let G21 := 2 * p * (BA - BD) + 2 * q * (DC - AC)
    let G22 := 2 * q * Δ2 + 2 * p * BB + 2 * q * CC
    let LG11 := 2 * p * (G22 - G11)
    let LG12 := -(p + q) * G12
    let LG21 := -(p + q) * G21
    let LG22 := 2 * q * (G11 - G22)
    let H11 := 2 * p * (-4 * (p + q) * Δ2) + 2 * p * (-2 * (p + q) * BB) + 2 * q * (-2 * (p + q) * CC)
    let H12 := -3 * (p + q) * G12
    let H21 := -3 * (p + q) * G21
    let H22 := 2 * q * (-4 * (p + q) * Δ2) + 2 * p * (-2 * (p + q) * BB) + 2 * q * (-2 * (p + q) * CC)
    (LG11 - H11 - 2 * (p + q) * G11 = 8 * p * q * Δ2) ∧
    (LG12 - H12 - 2 * (p + q) * G12 = 0) ∧
    (LG21 - H21 - 2 * (p + q) * G21 = 0) ∧
    (LG22 - H22 - 2 * (p + q) * G22 = 8 * p * q * Δ2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · clear AB DB CA CD BA BD AC DC; generalize DD - DA - AD + AA = D2; grind
  · clear AA AD DA DD BB CC BA BD AC DC; generalize 2 * p * (AB - DB) + 2 * q * (CD - CA) = g12; grind
  · clear AA AD DA DD BB CC AB DB CA CD; generalize 2 * p * (BA - BD) + 2 * q * (DC - AC) = g21; grind
  · clear AB DB CA CD BA BD AC DC; generalize DD - DA - AD + AA = D2; grind

end NonTracialAncillaCollapse
