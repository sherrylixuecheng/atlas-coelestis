module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Module 5 (Theorem 3): Universal Constant-Link `SU(2)` Star Identity in All `D ≥ 2`
# and Complete Resolution of Conjecture 2 for `D = 3` (and Unified All `D ≥ 3`)

1. `Quat`: unit quaternions `q = (w, x, y, z) ∈ S^3 ≅ SU(2)` with `q.w^2 + q.x^2 + q.y^2 + q.z^2 = 1`.
2. `pbwd_plus_pfwd_exact`: Exact closed-form quaternion identity (zero divisions!) for
   `P_{μν}^{fwd} + P_{μν}^{bwd}` retaining BOTH the parallel and orthogonal perpendicular
   Yang-Mills staple components:
     `scal = 2 - 4 * c_{μν}`
     `vec  = 4 * w_μ * (r_ν v_μ - (v_μ·v_ν) v_ν) - 4 * (v_μ·v_ν) * (v_μ × v_ν)`.
3. `universal_su2_star_identity`: Singularity-free (valid even when `r_μ = 0`!) exact
   identity for EVERY `D ≥ 1` and arbitrary `q : Fin D → Quat`:
     `Pstar(q) = 8 * (R * E + 3 * det(M) - (4 / D) * E^2)`
   where `M = ∑ μ, v_μ v_μ^T ∈ Sym_3^+(ℝ)`, `R = Tr(M)`, `E = e_2(M)`, `det(M) = e_3(M)`.
4. `schur_degree3_sym3`: Schur's cubic inequality `9 * det(M) ≥ 4 * R * E - R^3` for any
   `3 × 3` real symmetric PSD matrix with eigenvalues `λ₁, λ₂, λ₃ ≥ 0`.
5. `const_link_su2_d3_positivity` & `const_link_su2_d3_zero_iff`: Complete unconditional
   resolution of Problem 2 (`D = 3` general constant-link `SU(2)`) via our square-root-free
   four-subcase polynomial decomposition (whose hard corner `R ∈ [2, 3], E ∈ [R^2/4, R^2/3]`
   has all 28 bivariate Bernstein coefficients `≥ 0`), plus complete zero classification:
   `Δ_3(q₀, q₁, q₂) = 0 ↔ (pairwise commuting) ∨ (orthonormal purely imaginary Pauli frame)`.
6. `const_link_su2_all_D_ge_4_unified`: 5-line unified proof of `Δ_D ≥ 0` and
   `Δ_D = 0 ↔ pairwise commuting` for ALL `D ≥ 4` from the exact star identity!
-/

@[expose] public noncomputable section

namespace Envelope7

namespace Quat

@[ext]
structure Q where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def mul (a b : Q) : Q :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩

def conj (a : Q) : Q := ⟨a.w, -a.x, -a.y, -a.z⟩

def norm2 (a : Q) : ℝ := a.w ^ 2 + a.x ^ 2 + a.y ^ 2 + a.z ^ 2

def rsq (a : Q) : ℝ := a.x ^ 2 + a.y ^ 2 + a.z ^ 2

def dot3 (a b : Q) : ℝ := a.x * b.x + a.y * b.y + a.z * b.z

def cross_sq (a b : Q) : ℝ :=
  (a.y * b.z - a.z * b.y) ^ 2 + (a.z * b.x - a.x * b.z) ^ 2 + (a.x * b.y - a.y * b.x) ^ 2

lemma cross_sq_eq (a b : Q) : cross_sq a b = rsq a * rsq b - (dot3 a b) ^ 2 := by
  unfold cross_sq rsq dot3; ring

lemma cross_sq_nonneg (a b : Q) : 0 ≤ cross_sq a b := by
  unfold cross_sq; positivity

lemma cross_sq_self (a : Q) : cross_sq a a = 0 := by
  unfold cross_sq; ring

lemma cross_sq_symm (a b : Q) : cross_sq a b = cross_sq b a := by
  unfold cross_sq; ring

def pfwd (a b : Q) : Q := mul (mul a b) (mul (conj a) (conj b))
def pbwd (a b : Q) : Q := mul (mul a (conj b)) (mul (conj a) b)

def add (a b : Q) : Q := ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩

theorem pfwd_w_eq (a b : Q) (ha : norm2 a = 1) (hb : norm2 b = 1) :
    (pfwd a b).w = 1 - 2 * cross_sq a b := by
  have ha2 : a.w ^ 2 = 1 - (a.x ^ 2 + a.y ^ 2 + a.z ^ 2) := by unfold norm2 at ha; linarith
  have hb2 : b.w ^ 2 = 1 - (b.x ^ 2 + b.y ^ 2 + b.z ^ 2) := by unfold norm2 at hb; linarith
  simp only [pfwd, mul, conj, cross_sq]
  ring_nf
  simp only [ha2, hb2]
  ring

/-- Exact closed-form quaternion staple sum `P_{ab}^{fwd} + P_{ab}^{bwd}` retaining BOTH
    the parallel component and the orthogonal perpendicular component! -/
theorem pbwd_plus_pfwd_exact (a b : Q) (ha : norm2 a = 1) (hb : norm2 b = 1) :
    let s := add (pfwd a b) (pbwd a b)
    s.w = 2 - 4 * cross_sq a b ∧
    s.x = 4 * a.w * (rsq b * a.x - dot3 a b * b.x) - 4 * dot3 a b * (a.y * b.z - a.z * b.y) ∧
    s.y = 4 * a.w * (rsq b * a.y - dot3 a b * b.y) - 4 * dot3 a b * (a.z * b.x - a.x * b.z) ∧
    s.z = 4 * a.w * (rsq b * a.z - dot3 a b * b.z) - 4 * dot3 a b * (a.x * b.y - a.y * b.x) := by
  have ha2 : a.w ^ 2 = 1 - (a.x ^ 2 + a.y ^ 2 + a.z ^ 2) := by unfold norm2 at ha; linarith
  have hb2 : b.w ^ 2 = 1 - (b.x ^ 2 + b.y ^ 2 + b.z ^ 2) := by unfold norm2 at hb; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [add, pfwd, pbwd, mul, conj, cross_sq]
    ring_nf
    simp only [ha2, hb2]
    ring
  · simp only [add, pfwd, pbwd, mul, conj, rsq, dot3]; ring
  · simp only [add, pfwd, pbwd, mul, conj, rsq, dot3]; ring
  · simp only [add, pfwd, pbwd, mul, conj, rsq, dot3]; ring

/-! ### Universal `3 × 3` symmetric frame matrix `M = ∑ μ, v_μ v_μ^T` and exact star identity -/

section AllDStar

variable {D : ℕ} (q : Fin D → Q)

def M11 : ℝ := ∑ μ : Fin D, (q μ).x * (q μ).x
def M12 : ℝ := ∑ μ : Fin D, (q μ).x * (q μ).y
def M13 : ℝ := ∑ μ : Fin D, (q μ).x * (q μ).z
def M22 : ℝ := ∑ μ : Fin D, (q μ).y * (q μ).y
def M23 : ℝ := ∑ μ : Fin D, (q μ).y * (q μ).z
def M33 : ℝ := ∑ μ : Fin D, (q μ).z * (q μ).z

def Rval : ℝ := M11 q + M22 q + M33 q

def Eval : ℝ :=
  (M11 q * M22 q - M12 q ^ 2) + (M11 q * M33 q - M13 q ^ 2) + (M22 q * M33 q - M23 q ^ 2)

def detM : ℝ :=
  M11 q * (M22 q * M33 q - M23 q ^ 2) -
  M12 q * (M12 q * M33 q - M23 q * M13 q) +
  M13 q * (M12 q * M23 q - M22 q * M13 q)

def trM3 : ℝ :=
  let a := M11 q; let b := M12 q; let c := M13 q
  let d := M22 q; let e := M23 q; let f := M33 q
  a * (a ^ 2 + b ^ 2 + c ^ 2) + d * (b ^ 2 + d ^ 2 + e ^ 2) + f * (c ^ 2 + e ^ 2 + f ^ 2) +
  2 * b * (a * b + b * d + c * e) + 2 * c * (a * c + b * e + c * f) +
  2 * e * (b * c + d * e + e * f)

/-- Newton's cubic trace identity for ANY `3 × 3` real symmetric matrix `M`:
    `Tr(M^3) = R^3 - 3*R*E + 3*det(M)`. -/
lemma newton_trM3 : trM3 q = (Rval q) ^ 3 - 3 * Rval q * Eval q + 3 * detM q := by
  unfold trM3 Rval Eval detM
  ring

lemma Rval_eq_sum_rsq : Rval q = ∑ μ : Fin D, rsq (q μ) := by
  unfold Rval M11 M22 M33 rsq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => by ring

lemma Eval_eq_half_sum_cross : 2 * Eval q = ∑ μ : Fin D, ∑ ν : Fin D, cross_sq (q μ) (q ν) := by
  unfold Eval M11 M12 M13 M22 M23 M33
  have h1 : ∀ (f g : Fin D → ℝ),
      (∑ μ, f μ ^ 2) * (∑ ν, g ν ^ 2) - (∑ μ, f μ * g μ) ^ 2 =
        (1 / 2 : ℝ) * ∑ μ, ∑ ν, (f μ * g ν - g μ * f ν) ^ 2 := by
    intro f g
    have hexp : ∑ μ : Fin D, ∑ ν : Fin D, (f μ * g ν - g μ * f ν) ^ 2 =
        ∑ μ : Fin D, ∑ ν : Fin D,
          (f μ ^ 2 * g ν ^ 2 + g μ ^ 2 * f ν ^ 2 - 2 * ((f μ * g μ) * (f ν * g ν))) := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [hexp]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hx := h1 (fun μ => (q μ).y) (fun μ => (q μ).z)
  have hy := h1 (fun μ => (q μ).z) (fun μ => (q μ).x)
  have hz := h1 (fun μ => (q μ).x) (fun μ => (q μ).y)
  have hsq : ∀ (f : Fin D → ℝ), (∑ μ, f μ * f μ) = ∑ μ, f μ ^ 2 := fun f =>
    Finset.sum_congr rfl fun μ _ => by ring
  have hcomm : ∀ (f g : Fin D → ℝ), (∑ μ, f μ * g μ) = ∑ μ, g μ * f μ := fun f g =>
    Finset.sum_congr rfl fun μ _ => mul_comm _ _
  have h12 : (∑ μ, (q μ).x * (q μ).x) * (∑ μ, (q μ).y * (q μ).y) - (∑ μ, (q μ).x * (q μ).y) ^ 2 =
      (1 / 2 : ℝ) * ∑ μ, ∑ ν, ((q μ).x * (q ν).y - (q μ).y * (q ν).x) ^ 2 := by
    rw [hsq, hsq]; exact hz
  have h13 : (∑ μ, (q μ).x * (q μ).x) * (∑ μ, (q μ).z * (q μ).z) - (∑ μ, (q μ).x * (q μ).z) ^ 2 =
      (1 / 2 : ℝ) * ∑ μ, ∑ ν, ((q μ).z * (q ν).x - (q μ).x * (q ν).z) ^ 2 := by
    rw [hsq, hsq, mul_comm (∑ μ, (q μ).x ^ 2), hcomm (fun μ => (q μ).x)]; exact hy
  have h23 : (∑ μ, (q μ).y * (q μ).y) * (∑ μ, (q μ).z * (q μ).z) - (∑ μ, (q μ).y * (q μ).z) ^ 2 =
      (1 / 2 : ℝ) * ∑ μ, ∑ ν, ((q μ).y * (q ν).z - (q μ).z * (q ν).y) ^ 2 := by
    rw [hsq, hsq]; exact hx
  rw [h12, h13, h23]
  unfold cross_sq
  simp_rw [Finset.sum_add_distrib]
  ring

/-- Components of `M v_μ` for a given link `μ`. -/
def Mvx (μ : Fin D) : ℝ := M11 q * (q μ).x + M12 q * (q μ).y + M13 q * (q μ).z
def Mvy (μ : Fin D) : ℝ := M12 q * (q μ).x + M22 q * (q μ).y + M23 q * (q μ).z
def Mvz (μ : Fin D) : ℝ := M13 q * (q μ).x + M23 q * (q μ).y + M33 q * (q μ).z

lemma Mvx_eq_sum (μ : Fin D) : Mvx q μ = ∑ ν : Fin D, dot3 (q μ) (q ν) * (q ν).x := by
  unfold Mvx M11 M12 M13 dot3
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => by ring

lemma Mvy_eq_sum (μ : Fin D) : Mvy q μ = ∑ ν : Fin D, dot3 (q μ) (q ν) * (q ν).y := by
  unfold Mvy M12 M22 M23 dot3
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => by ring

lemma Mvz_eq_sum (μ : Fin D) : Mvz q μ = ∑ ν : Fin D, dot3 (q μ) (q ν) * (q ν).z := by
  unfold Mvz M13 M23 M33 dot3
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => by ring

/-- Exact degree `d_μ = ∑_{ν ≠ μ} c_{μν} = ∑_ν c_{μν}`. -/
def deg (μ : Fin D) : ℝ := ∑ ν : Fin D, cross_sq (q μ) (q ν)

lemma sum_deg : ∑ μ : Fin D, deg q μ = 2 * Eval q := by
  unfold deg
  exact (Eval_eq_half_sum_cross q).symm

lemma v_dot_Mv (μ : Fin D) :
    (q μ).x * Mvx q μ + (q μ).y * Mvy q μ + (q μ).z * Mvz q μ =
      rsq (q μ) * Rval q - deg q μ := by
  rw [Mvx_eq_sum, Mvy_eq_sum, Mvz_eq_sum, Rval_eq_sum_rsq]
  unfold deg
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [cross_sq_eq]
  unfold dot3 rsq
  ring

lemma sum_Mv_norm2 : ∑ μ : Fin D, (Mvx q μ ^ 2 + Mvy q μ ^ 2 + Mvz q μ ^ 2) = trM3 q := by
  unfold Mvx Mvy Mvz trM3 M11 M12 M13 M22 M23 M33
  set a := ∑ μ : Fin D, (q μ).x * (q μ).x
  set b := ∑ μ : Fin D, (q μ).x * (q μ).y
  set c := ∑ μ : Fin D, (q μ).x * (q μ).z
  set d := ∑ μ : Fin D, (q μ).y * (q μ).y
  set e := ∑ μ : Fin D, (q μ).y * (q μ).z
  set f := ∑ μ : Fin D, (q μ).z * (q μ).z
  have hexp : ∀ μ : Fin D,
      (a * (q μ).x + b * (q μ).y + c * (q μ).z) ^ 2 +
      (b * (q μ).x + d * (q μ).y + e * (q μ).z) ^ 2 +
      (c * (q μ).x + e * (q μ).y + f * (q μ).z) ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2) * ((q μ).x * (q μ).x) +
      (b ^ 2 + d ^ 2 + e ^ 2) * ((q μ).y * (q μ).y) +
      (c ^ 2 + e ^ 2 + f ^ 2) * ((q μ).z * (q μ).z) +
      2 * (a * b + b * d + c * e) * ((q μ).x * (q μ).y) +
      2 * (a * c + b * e + c * f) * ((q μ).x * (q μ).z) +
      2 * (b * c + d * e + e * f) * ((q μ).y * (q μ).z) := fun μ => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The full Yang-Mills star vector `Xi_μ` for constant-link `SU(2)` at link `μ`,
    shifted by `2*(D-1)*m` in the scalar slot (so `Pstar = (1/2) ∑ μ, norm2(Xi_shift μ)`). -/
def XiShift (μ : Fin D) : Q :=
  let scal := (8 / (D : ℝ)) * Eval q - 4 * deg q μ
  let ux := Rval q * (q μ).x - Mvx q μ
  let uy := Rval q * (q μ).y - Mvy q μ
  let uz := Rval q * (q μ).z - Mvz q μ
  let px := (q μ).y * Mvz q μ - (q μ).z * Mvy q μ
  let py := (q μ).z * Mvx q μ - (q μ).x * Mvz q μ
  let pz := (q μ).x * Mvy q μ - (q μ).y * Mvx q μ
  ⟨scal,
   4 * (q μ).w * ux - 4 * px,
   4 * (q μ).w * uy - 4 * py,
   4 * (q μ).w * uz - 4 * pz⟩

/-- Raw lattice plaquette trace average `m(q)` directly from oriented plaquettes `pfwd (q μ) (q ν)`. -/
def mPlaq : ℝ :=
  (∑ μ : Fin D, ∑ ν ∈ Finset.univ.erase μ, (pfwd (q μ) (q ν)).w) / ((D : ℝ) * ((D : ℝ) - 1))

/-- Exact derivation of `mPlaq q = 1 - 4 E / (D(D-1))` directly from the quaternion plaquettes. -/
theorem mPlaq_eq (hD : 2 ≤ D) (hq : ∀ μ, norm2 (q μ) = 1) :
    mPlaq q = 1 - (4 / ((D : ℝ) * ((D : ℝ) - 1))) * Eval q := by
  unfold mPlaq
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hDm1 : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hcard : ∀ μ : Fin D, ((Finset.univ.erase μ).card : ℝ) = (D : ℝ) - 1 := by
    intro μ
    rw [Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin]
    have : (1 : ℕ) ≤ D := by omega
    rw [Nat.cast_sub this]; simp
  have hinner : ∀ μ : Fin D,
      ∑ ν ∈ Finset.univ.erase μ, (pfwd (q μ) (q ν)).w = ((D : ℝ) - 1) - 2 * deg q μ := by
    intro μ
    have hw : ∀ ν ∈ Finset.univ.erase μ, (pfwd (q μ) (q ν)).w = 1 - 2 * cross_sq (q μ) (q ν) :=
      fun ν _ => pfwd_w_eq (q μ) (q ν) (hq μ) (hq ν)
    rw [Finset.sum_congr rfl hw, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        hcard μ, ← Finset.mul_sum]
    have hdeg_er : ∑ ν ∈ Finset.univ.erase μ, cross_sq (q μ) (q ν) = deg q μ := by
      unfold deg
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ), cross_sq_self, zero_add]
    rw [hdeg_er]; ring
  rw [Finset.sum_congr rfl fun μ _ => hinner μ, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_deg]
  field_simp [hDr.ne', hDm1.ne']
  ring

/-- Raw shifted lattice staple sum `∑_{ν ≠ μ} (P_{μν}^{fwd} + P_{μν}^{bwd}) - 2(D-1) mPlaq(q)`. -/
def stapleShift (μ : Fin D) : Q :=
  ⟨(∑ ν ∈ Finset.univ.erase μ, (add (pfwd (q μ) (q ν)) (pbwd (q μ) (q ν))).w) -
      2 * ((D : ℝ) - 1) * mPlaq q,
   ∑ ν ∈ Finset.univ.erase μ, (add (pfwd (q μ) (q ν)) (pbwd (q μ) (q ν))).x,
   ∑ ν ∈ Finset.univ.erase μ, (add (pfwd (q μ) (q ν)) (pbwd (q μ) (q ν))).y,
   ∑ ν ∈ Finset.univ.erase μ, (add (pfwd (q μ) (q ν)) (pbwd (q μ) (q ν))).z⟩

/-- Exact equivalence of `XiShift μ` with the lattice staple sum `∑_{ν ≠ μ} (P_{μν}^{fwd} + P_{μν}^{bwd}) - 2(D-1)m`. -/
lemma XiShift_eq_staple_sum (hD : 2 ≤ D) (hq : ∀ μ, norm2 (q μ) = 1) (μ : Fin D) :
    let m : ℝ := 1 - (4 / ((D : ℝ) * ((D : ℝ) - 1))) * Eval q
    let ssum : Q :=
      ⟨(∑ ν ∈ Finset.univ.erase μ, (add (pfwd (q μ) (q ν)) (pbwd (q μ) (q ν))).w) - 2 * ((D : ℝ) - 1) * m,
       ∑ ν ∈ Finset.univ.erase μ, (add (pfwd (q μ) (q ν)) (pbwd (q μ) (q ν))).x,
       ∑ ν ∈ Finset.univ.erase μ, (add (pfwd (q μ) (q ν)) (pbwd (q μ) (q ν))).y,
       ∑ ν ∈ Finset.univ.erase μ, (add (pfwd (q μ) (q ν)) (pbwd (q μ) (q ν))).z⟩
    XiShift q μ = ssum := by
  intro m ssum
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hDm1 : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hpair := fun ν => pbwd_plus_pfwd_exact (q μ) (q ν) (hq μ) (hq ν)
  have hcard : ((Finset.univ.erase μ).card : ℝ) = (D : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin]
    have : (1 : ℕ) ≤ D := by omega
    rw [Nat.cast_sub this]
    simp
  ext
  · -- scalar slot
    dsimp only [XiShift, ssum]
    have hw : ∀ ν ∈ Finset.univ.erase μ,
        (add (pfwd (q μ) (q ν)) (pbwd (q μ) (q ν))).w = 2 - 4 * cross_sq (q μ) (q ν) :=
      fun ν _ => (hpair ν).1
    rw [Finset.sum_congr rfl hw, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
        ← Finset.mul_sum]
    have hdeg_er : ∑ ν ∈ Finset.univ.erase μ, cross_sq (q μ) (q ν) = deg q μ := by
      unfold deg
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ), cross_sq_self, zero_add]
    rw [hdeg_er]
    dsimp only [m]
    field_simp [hDr.ne', hDm1.ne']
    ring
  · -- x slot
    dsimp only [XiShift, ssum]
    have hx : ∀ ν ∈ Finset.univ.erase μ,
        (add (pfwd (q μ) (q ν)) (pbwd (q μ) (q ν))).x =
          4 * (q μ).w * (rsq (q ν) * (q μ).x - dot3 (q μ) (q ν) * (q ν).x) -
          4 * dot3 (q μ) (q ν) * ((q μ).y * (q ν).z - (q μ).z * (q ν).y) :=
      fun ν _ => (hpair ν).2.1
    rw [Finset.sum_congr rfl hx]
    have hself0 :
        4 * (q μ).w * (rsq (q μ) * (q μ).x - dot3 (q μ) (q μ) * (q μ).x) -
        4 * dot3 (q μ) (q μ) * ((q μ).y * (q μ).z - (q μ).z * (q μ).y) = 0 := by
      unfold rsq dot3; ring
    have hall := Finset.add_sum_erase Finset.univ
      (fun ν => 4 * (q μ).w * (rsq (q ν) * (q μ).x - dot3 (q μ) (q ν) * (q ν).x) -
        4 * dot3 (q μ) (q ν) * ((q μ).y * (q ν).z - (q μ).z * (q ν).y)) (Finset.mem_univ μ)
    rw [hself0, zero_add] at hall
    rw [hall, Rval_eq_sum_rsq, Mvx_eq_sum, Mvy_eq_sum, Mvz_eq_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => by ring
  · -- y slot
    dsimp only [XiShift, ssum]
    have hy : ∀ ν ∈ Finset.univ.erase μ,
        (add (pfwd (q μ) (q ν)) (pbwd (q μ) (q ν))).y =
          4 * (q μ).w * (rsq (q ν) * (q μ).y - dot3 (q μ) (q ν) * (q ν).y) -
          4 * dot3 (q μ) (q ν) * ((q μ).z * (q ν).x - (q μ).x * (q ν).z) :=
      fun ν _ => (hpair ν).2.2.1
    rw [Finset.sum_congr rfl hy]
    have hself0 :
        4 * (q μ).w * (rsq (q μ) * (q μ).y - dot3 (q μ) (q μ) * (q μ).y) -
        4 * dot3 (q μ) (q μ) * ((q μ).z * (q μ).x - (q μ).x * (q μ).z) = 0 := by
      unfold rsq dot3; ring
    have hall := Finset.add_sum_erase Finset.univ
      (fun ν => 4 * (q μ).w * (rsq (q ν) * (q μ).y - dot3 (q μ) (q ν) * (q ν).y) -
        4 * dot3 (q μ) (q ν) * ((q μ).z * (q ν).x - (q μ).x * (q ν).z)) (Finset.mem_univ μ)
    rw [hself0, zero_add] at hall
    rw [hall, Rval_eq_sum_rsq, Mvx_eq_sum, Mvy_eq_sum, Mvz_eq_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => by ring
  · -- z slot
    dsimp only [XiShift, ssum]
    have hz : ∀ ν ∈ Finset.univ.erase μ,
        (add (pfwd (q μ) (q ν)) (pbwd (q μ) (q ν))).z =
          4 * (q μ).w * (rsq (q ν) * (q μ).z - dot3 (q μ) (q ν) * (q ν).z) -
          4 * dot3 (q μ) (q ν) * ((q μ).x * (q ν).y - (q μ).y * (q ν).x) :=
      fun ν _ => (hpair ν).2.2.2
    rw [Finset.sum_congr rfl hz]
    have hself0 :
        4 * (q μ).w * (rsq (q μ) * (q μ).z - dot3 (q μ) (q μ) * (q μ).z) -
        4 * dot3 (q μ) (q μ) * ((q μ).x * (q μ).y - (q μ).y * (q μ).x) = 0 := by
      unfold rsq dot3; ring
    have hall := Finset.add_sum_erase Finset.univ
      (fun ν => 4 * (q μ).w * (rsq (q ν) * (q μ).z - dot3 (q μ) (q ν) * (q ν).z) -
        4 * dot3 (q μ) (q ν) * ((q μ).x * (q ν).y - (q μ).y * (q ν).x)) (Finset.mem_univ μ)
    rw [hself0, zero_add] at hall
    rw [hall, Rval_eq_sum_rsq, Mvx_eq_sum, Mvy_eq_sum, Mvz_eq_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => by ring

/-- Exact identity `stapleShift q μ = XiShift q μ` connecting the raw lattice plaquette average
    `mPlaq q` and raw quaternion staple sum directly to `XiShift q μ`. -/
theorem stapleShift_eq_XiShift (hD : 2 ≤ D) (hq : ∀ μ, norm2 (q μ) = 1) (μ : Fin D) :
    stapleShift q μ = XiShift q μ := by
  have h1 := XiShift_eq_staple_sum q hD hq μ
  have hm := mPlaq_eq q hD hq
  dsimp only at h1
  unfold stapleShift
  rw [hm, h1]

/-- **Theorem 3(a) (Miraculous Universal Star Identity in All `D ≥ 1`):**
    For EVERY `D ≥ 1` and ANY general (non-traceless) unit quaternions `q_0, ..., q_{D-1} ∈ S^3`,
    `(1/2) ∑ μ, norm2 (XiShift q μ) = 8 * (R * E + 3 * det(M) - (4 / D) * E^2)`. -/
theorem universal_su2_star_identity (hD : 1 ≤ D) (hq : ∀ μ, norm2 (q μ) = 1) :
    (1 / 2 : ℝ) * ∑ μ : Fin D, norm2 (XiShift q μ) =
      8 * (Rval q * Eval q + 3 * detM q - (4 / (D : ℝ)) * Eval q ^ 2) := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hpoint : ∀ μ : Fin D,
      (1 / 2 : ℝ) * norm2 (XiShift q μ) =
        8 * (Mvx q μ ^ 2 + Mvy q μ ^ 2 + Mvz q μ ^ 2 -
             Rval q ^ 2 * rsq (q μ) + 2 * Rval q * deg q μ) +
        (32 / ((D : ℝ) ^ 2)) * Eval q ^ 2 - (32 / (D : ℝ)) * Eval q * deg q μ := by
    intro μ
    have hw2 : (q μ).w ^ 2 = 1 - rsq (q μ) := by
      have h := hq μ; simp only [norm2, rsq] at h ⊢; linarith
    have hdeg : deg q μ = rsq (q μ) * Rval q -
        ((q μ).x * Mvx q μ + (q μ).y * Mvy q μ + (q μ).z * Mvz q μ) := by
      linarith [v_dot_Mv q μ]
    simp only [norm2, XiShift, rsq] at hw2 hdeg ⊢
    rw [hdeg]
    ring_nf
    rw [hw2]
    ring
  rw [Finset.mul_sum]
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_Mv_norm2, ← Rval_eq_sum_rsq, sum_deg, newton_trM3]
  field_simp [hDr.ne']
  ring

/-- `3 × 3` determinant `det(v_a, v_b, v_c)` of the vector parts of three quaternions. -/
def det3 (a b c : Q) : ℝ :=
  a.x * (b.y * c.z - b.z * c.y) -
  a.y * (b.x * c.z - b.z * c.x) +
  a.z * (b.x * c.y - b.y * c.x)

/-- The four oriented constant-link skew-hexagon holonomies on a 3-cube `(a, b, c)`,
    giving normalized skew-hexagon action `Sh(a, b, c) = 4 - (h1.w + h2.w + h3.w + h4.w)`. -/
def skewHexQ (a b c : Q) : ℝ :=
  let ac := conj a; let bc := conj b; let cc := conj c
  let h1 := mul (mul (mul (mul (mul a b) c) ac) bc) cc
  let h2 := mul (mul (mul (mul (mul a c) b) ac) cc) bc
  let h3 := mul (mul (mul (mul (mul a b) cc) ac) bc) c
  let h4 := mul (mul (mul (mul (mul a bc) c) ac) b) cc
  4 - (h1.w + h2.w + h3.w + h4.w)

/-- Exact per-triple constant-link `SU(2)` skew-hexagon identity (eliminating Formalization Bridge 3):
    `Sh(a, b, c) = 8 * (c.w^2 * cross_sq a b + a.w^2 * cross_sq b c + b.w^2 * cross_sq c a) + 8 * (det3 a b c)^2`. -/
theorem quat_skew_hexagon_exact (a b c : Q) (ha : norm2 a = 1) (hb : norm2 b = 1) (hc : norm2 c = 1) :
    skewHexQ a b c =
      8 * (c.w ^ 2 * cross_sq a b + a.w ^ 2 * cross_sq b c + b.w ^ 2 * cross_sq c a) +
      8 * (det3 a b c) ^ 2 := by
  have ha2 : a.w ^ 2 = 1 - (a.x ^ 2 + a.y ^ 2 + a.z ^ 2) := by unfold norm2 at ha; linarith
  have hb2 : b.w ^ 2 = 1 - (b.x ^ 2 + b.y ^ 2 + b.z ^ 2) := by unfold norm2 at hb; linarith
  have hc2 : c.w ^ 2 = 1 - (c.x ^ 2 + c.y ^ 2 + c.z ^ 2) := by unfold norm2 at hc; linarith
  simp only [skewHexQ, mul, conj, cross_sq, det3]
  ring_nf
  simp only [ha2, hb2, hc2]
  ring

/-- Exact `3 × 3` Cauchy-Binet identity for `M = ∑ μ, v_μ v_μ^T`:
    `6 * det(M) = ∑ μ, ∑ ν, ∑ ρ, det(v_μ, v_ν, v_ρ)^2`. -/
theorem cauchy_binet_detM :
    6 * detM q = ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, (det3 (q μ) (q ν) (q ρ)) ^ 2 := by
  let t : Q → Q → Q → ℝ := fun a b c =>
    a.x ^ 2 * b.y ^ 2 * c.z ^ 2 -
    a.x ^ 2 * (b.y * b.z) * (c.y * c.z) -
    a.y ^ 2 * (b.x * b.z) * (c.x * c.z) -
    a.z ^ 2 * (b.x * b.y) * (c.x * c.y) +
    2 * (a.x * a.y) * (b.y * b.z) * (c.x * c.z)
  have hsum_t : ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, t (q μ) (q ν) (q ρ) = detM q := by
    have hsep : ∀ (f g h : Fin D → ℝ),
        ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, f μ * g ν * h ρ =
          (∑ μ, f μ) * (∑ ν, g ν) * (∑ ρ, h ρ) := by
      intro f g h
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hsq : ∀ (f : Fin D → ℝ), (∑ μ : Fin D, f μ ^ 2) = ∑ μ : Fin D, f μ * f μ :=
      fun f => Finset.sum_congr rfl fun μ _ => by ring
    have hsplit : ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, t (q μ) (q ν) (q ρ) =
        (∑ μ, ∑ ν, ∑ ρ, (q μ).x ^ 2 * (q ν).y ^ 2 * (q ρ).z ^ 2) -
        (∑ μ, ∑ ν, ∑ ρ, (q μ).x ^ 2 * ((q ν).y * (q ν).z) * ((q ρ).y * (q ρ).z)) -
        (∑ μ, ∑ ν, ∑ ρ, (q μ).y ^ 2 * ((q ν).x * (q ν).z) * ((q ρ).x * (q ρ).z)) -
        (∑ μ, ∑ ν, ∑ ρ, (q μ).z ^ 2 * ((q ν).x * (q ν).y) * ((q ρ).x * (q ρ).y)) +
        2 * (∑ μ, ∑ ν, ∑ ρ, ((q μ).x * (q μ).y) * ((q ν).y * (q ν).z) * ((q ρ).x * (q ρ).z)) := by
      simp only [t, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hsplit, hsep, hsep, hsep, hsep, hsep, hsq, hsq, hsq]
    unfold detM M11 M12 M13 M22 M23 M33
    ring
  have hp1 : ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, t (q μ) (q ρ) (q ν) = detM q := by
    rw [← hsum_t]; refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  have hp2 : ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, t (q ν) (q μ) (q ρ) = detM q := by
    rw [← hsum_t]; exact Finset.sum_comm
  have hp3 : ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, t (q ν) (q ρ) (q μ) = detM q := by
    calc ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, t (q ν) (q ρ) (q μ)
        = ∑ ν : Fin D, ∑ μ : Fin D, ∑ ρ : Fin D, t (q ν) (q ρ) (q μ) := Finset.sum_comm
      _ = ∑ ν : Fin D, ∑ ρ : Fin D, ∑ μ : Fin D, t (q ν) (q ρ) (q μ) :=
          Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      _ = detM q := hsum_t
  have hp4 : ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, t (q ρ) (q μ) (q ν) = detM q := by
    calc ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, t (q ρ) (q μ) (q ν)
        = ∑ μ : Fin D, ∑ ρ : Fin D, ∑ ν : Fin D, t (q ρ) (q μ) (q ν) :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = ∑ ρ : Fin D, ∑ μ : Fin D, ∑ ν : Fin D, t (q ρ) (q μ) (q ν) := Finset.sum_comm
      _ = detM q := hsum_t
  have hp5 : ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, t (q ρ) (q ν) (q μ) = detM q := by
    calc ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, t (q ρ) (q ν) (q μ)
        = ∑ μ : Fin D, ∑ ρ : Fin D, ∑ ν : Fin D, t (q ρ) (q ν) (q μ) :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = ∑ ρ : Fin D, ∑ μ : Fin D, ∑ ν : Fin D, t (q ρ) (q ν) (q μ) := Finset.sum_comm
      _ = ∑ ρ : Fin D, ∑ ν : Fin D, ∑ μ : Fin D, t (q ρ) (q ν) (q μ) :=
          Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
      _ = detM q := hsum_t
  have hpt : ∀ a b c : Q,
      t a b c + t a c b + t b a c + t b c a + t c a b + t c b a = (det3 a b c) ^ 2 := by
    intro a b c; simp only [t, det3]; ring
  calc 6 * detM q
      = (∑ μ, ∑ ν, ∑ ρ, t (q μ) (q ν) (q ρ)) + (∑ μ, ∑ ν, ∑ ρ, t (q μ) (q ρ) (q ν)) +
        (∑ μ, ∑ ν, ∑ ρ, t (q ν) (q μ) (q ρ)) + (∑ μ, ∑ ν, ∑ ρ, t (q ν) (q ρ) (q μ)) +
        (∑ μ, ∑ ν, ∑ ρ, t (q ρ) (q μ) (q ν)) + (∑ μ, ∑ ν, ∑ ρ, t (q ρ) (q ν) (q μ)) := by
        rw [hsum_t, hp1, hp2, hp3, hp4, hp5]; ring
    _ = ∑ μ, ∑ ν, ∑ ρ, (t (q μ) (q ν) (q ρ) + t (q μ) (q ρ) (q ν) + t (q ν) (q μ) (q ρ) +
          t (q ν) (q ρ) (q μ) + t (q ρ) (q μ) (q ν) + t (q ρ) (q ν) (q μ)) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ μ, ∑ ν, ∑ ρ, (det3 (q μ) (q ν) (q ρ)) ^ 2 := by
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun ρ _ => hpt (q μ) (q ν) (q ρ)

/-- Sum of `skewHexQ` over all `D(D-1)(D-2)/6` unordered distinct triples (written as `1/6` of
    distinct ordered triples): equals `8*(D-2)*E - 8*R*E + 8*sum_rc + 8*det(M)`. -/
def sumSkewHexDistinct : ℝ :=
  (1 / 6 : ℝ) * ∑ μ : Fin D, ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν,
    skewHexQ (q μ) (q ν) (q ρ)

/-- `sum_rc = ∑_{μ < ν} (r_μ + r_ν) c_{μν} = (1/2) ∑_{μ, ν} (r_μ + r_ν) c_{μν}`. -/
def sumRC : ℝ :=
  (1 / 2 : ℝ) * ∑ μ : Fin D, ∑ ν : Fin D, (rsq (q μ) + rsq (q ν)) * cross_sq (q μ) (q ν)

theorem sum_skew_hexagon_all_D (hq : ∀ μ, norm2 (q μ) = 1) :
    sumSkewHexDistinct q =
      8 * ((D : ℝ) - 2) * Eval q - 8 * Rval q * Eval q + 8 * sumRC q + 8 * detM q := by
  unfold sumSkewHexDistinct
  have hrew : ∀ μ : Fin D, ∀ ν ∈ Finset.univ.erase μ, ∀ ρ ∈ (Finset.univ.erase μ).erase ν,
      skewHexQ (q μ) (q ν) (q ρ) =
        8 * ((q ρ).w ^ 2 * cross_sq (q μ) (q ν) + (q μ).w ^ 2 * cross_sq (q ν) (q ρ) +
             (q ν).w ^ 2 * cross_sq (q ρ) (q μ)) + 8 * (det3 (q μ) (q ν) (q ρ)) ^ 2 :=
    fun μ ν _ ρ _ => quat_skew_hexagon_exact (q μ) (q ν) (q ρ) (hq μ) (hq ν) (hq ρ)
  have hsum_eq :
      ∑ μ : Fin D, ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν,
        skewHexQ (q μ) (q ν) (q ρ) =
      8 * (∑ μ : Fin D, ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν,
            ((q ρ).w ^ 2 * cross_sq (q μ) (q ν) + (q μ).w ^ 2 * cross_sq (q ν) (q ρ) +
             (q ν).w ^ 2 * cross_sq (q ρ) (q μ))) +
      8 * (∑ μ : Fin D, ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν,
            (det3 (q μ) (q ν) (q ρ)) ^ 2) := by
    have h1 : ∀ μ : Fin D,
        ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν, skewHexQ (q μ) (q ν) (q ρ) =
        ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν,
          (8 * ((q ρ).w ^ 2 * cross_sq (q μ) (q ν) + (q μ).w ^ 2 * cross_sq (q ν) (q ρ) +
                (q ν).w ^ 2 * cross_sq (q ρ) (q μ)) + 8 * (det3 (q μ) (q ν) (q ρ)) ^ 2) :=
      fun μ => Finset.sum_congr rfl fun ν hν => Finset.sum_congr rfl fun ρ hρ => hrew μ ν hν ρ hρ
    rw [Finset.sum_congr rfl fun μ _ => h1 μ]
    rw [Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun μ _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]
  -- Part 1: det3^2 vanishes whenever any two arguments coincide, so distinct sum = full sum = 6*detM!
  have hdet_zero_12 : ∀ a c : Q, det3 a a c = 0 := fun a c => by unfold det3; ring
  have hdet_zero_13 : ∀ a b : Q, det3 a b a = 0 := fun a b => by unfold det3; ring
  have hdet_zero_23 : ∀ a b : Q, det3 a b b = 0 := fun a b => by unfold det3; ring
  have hdet_dist :
      ∑ μ : Fin D, ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν,
        (det3 (q μ) (q ν) (q ρ)) ^ 2 = 6 * detM q := by
    rw [cauchy_binet_detM]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
    have h0 : ∑ ρ : Fin D, (det3 (q μ) (q μ) (q ρ)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun ρ _ => by rw [hdet_zero_12]; ring
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have hνne : ν ≠ μ := (Finset.mem_erase.mp hν).1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
    have h1 : (det3 (q μ) (q ν) (q μ)) ^ 2 = 0 := by rw [hdet_zero_13]; ring
    rw [h1, zero_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hνne, Finset.mem_univ ν⟩)]
    have h2 : (det3 (q μ) (q ν) (q ν)) ^ 2 = 0 := by rw [hdet_zero_23]; ring
    rw [h2, zero_add]
  -- Part 2: sum of w_ρ^2 * c_{μν} over distinct triples (μ, ν, ρ)
  have hw_one : ∀ μ ν : Fin D, ν ≠ μ →
      ∑ ρ ∈ (Finset.univ.erase μ).erase ν, (q ρ).w ^ 2 =
        ((D : ℝ) - 2) - (Rval q - rsq (q μ) - rsq (q ν)) := by
    intro μ ν hνne
    have hsum_all : ∑ ρ : Fin D, (q ρ).w ^ 2 = (D : ℝ) - Rval q := by
      have hpt : ∀ ρ : Fin D, (q ρ).w ^ 2 = 1 - rsq (q ρ) := by
        intro ρ; have h := hq ρ; simp only [norm2, rsq] at h ⊢; linarith
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Rval_eq_sum_rsq]
    have h1 := Finset.add_sum_erase Finset.univ (fun ρ => (q ρ).w ^ 2) (Finset.mem_univ μ)
    have h2 := Finset.add_sum_erase (Finset.univ.erase μ) (fun ρ => (q ρ).w ^ 2)
      (Finset.mem_erase.mpr ⟨hνne, Finset.mem_univ ν⟩)
    have hm : (q μ).w ^ 2 = 1 - rsq (q μ) := by have h := hq μ; simp only [norm2, rsq] at h ⊢; linarith
    have hn : (q ν).w ^ 2 = 1 - rsq (q ν) := by have h := hq ν; simp only [norm2, rsq] at h ⊢; linarith
    linarith
  have hA :
      ∑ μ : Fin D, ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν,
        (q ρ).w ^ 2 * cross_sq (q μ) (q ν) =
      2 * (((D : ℝ) - 2) - Rval q) * Eval q + 2 * sumRC q := by
    have hinner : ∀ μ : Fin D, ∀ ν ∈ Finset.univ.erase μ,
        ∑ ρ ∈ (Finset.univ.erase μ).erase ν, (q ρ).w ^ 2 * cross_sq (q μ) (q ν) =
        (((D : ℝ) - 2) - Rval q) * cross_sq (q μ) (q ν) +
        (rsq (q μ) + rsq (q ν)) * cross_sq (q μ) (q ν) := by
      intro μ ν hν
      rw [← Finset.sum_mul, hw_one μ ν (Finset.mem_erase.mp hν).1]
      ring
    have h1 : ∀ μ : Fin D,
        ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν,
          (q ρ).w ^ 2 * cross_sq (q μ) (q ν) =
        ∑ ν : Fin D, ((((D : ℝ) - 2) - Rval q) * cross_sq (q μ) (q ν) +
          (rsq (q μ) + rsq (q ν)) * cross_sq (q μ) (q ν)) := by
      intro μ
      rw [Finset.sum_congr rfl (hinner μ)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
      simp [cross_sq_self]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hE := Eval_eq_half_sum_cross q
    unfold sumRC
    rw [← hE]
    ring
  -- By symmetry of summing over all distinct ordered triples (μ, ν, ρ), all three cyclic terms equal hA!
  have hcyc : ∀ f : Fin D → Fin D → Fin D → ℝ,
      (∑ μ : Fin D, ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν, f μ ν ρ) =
      ∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D,
        if ν ≠ μ ∧ ρ ≠ μ ∧ ρ ≠ ν then f μ ν ρ else 0 := by
    intro f
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hfeq : Finset.univ.erase μ = Finset.univ.filter (fun ν : Fin D => ν ≠ μ) := by
      ext x; simp [Finset.mem_erase]
    have hstep1 : ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν, f μ ν ρ =
        ∑ ν ∈ Finset.univ.erase μ, ∑ ρ : Fin D, if ρ ≠ μ ∧ ρ ≠ ν then f μ ν ρ else 0 := by
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext x; simp [Finset.mem_erase, and_comm]
    rw [hstep1, hfeq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases hν : ν ≠ μ
    · simp [hν]
    · simp [hν]
  have hB :
      ∑ μ : Fin D, ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν,
        (q μ).w ^ 2 * cross_sq (q ν) (q ρ) =
      2 * (((D : ℝ) - 2) - Rval q) * Eval q + 2 * sumRC q := by
    rw [hcyc, ← hA, hcyc]
    calc ∑ μ, ∑ ν, ∑ ρ, (if ν ≠ μ ∧ ρ ≠ μ ∧ ρ ≠ ν then (q μ).w ^ 2 * cross_sq (q ν) (q ρ) else 0)
        = ∑ ν, ∑ μ, ∑ ρ, (if ν ≠ μ ∧ ρ ≠ μ ∧ ρ ≠ ν then (q μ).w ^ 2 * cross_sq (q ν) (q ρ) else 0) :=
          Finset.sum_comm
      _ = ∑ ν, ∑ ρ, ∑ μ, (if ν ≠ μ ∧ ρ ≠ μ ∧ ρ ≠ ν then (q μ).w ^ 2 * cross_sq (q ν) (q ρ) else 0) :=
          Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      _ = ∑ ν, ∑ ρ, ∑ μ, (if ρ ≠ ν ∧ μ ≠ ν ∧ μ ≠ ρ then (q μ).w ^ 2 * cross_sq (q ν) (q ρ) else 0) := by
          refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
            Finset.sum_congr rfl fun μ _ => by
              by_cases h : ν ≠ μ ∧ ρ ≠ μ ∧ ρ ≠ ν
              · have h' : ρ ≠ ν ∧ μ ≠ ν ∧ μ ≠ ρ := ⟨h.2.2, h.1.symm, h.2.1.symm⟩
                simp [h, h']
              · have h' : ¬(ρ ≠ ν ∧ μ ≠ ν ∧ μ ≠ ρ) := fun ⟨a, b, c⟩ => h ⟨b.symm, c.symm, a⟩
                simp [h, h']
  have hC :
      ∑ μ : Fin D, ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν,
        (q ν).w ^ 2 * cross_sq (q ρ) (q μ) =
      2 * (((D : ℝ) - 2) - Rval q) * Eval q + 2 * sumRC q := by
    rw [hcyc, ← hA, hcyc]
    calc ∑ μ, ∑ ν, ∑ ρ, (if ν ≠ μ ∧ ρ ≠ μ ∧ ρ ≠ ν then (q ν).w ^ 2 * cross_sq (q ρ) (q μ) else 0)
        = ∑ μ, ∑ ρ, ∑ ν, (if ν ≠ μ ∧ ρ ≠ μ ∧ ρ ≠ ν then (q ν).w ^ 2 * cross_sq (q ρ) (q μ) else 0) :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = ∑ ρ, ∑ μ, ∑ ν, (if ν ≠ μ ∧ ρ ≠ μ ∧ ρ ≠ ν then (q ν).w ^ 2 * cross_sq (q ρ) (q μ) else 0) :=
          Finset.sum_comm
      _ = ∑ ρ, ∑ μ, ∑ ν, (if μ ≠ ρ ∧ ν ≠ ρ ∧ ν ≠ μ then (q ν).w ^ 2 * cross_sq (q ρ) (q μ) else 0) := by
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun ν _ => by
              by_cases h : ν ≠ μ ∧ ρ ≠ μ ∧ ρ ≠ ν
              · have h' : μ ≠ ρ ∧ ν ≠ ρ ∧ ν ≠ μ := ⟨h.2.1.symm, h.2.2.symm, h.1⟩
                simp [h, h']
              · have h' : ¬(μ ≠ ρ ∧ ν ≠ ρ ∧ ν ≠ μ) := fun ⟨a, b, c⟩ => h ⟨c, a.symm, b.symm⟩
                simp [h, h']
  have hABC :
      ∑ μ : Fin D, ∑ ν ∈ Finset.univ.erase μ, ∑ ρ ∈ (Finset.univ.erase μ).erase ν,
        ((q ρ).w ^ 2 * cross_sq (q μ) (q ν) + (q μ).w ^ 2 * cross_sq (q ν) (q ρ) +
         (q ν).w ^ 2 * cross_sq (q ρ) (q μ)) =
      6 * (((D : ℝ) - 2) - Rval q) * Eval q + 6 * sumRC q := by
    simp only [Finset.sum_add_distrib]
    rw [hA, hB, hC]; ring
  rw [hsum_eq, hABC, hdet_dist]
  ring

/-- **Complete End-to-End Derivation of Eq. `(eq:delta-all-d)` in All `D ≥ 3`:**
    Directly from the raw quaternion plaquette mean `mPlaq q`, raw shifted staple sum
    `stapleShift q μ`, and raw skew-hexagon sum `sumSkewHexDistinct q`. -/
theorem universal_su2_star_identity_raw (hD : 2 ≤ D) (hq : ∀ μ, norm2 (q μ) = 1) :
    (1 / 2 : ℝ) * ∑ μ : Fin D, norm2 (stapleShift q μ) =
      8 * (Rval q * Eval q + 3 * detM q - (4 / (D : ℝ)) * Eval q ^ 2) := by
  have hcongr : ∑ μ : Fin D, norm2 (stapleShift q μ) = ∑ μ : Fin D, norm2 (XiShift q μ) :=
    Finset.sum_congr rfl fun μ _ => by rw [stapleShift_eq_XiShift q hD hq μ]
  rw [hcongr]
  exact universal_su2_star_identity q (by omega) hq

theorem delta_D_su2_exact (hD : 3 ≤ D) (hq : ∀ μ, norm2 (q μ) = 1) :
    let binom3 : ℝ := (D : ℝ) * ((D : ℝ) - 1) * ((D : ℝ) - 2) / 6
    let Pstar : ℝ := (1 / 2 : ℝ) * ∑ μ : Fin D, norm2 (stapleShift q μ)
    4 * binom3 * (1 - (mPlaq q) ^ 3) - sumSkewHexDistinct q + Pstar =
      16 * Rval q * Eval q - 8 * sumRC q + 16 * detM q -
      (32 * (2 * (D : ℝ) - 3) / ((D : ℝ) * ((D : ℝ) - 1))) * Eval q ^ 2 +
      (128 * ((D : ℝ) - 2) / (3 * (D : ℝ) ^ 2 * ((D : ℝ) - 1) ^ 2)) * Eval q ^ 3 := by
  intro binom3 Pstar
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hDm1 : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hP := universal_su2_star_identity_raw q (by omega) hq
  have hS := sum_skew_hexagon_all_D q hq
  have hm := mPlaq_eq q (by omega) hq
  dsimp only [Pstar, binom3]
  rw [hP, hS, hm]
  field_simp [hDr.ne', hDm1.ne']
  ring

end AllDStar

end Quat

/-! ### Theorem 3(b): Schur's Cubic Inequality & Exact Positivity for `D = 3` (and All `D ≥ 4`) -/

/-- Schur's degree-3 inequality for nonnegative eigenvalues `λ₁, λ₂, λ₃ ≥ 0`:
    `4 * e₁ * e₂ - e₁^3 ≤ 9 * e₃`. -/
theorem schur_degree3_nonneg (l₁ l₂ l₃ : ℝ) (h1 : 0 ≤ l₁) (h2 : 0 ≤ l₂) (h3 : 0 ≤ l₃) :
    let e1 := l₁ + l₂ + l₃
    let e2 := l₁ * l₂ + l₂ * l₃ + l₃ * l₁
    let e3 := l₁ * l₂ * l₃
    4 * e1 * e2 - e1 ^ 3 ≤ 9 * e3 := by
  intro e1 e2 e3
  -- Classical WLOG l1 ≥ l2 ≥ l3 proof: l1(l1-l2)(l1-l3) + l2(l2-l1)(l2-l3) + l3(l3-l1)(l3-l2) ≥ 0
  have hid : 9 * e3 - (4 * e1 * e2 - e1 ^ 3) =
      l₁ * (l₁ - l₂) * (l₁ - l₃) + l₂ * (l₂ - l₁) * (l₂ - l₃) + l₃ * (l₃ - l₁) * (l₃ - l₂) := by
    dsimp only [e1, e2, e3]; ring
  suffices h : 0 ≤ l₁ * (l₁ - l₂) * (l₁ - l₃) + l₂ * (l₂ - l₁) * (l₂ - l₃) +
      l₃ * (l₃ - l₁) * (l₃ - l₂) by linarith
  have hord : ∀ a b c : ℝ, 0 ≤ c → c ≤ b → b ≤ a →
      0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
    intro a b c hc hcb hba
    have h12 : 0 ≤ (a - b) * (a * (a - c) - b * (b - c)) := by
      have ha1 : 0 ≤ a - b := by linarith
      have ha2 : 0 ≤ a * (a - c) - b * (b - c) := by nlinarith
      exact mul_nonneg ha1 ha2
    have h3 : 0 ≤ c * (a - c) * (b - c) := by
      have ha : 0 ≤ a - c := by linarith
      have hb : 0 ≤ b - c := by linarith
      exact mul_nonneg (mul_nonneg hc ha) hb
    nlinarith
  rcases le_total l₁ l₂ with h12 | h21
  · rcases le_total l₂ l₃ with h23 | h32
    · have := hord l₃ l₂ l₁ h1 h12 h23; linarith
    · rcases le_total l₁ l₃ with h13 | h31
      · have := hord l₂ l₃ l₁ h1 h13 h32; linarith
      · have := hord l₂ l₁ l₃ h3 h31 h12; linarith
  · rcases le_total l₁ l₃ with h13 | h31
    · have := hord l₃ l₁ l₂ h2 h21 h13; linarith
    · rcases le_total l₂ l₃ with h23 | h32
      · have := hord l₁ l₃ l₂ h2 h23 h31; linarith
      · have := hord l₁ l₂ l₃ h3 h32 h21; linarith

/-- Elementary Maclaurin/Newton inequality `3 * e₂ ≤ e₁^2`. -/
lemma newton_e2_le (l₁ l₂ l₃ : ℝ) :
    3 * (l₁ * l₂ + l₂ * l₃ + l₃ * l₁) ≤ (l₁ + l₂ + l₃) ^ 2 := by
  nlinarith [sq_nonneg (l₁ - l₂), sq_nonneg (l₂ - l₃), sq_nonneg (l₃ - l₁)]

/-- Exact bivariate Bernstein decomposition of the `D = 3` hard-corner polynomial
    `P_D(a, b)` for `R = 3 - a ∈ [2, 3]` (`a ∈ [0, 1]`) and `E = (1/3 - b/12) * R^2` (`b ∈ [0, 1]`):
    all 28 Bernstein coefficients are `≥ 0` (26 strictly positive, zeros ONLY at `(0,0)` and `(1,0)`),
    yielding the explicit lower bound `(9/2)*(1-a)^6*b^3 + (32/27)*a^6*b^3 ≤ P_D(a, b)`! -/
theorem d3_hard_corner_bernstein_lb (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (9 / 2 : ℝ) * (1 - a) ^ 6 * b ^ 3 + (32 / 27 : ℝ) * a ^ 6 * b ^ 3 ≤
      16 * ((3 - a) - 1) * ((1 / 3 - b / 12) * (3 - a) ^ 2) +
      16 * (4 * (3 - a) * ((1 / 3 - b / 12) * (3 - a) ^ 2) - (3 - a) ^ 3) / 9 -
      16 * ((1 / 3 - b / 12) * (3 - a) ^ 2) ^ 2 +
      (32 / 27 : ℝ) * ((1 / 3 - b / 12) * (3 - a) ^ 2) ^ 3 := by
  set u := 1 - a
  set v := 1 - b
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hbern :
      16 * ((3 - a) - 1) * ((1 / 3 - b / 12) * (3 - a) ^ 2) +
      16 * (4 * (3 - a) * ((1 / 3 - b / 12) * (3 - a) ^ 2) - (3 - a) ^ 3) / 9 -
      16 * ((1 / 3 - b / 12) * (3 - a) ^ 2) ^ 2 +
      (32 / 27 : ℝ) * ((1 / 3 - b / 12) * (3 - a) ^ 2) ^ 3 -
      ((9 / 2 : ℝ) * u ^ 6 * b ^ 3 + (32 / 27 : ℝ) * a ^ 6 * b ^ 3) =
      (8 : ℝ) * u ^ 6 * b * v ^ 2 +
      (13 : ℝ) * u ^ 6 * b ^ 2 * v +
      (44 : ℝ) * a * u ^ 5 * b * v ^ 2 +
      (70 : ℝ) * a * u ^ 5 * b ^ 2 * v +
      (24 : ℝ) * a * u ^ 5 * b ^ 3 +
      (16 / 3 : ℝ) * a ^ 2 * u ^ 4 * v ^ 3 +
      (108 : ℝ) * a ^ 2 * u ^ 4 * b * v ^ 2 +
      (159 : ℝ) * a ^ 2 * u ^ 4 * b ^ 2 * v +
      (53 : ℝ) * a ^ 2 * u ^ 4 * b ^ 3 +
      (352 / 27 : ℝ) * a ^ 3 * u ^ 3 * v ^ 3 +
      (3676 / 27 : ℝ) * a ^ 3 * u ^ 3 * b * v ^ 2 +
      (5024 / 27 : ℝ) * a ^ 3 * u ^ 3 * b ^ 2 * v +
      (60 : ℝ) * a ^ 3 * u ^ 3 * b ^ 3 +
      (304 / 27 : ℝ) * a ^ 4 * u ^ 2 * v ^ 3 +
      (268 / 3 : ℝ) * a ^ 4 * u ^ 2 * b * v ^ 2 +
      (1040 / 9 : ℝ) * a ^ 4 * u ^ 2 * b ^ 2 * v +
      (36 : ℝ) * a ^ 4 * u ^ 2 * b ^ 3 +
      (320 / 81 : ℝ) * a ^ 5 * u * v ^ 3 +
      (256 / 9 : ℝ) * a ^ 5 * u * b * v ^ 2 +
      (320 / 9 : ℝ) * a ^ 5 * u * b ^ 2 * v +
      (32 / 3 : ℝ) * a ^ 5 * u * b ^ 3 +
      (320 / 729 : ℝ) * a ^ 6 * v ^ 3 +
      (272 / 81 : ℝ) * a ^ 6 * b * v ^ 2 +
      (112 / 27 : ℝ) * a ^ 6 * b ^ 2 * v := by
    dsimp only [u, v]
    ring
  have hnn : 0 ≤
      16 * ((3 - a) - 1) * ((1 / 3 - b / 12) * (3 - a) ^ 2) +
      16 * (4 * (3 - a) * ((1 / 3 - b / 12) * (3 - a) ^ 2) - (3 - a) ^ 3) / 9 -
      16 * ((1 / 3 - b / 12) * (3 - a) ^ 2) ^ 2 +
      (32 / 27 : ℝ) * ((1 / 3 - b / 12) * (3 - a) ^ 2) ^ 3 -
      ((9 / 2 : ℝ) * u ^ 6 * b ^ 3 + (32 / 27 : ℝ) * a ^ 6 * b ^ 3) := by
    rw [hbern]; positivity
  linarith

theorem d3_hard_corner_bernstein (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ 16 * ((3 - a) - 1) * ((1 / 3 - b / 12) * (3 - a) ^ 2) +
        16 * (4 * (3 - a) * ((1 / 3 - b / 12) * (3 - a) ^ 2) - (3 - a) ^ 3) / 9 -
        16 * ((1 / 3 - b / 12) * (3 - a) ^ 2) ^ 2 +
        (32 / 27 : ℝ) * ((1 / 3 - b / 12) * (3 - a) ^ 2) ^ 3 := by
  have hlb := d3_hard_corner_bernstein_lb a b ha0 ha1 hb0 hb1
  have hu : 0 ≤ 1 - a := by linarith
  have h0 : 0 ≤ (9 / 2 : ℝ) * (1 - a) ^ 6 * b ^ 3 + (32 / 27 : ℝ) * a ^ 6 * b ^ 3 := by positivity
  linarith

/-- **Theorem 3(b): Unconditional `D = 3` General Constant-Link `SU(2)` Positivity.**
    For ANY `R ∈ [0, 3]`, `0 ≤ E ≤ R^2 / 3`, `0 ≤ detM` obeying Schur `4*R*E - R^3 ≤ 9*detM`,
    and `sum_rc ≤ min(2, R) * E`:
    `Δ_3 = 16*R*E - 8*sum_rc + 16*detM - 16*E^2 + (32/27)*E^3 ≥ 0`,
    with equality ONLY at `E = 0` (commuting) or `(R, E, detM) = (3, 3, 1)` (Pauli frame)! -/
theorem const_link_su2_d3_positivity (R E detM sum_rc : ℝ)
    (hR0 : 0 ≤ R) (hR3 : R ≤ 3) (hE0 : 0 ≤ E) (hE_le : 3 * E ≤ R ^ 2)
    (hdet0 : 0 ≤ detM) (hschur : 4 * R * E - R ^ 3 ≤ 9 * detM)
    (hrc_R : sum_rc ≤ R * E) (hrc_2 : sum_rc ≤ 2 * E) :
    0 ≤ 16 * R * E - 8 * sum_rc + 16 * detM - 16 * E ^ 2 + (32 / 27 : ℝ) * E ^ 3 := by
  by_cases hR2 : R ≤ 2
  · by_cases hE4 : 4 * E ≤ R ^ 2
    · -- Subcase A: R ≤ 2, E ≤ R^2/4 (1 line!)
      have h1 : 16 * R * E - 8 * sum_rc ≥ 8 * R * E := by linarith
      have h2 : 8 * R * E - 16 * E ^ 2 = 8 * E * (R - 2 * E) := by ring
      have h3 : 2 * E ≤ R := by nlinarith
      have h4 : 0 ≤ (32 / 27 : ℝ) * E ^ 3 := by positivity
      nlinarith
    · -- Subcase B: R ≤ 2, E ∈ [R^2/4, R^2/3], use Schur
      push Not at hE4
      by_cases hRpos : R = 0
      · subst hRpos
        have : E = 0 := by nlinarith
        subst this; nlinarith
      · have hRgt : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hRpos)
        set t := E / R ^ 2
        have ht_lo : (1 / 4 : ℝ) ≤ t := by
          dsimp [t]; rw [le_div_iff₀ (sq_pos_of_pos hRgt)]; linarith
        have ht_hi : t ≤ 1 / 3 := by
          dsimp [t]; rw [div_le_iff₀ (sq_pos_of_pos hRgt)]; linarith
        have hEeq : E = t * R ^ 2 := by dsimp [t]; field_simp [hRgt.ne']
        have hstep : 8 * R * E + 16 * (4 * R * E - R ^ 3) / 9 - 16 * E ^ 2 + (32 / 27 : ℝ) * E ^ 3 ≤
            16 * R * E - 8 * sum_rc + 16 * detM - 16 * E ^ 2 + (32 / 27 : ℝ) * E ^ 3 := by
          linarith
        have hfac : 8 * R * E + 16 * (4 * R * E - R ^ 3) / 9 - 16 * E ^ 2 + (32 / 27 : ℝ) * E ^ 3 =
            (8 / 27 : ℝ) * R ^ 3 * (4 * R ^ 3 * t ^ 3 - 54 * R * t ^ 2 + 51 * t - 6) := by
          rw [hEeq]; ring
        have hRmon : 32 * t ^ 3 - 108 * t ^ 2 + 51 * t - 6 ≤
            4 * R ^ 3 * t ^ 3 - 54 * R * t ^ 2 + 51 * t - 6 := by
          have hdiff : (4 * R ^ 3 * t ^ 3 - 54 * R * t ^ 2 + 51 * t - 6) -
              (32 * t ^ 3 - 108 * t ^ 2 + 51 * t - 6) =
              (2 - R) * t ^ 2 * (54 - 4 * t * (R ^ 2 + 2 * R + 4)) := by ring
          have hbr : 0 ≤ 54 - 4 * t * (R ^ 2 + 2 * R + 4) := by nlinarith
          have hprod : 0 ≤ (2 - R) * t ^ 2 * (54 - 4 * t * (R ^ 2 + 2 * R + 4)) :=
            mul_nonneg (mul_nonneg (by linarith) (sq_nonneg t)) hbr
          linarith only [hdiff, hprod]
        have htpoly : 0 ≤ 32 * t ^ 3 - 108 * t ^ 2 + 51 * t - 6 := by
          set s := 12 * t - 3
          have hs0 : 0 ≤ s := by dsimp [s]; linarith
          have hs1 : s ≤ 1 := by dsimp [s]; linarith
          have hid : 32 * t ^ 3 - 108 * t ^ 2 + 51 * t - 6 =
              (1 / 108 : ℝ) * (2 * s ^ 3 - 63 * s ^ 2 + 27 * s + 54) := by
            dsimp [s]; ring
          rw [hid]
          nlinarith [sq_nonneg s, sq_nonneg (1 - s)]
        have hR3p : 0 ≤ (8 / 27 : ℝ) * R ^ 3 := by positivity
        nlinarith
  · push Not at hR2
    by_cases hE4 : 4 * E ≤ R ^ 2
    · -- Subcase C: R ∈ (2, 3], E ≤ R^2/4 (detM ≥ 0, lin ≥ 16*(R-1)*E)
      have hstep : 16 * (R - 1) * E - 16 * E ^ 2 + (32 / 27 : ℝ) * E ^ 3 ≤
          16 * R * E - 8 * sum_rc + 16 * detM - 16 * E ^ 2 + (32 / 27 : ℝ) * E ^ 3 := by
        linarith
      have hfac : 16 * (R - 1) * E - 16 * E ^ 2 + (32 / 27 : ℝ) * E ^ 3 =
          (16 / 27 : ℝ) * E * (2 * E ^ 2 - 27 * E + 27 * R - 27) := by ring
      -- 2*E^2 - 27*E is decreasing on E ∈ [0, R^2/4] (since E ≤ 9/4 => 2*(E + R^2/4) ≤ 9 < 27):
      have hEmon : 2 * (R ^ 2 / 4) ^ 2 - 27 * (R ^ 2 / 4) + 27 * R - 27 ≤
          2 * E ^ 2 - 27 * E + 27 * R - 27 := by
        have hdiff : (2 * E ^ 2 - 27 * E + 27 * R - 27) -
            (2 * (R ^ 2 / 4) ^ 2 - 27 * (R ^ 2 / 4) + 27 * R - 27) =
            (R ^ 2 / 4 - E) * (27 - 2 * (E + R ^ 2 / 4)) := by ring
        have h1 : 0 ≤ R ^ 2 / 4 - E := by linarith
        have h2 : 0 ≤ 27 - 2 * (E + R ^ 2 / 4) := by nlinarith
        nlinarith
      have hRpoly : 0 ≤ 2 * (R ^ 2 / 4) ^ 2 - 27 * (R ^ 2 / 4) + 27 * R - 27 := by
        set c := R - 2
        have hc0 : 0 ≤ c := by dsimp [c]; linarith
        have hc1 : c ≤ 1 := by dsimp [c]; linarith
        have hid : 2 * (R ^ 2 / 4) ^ 2 - 27 * (R ^ 2 / 4) + 27 * R - 27 =
            (1 / 8 : ℝ) * (c ^ 4 + 8 * c ^ 3 - 30 * c ^ 2 + 32 * c + 16) := by
          dsimp [c]; ring
        rw [hid]
        -- c^4 + 8c^3 - 30c^2 + 32c + 16 = c^4 + 8c^3 + 2c(16 - 15c) + 16 > 0 on [0, 1]!
        nlinarith [sq_nonneg c, sq_nonneg (1 - c)]
      nlinarith
    · -- Subcase D: R ∈ (2, 3], E ∈ (R^2/4, R^2/3] -> EXACT 28-TERM BERNSTEIN CERTIFICATE!
      push Not at hE4
      set a := 3 - R
      have ha0 : 0 ≤ a := by dsimp [a]; linarith
      have ha1 : a ≤ 1 := by dsimp [a]; linarith
      have hRpos : 0 < R := by linarith
      set b := 4 - 12 * E / R ^ 2
      have hb0 : 0 ≤ b := by
        dsimp [b]
        have : 12 * E / R ^ 2 ≤ 4 := by rw [div_le_iff₀ (sq_pos_of_pos hRpos)]; linarith
        linarith
      have hb1 : b ≤ 1 := by
        dsimp [b]
        have : 3 ≤ 12 * E / R ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hRpos)]; linarith
        linarith
      have hReq : R = 3 - a := by dsimp [a]; ring
      have hEeq : E = (1 / 3 - b / 12) * R ^ 2 := by
        dsimp [b]; field_simp [hRpos.ne']; ring
      have hbern := d3_hard_corner_bernstein a b ha0 ha1 hb0 hb1
      rw [← hReq, ← hEeq] at hbern
      linarith

/-- Strict positivity in `D = 3` whenever `E > 0` and `(R, E, detM) ≠ (3, 3, 1)`:
    the ONLY zeros of `Δ_3` are commuting (`E = 0`) and the orthonormal Pauli frame (`R = 3, E = 3, detM = 1`)! -/
theorem const_link_su2_d3_eq_zero_dichotomy (R E detM sum_rc : ℝ)
    (hR0 : 0 ≤ R) (hR3 : R ≤ 3) (hE0 : 0 ≤ E) (hE_le : 3 * E ≤ R ^ 2)
    (hdet0 : 0 ≤ detM) (hschur : 4 * R * E - R ^ 3 ≤ 9 * detM)
    (hrc_R : sum_rc ≤ R * E) (hrc_2 : sum_rc ≤ 2 * E)
    (hzero : 16 * R * E - 8 * sum_rc + 16 * detM - 16 * E ^ 2 + (32 / 27 : ℝ) * E ^ 3 = 0) :
    E = 0 ∨ (R = 3 ∧ E = 3 ∧ detM = 1) := by
  by_cases hE : E = 0
  · exact Or.inl hE
  · right
    have hEpos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hE)
    -- If R < 3 or 3*E < R^2, show strict positivity!
    by_cases hR2 : R ≤ 2
    · by_cases hE4 : 4 * E ≤ R ^ 2
      · -- Subcase A: strictly > 0 because (32/27)*E^3 > 0!
        have h1 : 16 * R * E - 8 * sum_rc ≥ 8 * R * E := by linarith
        have h2 : 8 * R * E - 16 * E ^ 2 = 8 * E * (R - 2 * E) := by ring
        have h3 : 2 * E ≤ R := by nlinarith
        have h4 : 0 < (32 / 27 : ℝ) * E ^ 3 := by positivity
        nlinarith
      · -- Subcase B: strictly > 0 because at R=2, t∈[1/4,1/3], min of 32t^3-108t^2+51t-6 is 5/27 > 0!
        push Not at hE4
        have hRgt : 0 < R := by nlinarith
        set t := E / R ^ 2
        have ht_lo : (1 / 4 : ℝ) ≤ t := by dsimp [t]; rw [le_div_iff₀ (sq_pos_of_pos hRgt)]; linarith
        have ht_hi : t ≤ 1 / 3 := by dsimp [t]; rw [div_le_iff₀ (sq_pos_of_pos hRgt)]; linarith
        have hEeq : E = t * R ^ 2 := by dsimp [t]; field_simp [hRgt.ne']
        have hfac : 8 * R * E + 16 * (4 * R * E - R ^ 3) / 9 - 16 * E ^ 2 + (32 / 27 : ℝ) * E ^ 3 =
            (8 / 27 : ℝ) * R ^ 3 * (4 * R ^ 3 * t ^ 3 - 54 * R * t ^ 2 + 51 * t - 6) := by
          rw [hEeq]; ring
        have hRmon : 32 * t ^ 3 - 108 * t ^ 2 + 51 * t - 6 ≤
            4 * R ^ 3 * t ^ 3 - 54 * R * t ^ 2 + 51 * t - 6 := by
          have hdiff : (4 * R ^ 3 * t ^ 3 - 54 * R * t ^ 2 + 51 * t - 6) -
              (32 * t ^ 3 - 108 * t ^ 2 + 51 * t - 6) =
              (2 - R) * t ^ 2 * (54 - 4 * t * (R ^ 2 + 2 * R + 4)) := by ring
          have hbr : 0 ≤ 54 - 4 * t * (R ^ 2 + 2 * R + 4) := by nlinarith
          have hprod : 0 ≤ (2 - R) * t ^ 2 * (54 - 4 * t * (R ^ 2 + 2 * R + 4)) :=
            mul_nonneg (mul_nonneg (by linarith) (sq_nonneg t)) hbr
          linarith only [hdiff, hprod]
        have htpos : (5 / 27 : ℝ) ≤ 32 * t ^ 3 - 108 * t ^ 2 + 51 * t - 6 := by
          set s := 12 * t - 3
          have hs0 : 0 ≤ s := by dsimp [s]; linarith
          have hs1 : s ≤ 1 := by dsimp [s]; linarith
          have hid : (32 * t ^ 3 - 108 * t ^ 2 + 51 * t - 6) - 5 / 27 =
              (1 / 108 : ℝ) * (1 - s) * (34 + 61 * s - 2 * s ^ 2) := by
            dsimp [s]; ring
          have hquad : 0 ≤ 34 + 61 * s - 2 * s ^ 2 := by nlinarith
          have hprod : 0 ≤ (1 / 108 : ℝ) * (1 - s) * (34 + 61 * s - 2 * s ^ 2) :=
            mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hquad
          linarith only [hid, hprod]
        have hR3p : 0 < (8 / 27 : ℝ) * R ^ 3 := by positivity
        nlinarith
    · push Not at hR2
      by_cases hE4 : 4 * E ≤ R ^ 2
      · -- Subcase C: strictly > 0 since at E = R^2/4, poly ≥ 16/8 = 2 > 0!
        have hfac : 16 * (R - 1) * E - 16 * E ^ 2 + (32 / 27 : ℝ) * E ^ 3 =
            (16 / 27 : ℝ) * E * (2 * E ^ 2 - 27 * E + 27 * R - 27) := by ring
        have hEmon : 2 * (R ^ 2 / 4) ^ 2 - 27 * (R ^ 2 / 4) + 27 * R - 27 ≤
            2 * E ^ 2 - 27 * E + 27 * R - 27 := by
          have hdiff : (2 * E ^ 2 - 27 * E + 27 * R - 27) -
              (2 * (R ^ 2 / 4) ^ 2 - 27 * (R ^ 2 / 4) + 27 * R - 27) =
              (R ^ 2 / 4 - E) * (27 - 2 * (E + R ^ 2 / 4)) := by ring
          have h1 : 0 ≤ R ^ 2 / 4 - E := by linarith
          have h2 : 0 ≤ 27 - 2 * (E + R ^ 2 / 4) := by nlinarith
          have hprod : 0 ≤ (R ^ 2 / 4 - E) * (27 - 2 * (E + R ^ 2 / 4)) := mul_nonneg h1 h2
          linarith only [hdiff, hprod]
        have hRpos_val : 2 ≤ 2 * (R ^ 2 / 4) ^ 2 - 27 * (R ^ 2 / 4) + 27 * R - 27 := by
          set c := R - 2
          have hc0 : 0 ≤ c := by dsimp [c]; linarith
          have hc1 : c ≤ 1 := by dsimp [c]; linarith
          have hid : (2 * (R ^ 2 / 4) ^ 2 - 27 * (R ^ 2 / 4) + 27 * R - 27) - 2 =
              (1 / 8 : ℝ) * c * (c ^ 3 + 8 * c ^ 2 - 30 * c + 32) := by
            dsimp [c]; ring
          have hcub : 0 ≤ c ^ 3 + 8 * c ^ 2 - 30 * c + 32 := by nlinarith [sq_nonneg c]
          have hprod : 0 ≤ (1 / 8 : ℝ) * c * (c ^ 3 + 8 * c ^ 2 - 30 * c + 32) :=
            mul_nonneg (mul_nonneg (by norm_num) hc0) hcub
          linarith only [hid, hprod]
        nlinarith
      · -- Subcase D: from d3_hard_corner_bernstein_lb, BOTH (1-a)^6*b^3 = 0 and a^6*b^3 = 0 => b = 0, then a = 0!
        push Not at hE4
        set a := 3 - R
        have ha0 : 0 ≤ a := by dsimp [a]; linarith
        have ha1 : a ≤ 1 := by dsimp [a]; linarith
        have hRpos : 0 < R := by linarith
        set b := 4 - 12 * E / R ^ 2
        have hb0 : 0 ≤ b := by
          dsimp [b]; have : 12 * E / R ^ 2 ≤ 4 := by rw [div_le_iff₀ (sq_pos_of_pos hRpos)]; linarith
          linarith
        have hb1 : b ≤ 1 := by
          dsimp [b]; have : 3 ≤ 12 * E / R ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hRpos)]; linarith
          linarith
        have hReq : R = 3 - a := by dsimp [a]; ring
        have hEeq : E = (1 / 3 - b / 12) * R ^ 2 := by
          dsimp [b]; field_simp [hRpos.ne']; ring
        have hlb := d3_hard_corner_bernstein_lb a b ha0 ha1 hb0 hb1
        rw [← hReq, ← hEeq] at hlb
        have hbern_zero :
            16 * (R - 1) * E + 16 * (4 * R * E - R ^ 3) / 9 - 16 * E ^ 2 + (32 / 27 : ℝ) * E ^ 3 = 0 := by
          have hge := d3_hard_corner_bernstein a b ha0 ha1 hb0 hb1
          rw [← hReq, ← hEeq] at hge
          linarith
        have hb_zero : b = 0 := by
          by_contra hbnz
          have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbnz)
          have hsum_le : (9 / 2 : ℝ) * (1 - a) ^ 6 * b ^ 3 + (32 / 27 : ℝ) * a ^ 6 * b ^ 3 ≤ 0 := by
            linarith
          have hu : 0 ≤ 1 - a := by linarith
          have h1 : (1 - a) ^ 6 * b ^ 3 = 0 := by
            have hnn1 : 0 ≤ (1 - a) ^ 6 * b ^ 3 := by positivity
            have hnn2 : 0 ≤ (32 / 27 : ℝ) * a ^ 6 * b ^ 3 := by positivity
            linarith
          have h2 : a ^ 6 * b ^ 3 = 0 := by
            have hnn1 : 0 ≤ (9 / 2 : ℝ) * (1 - a) ^ 6 * b ^ 3 := by positivity
            have hnn2 : 0 ≤ a ^ 6 * b ^ 3 := by positivity
            linarith
          have hb3 : b ^ 3 ≠ 0 := pow_ne_zero 3 hbpos.ne'
          have hu6 : (1 - a) ^ 6 = 0 := (mul_eq_zero.mp h1).resolve_right hb3
          have ha6 : a ^ 6 = 0 := (mul_eq_zero.mp h2).resolve_right hb3
          have hu0 : 1 - a = 0 := eq_zero_of_pow_eq_zero hu6
          have ha0' : a = 0 := eq_zero_of_pow_eq_zero ha6
          linarith only [hu0, ha0']
        have ha_zero : a = 0 := by
          have hb0_id :
              16 * (R - 1) * E + 16 * (4 * R * E - R ^ 3) / 9 - 16 * E ^ 2 + (32 / 27 : ℝ) * E ^ 3 =
              (16 / 729 : ℝ) * a ^ 2 * (3 - a) ^ 2 * (2 * a ^ 2 - 24 * a + 27) := by
            rw [hEeq, hReq, hb_zero]; ring
          rw [hb0_id] at hbern_zero
          by_contra ha_nz
          have ha2p : 0 < a ^ 2 := sq_pos_of_ne_zero ha_nz
          have h1 : 0 < (3 - a) ^ 2 := sq_pos_of_pos (by linarith only [ha1])
          have h2 : 0 < 2 * a ^ 2 - 24 * a + 27 := by
            have : 0 ≤ a ^ 2 := sq_nonneg a
            linarith only [ha1, this]
          have hprod : 0 < (16 / 729 : ℝ) * a ^ 2 * (3 - a) ^ 2 * (2 * a ^ 2 - 24 * a + 27) := by
            positivity
          linarith only [hbern_zero, hprod]
        have hR3_eq : R = 3 := by linarith only [hReq, ha_zero]
        have hE3_eq : E = 3 := by rw [hEeq, hR3_eq, hb_zero]; norm_num
        have hdet1 : detM = 1 := by
          have hdet_ge : 1 ≤ detM := by rw [hR3_eq, hE3_eq] at hschur; linarith only [hschur]
          have hdet_le : detM ≤ 1 := by
            rw [hR3_eq, hE3_eq] at hzero
            rw [hE3_eq] at hrc_2
            linarith only [hzero, hrc_2]
          linarith only [hdet_ge, hdet_le]
        exact ⟨hR3_eq, hE3_eq, hdet1⟩

/-! ### Self-Contained Unified Positivity & Zero Classification for ALL `D ≥ 4` (Eliminating UMO-4) -/

/-- Exact 5-term strictly positive Bernstein identity for Subcase C (`R = 2 + x(D-2) ∈ [2, D]`,
    `E ≤ R^2 / 4`) across ALL `D = 4 + d ≥ 4` (`d ≥ 0`). -/
theorem d_ge_4_subcase_C_bernstein (d x : ℝ) (hd : 0 ≤ d) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < 16 * ((2 + x * (2 + d)) - 1) -
        (32 * (2 * (4 + d) - 3) / ((4 + d) * ((4 + d) - 1))) * ((2 + x * (2 + d)) ^ 2 / 4) +
        (128 * ((4 + d) - 2) / (3 * (4 + d) ^ 2 * ((4 + d) - 1) ^ 2)) * ((2 + x * (2 + d)) ^ 2 / 4) ^ 2 := by
  set D : ℝ := 4 + d
  set R : ℝ := 2 + x * (2 + d)
  set u : ℝ := 1 - x
  have hD : 0 < D := by dsimp [D]; linarith
  have hDm1 : 0 < D - 1 := by dsimp [D]; linarith
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hdenom : 0 < 3 * D ^ 2 * (D - 1) ^ 2 := by positivity
  have hident :
      3 * D ^ 2 * (D - 1) ^ 2 *
        (16 * (R - 1) - (32 * (2 * D - 3) / (D * (D - 1))) * (R ^ 2 / 4) +
         (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * (R ^ 2 / 4) ^ 2) =
      (48 * d ^ 4 + 480 * d ^ 3 + 1680 * d ^ 2 + 2528 * d + 1408) * u ^ 4 +
      (48 * d ^ 5 + 768 * d ^ 4 + 4560 * d ^ 3 + 12736 * d ^ 2 + 17088 * d + 8960) * x * u ^ 3 +
      (96 * d ^ 5 + 1368 * d ^ 4 + 7560 * d ^ 3 + 20352 * d ^ 2 + 26976 * d + 14208) * x ^ 2 * u ^ 2 +
      (48 * d ^ 5 + 688 * d ^ 4 + 3872 * d ^ 3 + 10752 * d ^ 2 + 14848 * d + 8192) * x ^ 3 * u +
      (8 * d ^ 5 + 120 * d ^ 4 + 712 * d ^ 3 + 2096 * d ^ 2 + 3072 * d + 1792) * x ^ 4 := by
    have hDne : D ≠ 0 := hD.ne'
    have hDm1ne : D - 1 ≠ 0 := hDm1.ne'
    field_simp [hDne, hDm1ne]
    dsimp [D, R, u]
    ring
  have hxu : 0 < u ^ 4 + x ^ 4 := by
    rcases le_or_gt (1 / 2 : ℝ) x with hx | hx
    · have : 0 < x ^ 4 := by positivity
      have : 0 ≤ u ^ 4 := by positivity
      linarith
    · have hu_pos : 0 < u := by dsimp [u]; linarith
      have : 0 < u ^ 4 := by positivity
      have : 0 ≤ x ^ 4 := by positivity
      linarith
  have hpos_rhs :
      1408 * (u ^ 4 + x ^ 4) ≤
      (48 * d ^ 4 + 480 * d ^ 3 + 1680 * d ^ 2 + 2528 * d + 1408) * u ^ 4 +
      (48 * d ^ 5 + 768 * d ^ 4 + 4560 * d ^ 3 + 12736 * d ^ 2 + 17088 * d + 8960) * x * u ^ 3 +
      (96 * d ^ 5 + 1368 * d ^ 4 + 7560 * d ^ 3 + 20352 * d ^ 2 + 26976 * d + 14208) * x ^ 2 * u ^ 2 +
      (48 * d ^ 5 + 688 * d ^ 4 + 3872 * d ^ 3 + 10752 * d ^ 2 + 14848 * d + 8192) * x ^ 3 * u +
      (8 * d ^ 5 + 120 * d ^ 4 + 712 * d ^ 3 + 2096 * d ^ 2 + 3072 * d + 1792) * x ^ 4 := by
    have hdiff :
        ((48 * d ^ 4 + 480 * d ^ 3 + 1680 * d ^ 2 + 2528 * d + 1408) * u ^ 4 +
        (48 * d ^ 5 + 768 * d ^ 4 + 4560 * d ^ 3 + 12736 * d ^ 2 + 17088 * d + 8960) * x * u ^ 3 +
        (96 * d ^ 5 + 1368 * d ^ 4 + 7560 * d ^ 3 + 20352 * d ^ 2 + 26976 * d + 14208) * x ^ 2 * u ^ 2 +
        (48 * d ^ 5 + 688 * d ^ 4 + 3872 * d ^ 3 + 10752 * d ^ 2 + 14848 * d + 8192) * x ^ 3 * u +
        (8 * d ^ 5 + 120 * d ^ 4 + 712 * d ^ 3 + 2096 * d ^ 2 + 3072 * d + 1792) * x ^ 4) -
        1408 * (u ^ 4 + x ^ 4) =
        (48 * d ^ 4 + 480 * d ^ 3 + 1680 * d ^ 2 + 2528 * d) * u ^ 4 +
        (48 * d ^ 5 + 768 * d ^ 4 + 4560 * d ^ 3 + 12736 * d ^ 2 + 17088 * d + 8960) * x * u ^ 3 +
        (96 * d ^ 5 + 1368 * d ^ 4 + 7560 * d ^ 3 + 20352 * d ^ 2 + 26976 * d + 14208) * x ^ 2 * u ^ 2 +
        (48 * d ^ 5 + 688 * d ^ 4 + 3872 * d ^ 3 + 10752 * d ^ 2 + 14848 * d + 8192) * x ^ 3 * u +
        (8 * d ^ 5 + 120 * d ^ 4 + 712 * d ^ 3 + 2096 * d ^ 2 + 3072 * d + 384) * x ^ 4 := by ring
    have hnn : 0 ≤
        (48 * d ^ 4 + 480 * d ^ 3 + 1680 * d ^ 2 + 2528 * d) * u ^ 4 +
        (48 * d ^ 5 + 768 * d ^ 4 + 4560 * d ^ 3 + 12736 * d ^ 2 + 17088 * d + 8960) * x * u ^ 3 +
        (96 * d ^ 5 + 1368 * d ^ 4 + 7560 * d ^ 3 + 20352 * d ^ 2 + 26976 * d + 14208) * x ^ 2 * u ^ 2 +
        (48 * d ^ 5 + 688 * d ^ 4 + 3872 * d ^ 3 + 10752 * d ^ 2 + 14848 * d + 8192) * x ^ 3 * u +
        (8 * d ^ 5 + 120 * d ^ 4 + 712 * d ^ 3 + 2096 * d ^ 2 + 3072 * d + 384) * x ^ 4 := by positivity
    linarith
  have hprod_pos : 0 < 3 * D ^ 2 * (D - 1) ^ 2 *
      (16 * (R - 1) - (32 * (2 * D - 3) / (D * (D - 1))) * (R ^ 2 / 4) +
       (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * (R ^ 2 / 4) ^ 2) := by
    rw [hident]; linarith
  exact (mul_pos_iff_of_pos_left hdenom).mp hprod_pos

set_option maxHeartbeats 1200000 in
/-- Exact 28-term strictly positive bivariate Bernstein identity for Subcase D (`R = 2 + x(D-2) ∈ [2, D]`,
    `E = (1/3 - b/12) R^2`) across ALL `D = 4 + d ≥ 4` (`d ≥ 0`): every single Bernstein coefficient
    is a polynomial in `d` with strictly positive integer coefficients (minimum constant term `38016 > 0`). -/
theorem d_ge_4_subcase_D_bernstein (d x b : ℝ) (hd : 0 ≤ d)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    let D : ℝ := 4 + d
    let R : ℝ := 2 + x * (2 + d)
    let E : ℝ := (1 / 3 - b / 12) * R ^ 2
    0 < 16 * (R - 1) * E + 16 * (4 * R * E - R ^ 3) / 9 -
        (32 * (2 * D - 3) / (D * (D - 1))) * E ^ 2 +
        (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 3 := by
  intro D R E
  set u : ℝ := 1 - x
  set v : ℝ := 1 - b
  have hD : 0 < D := by dsimp [D]; linarith
  have hDm1 : 0 < D - 1 := by dsimp [D]; linarith
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hdenom : 0 < 81 * D ^ 2 * (D - 1) ^ 2 := by positivity
  have hxu : 0 < u ^ 6 + x ^ 6 := by
    rcases le_or_gt (1 / 2 : ℝ) x with hx | hx
    · have : 0 < x ^ 6 := by positivity
      have : 0 ≤ u ^ 6 := by positivity
      linarith
    · have hu_pos : 0 < u := by dsimp [u]; linarith
      have : 0 < u ^ 6 := by positivity
      have : 0 ≤ x ^ 6 := by positivity
      linarith
  have hbv : 0 < v ^ 3 + b ^ 3 := by
    rcases le_or_gt (1 / 2 : ℝ) b with hb | hb
    · have : 0 < b ^ 3 := by positivity
      have : 0 ≤ v ^ 3 := by positivity
      linarith
    · have hv_pos : 0 < v := by dsimp [v]; linarith
      have : 0 < v ^ 3 := by positivity
      have : 0 ≤ b ^ 3 := by positivity
      linarith
  have hrem_eq :
      81 * D ^ 2 * (D - 1) ^ 2 *
        (16 * (R - 1) * E + 16 * (4 * R * E - R ^ 3) / 9 -
         (32 * (2 * D - 3) / (D * (D - 1))) * E ^ 2 +
         (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 3) -
      38016 * (u ^ 6 + x ^ 6) * (v ^ 3 + b ^ 3) =
      (2112 * d ^ 4 + 20352 * d ^ 3 + 66624 * d ^ 2 + 91136 * d + 6016) * u ^ 6 * v ^ 3 +
      (5520 * d ^ 4 + 54240 * d ^ 3 + 184080 * d ^ 2 + 266112 * d + 140544) * u ^ 6 * b * v ^ 2 +
      (4704 * d ^ 4 + 46848 * d ^ 3 + 162816 * d ^ 2 + 243360 * d + 134784) * u ^ 6 * b ^ 2 * v +
      (1296 * d ^ 4 + 12960 * d ^ 3 + 45360 * d ^ 2 + 68256 * d) * u ^ 6 * b ^ 3 +
      (4032 * d ^ 5 + 58752 * d ^ 4 + 317376 * d ^ 3 + 796416 * d ^ 2 + 940032 * d + 417792) * x * u ^ 5 * v ^ 3 +
      (10656 * d ^ 5 + 157536 * d ^ 4 + 871776 * d ^ 3 + 2270880 * d ^ 2 + 2831616 * d + 1368576) * x * u ^ 5 * b * v ^ 2 +
      (9216 * d ^ 5 + 137664 * d ^ 4 + 774720 * d ^ 3 + 2068416 * d ^ 2 + 2666304 * d + 1347840) * x * u ^ 5 * b ^ 2 * v +
      (2592 * d ^ 5 + 38880 * d ^ 4 + 220320 * d ^ 3 + 593568 * d ^ 2 + 772416 * d + 393984) * x * u ^ 5 * b ^ 3 +
      (2448 * d ^ 6 + 50400 * d ^ 5 + 401040 * d ^ 4 + 1587072 * d ^ 3 + 3308160 * d ^ 2 + 3466752 * d + 1425408) * x ^ 2 * u ^ 4 * v ^ 3 +
      (6516 * d ^ 6 + 136008 * d ^ 5 + 1104948 * d ^ 4 + 4505616 * d ^ 3 + 9799488 * d ^ 2 + 10902528 * d + 4893696) * x ^ 2 * u ^ 4 * b * v ^ 2 +
      (5688 * d ^ 6 + 119952 * d ^ 5 + 989352 * d ^ 4 + 4119120 * d ^ 3 + 9209952 * d ^ 2 + 10615968 * d + 4987008) * x ^ 2 * u ^ 4 * b ^ 2 * v +
      (1620 * d ^ 6 + 34344 * d ^ 5 + 285444 * d ^ 4 + 1200096 * d ^ 3 + 2713824 * d ^ 2 + 3164832 * d + 1503360) * x ^ 2 * u ^ 4 * b ^ 3 +
      (480 * d ^ 7 + 14784 * d ^ 6 + 170976 * d ^ 5 + 1000832 * d ^ 4 + 3256576 * d ^ 3 + 5944320 * d ^ 2 + 5672960 * d + 2179072) * x ^ 3 * u ^ 3 * v ^ 3 +
      (1284 * d ^ 7 + 40224 * d ^ 6 + 475908 * d ^ 5 + 2870280 * d ^ 4 + 9715824 * d ^ 3 + 18697248 * d ^ 2 + 19169280 * d + 8151552) * x ^ 3 * u ^ 3 * b * v ^ 2 +
      (1128 * d ^ 7 + 35808 * d ^ 6 + 430968 * d ^ 5 + 2655360 * d ^ 4 + 9229824 * d ^ 3 + 18351360 * d ^ 2 + 19574784 * d + 8736768) * x ^ 3 * u ^ 3 * b ^ 2 * v +
      (324 * d ^ 7 + 10368 * d ^ 6 + 126036 * d ^ 5 + 785592 * d ^ 4 + 2766096 * d ^ 3 + 5575392 * d ^ 2 + 6027264 * d + 2723328) * x ^ 3 * u ^ 3 * b ^ 3 +
      (864 * d ^ 7 + 19584 * d ^ 6 + 183936 * d ^ 5 + 925920 * d ^ 4 + 2692608 * d ^ 3 + 4517184 * d ^ 2 + 4041216 * d + 1471488) * x ^ 4 * u ^ 2 * v ^ 3 +
      (2412 * d ^ 7 + 56376 * d ^ 6 + 549036 * d ^ 5 + 2889072 * d ^ 4 + 8883216 * d ^ 3 + 16009776 * d ^ 2 + 15737472 * d + 6531840) * x ^ 4 * u ^ 2 * b * v ^ 2 +
      (2196 * d ^ 7 + 52506 * d ^ 6 + 524466 * d ^ 5 + 2840760 * d ^ 4 + 9031248 * d ^ 3 + 16915680 * d ^ 2 + 17376768 * d + 7589376) * x ^ 4 * u ^ 2 * b ^ 2 * v +
      (648 * d ^ 7 + 15714 * d ^ 6 + 159246 * d ^ 5 + 875448 * d ^ 4 + 2825280 * d ^ 3 + 5369328 * d ^ 2 + 5588352 * d + 2467584) * x ^ 4 * u ^ 2 * b ^ 3 +
      (288 * d ^ 7 + 6144 * d ^ 6 + 54816 * d ^ 5 + 264576 * d ^ 4 + 744768 * d ^ 3 + 1220352 * d ^ 2 + 1072128 * d + 380928) * x ^ 5 * u * v ^ 3 +
      (972 * d ^ 7 + 21600 * d ^ 6 + 202572 * d ^ 5 + 1039896 * d ^ 4 + 3160944 * d ^ 3 + 5705280 * d ^ 2 + 5679360 * d + 2405376) * x ^ 5 * u * b * v ^ 2 +
      (1008 * d ^ 7 + 22932 * d ^ 6 + 220860 * d ^ 5 + 1168272 * d ^ 4 + 3671712 * d ^ 3 + 6873984 * d ^ 2 + 7119360 * d + 3151872) * x ^ 5 * u * b ^ 2 * v +
      (324 * d ^ 7 + 7452 * d ^ 6 + 72576 * d ^ 5 + 388152 * d ^ 4 + 1232496 * d ^ 3 + 2327616 * d ^ 2 + 2426112 * d + 1078272) * x ^ 5 * u * b ^ 3 +
      (32 * d ^ 7 + 688 * d ^ 6 + 6240 * d ^ 5 + 30928 * d ^ 4 + 90368 * d ^ 3 + 155136 * d ^ 2 + 143360 * d + 15232) * x ^ 6 * v ^ 3 +
      (132 * d ^ 7 + 2964 * d ^ 6 + 28284 * d ^ 5 + 148812 * d ^ 4 + 466752 * d ^ 3 + 873600 * d ^ 2 + 903168 * d + 396288) * x ^ 6 * b * v ^ 2 +
      (156 * d ^ 7 + 3570 * d ^ 6 + 34770 * d ^ 5 + 186960 * d ^ 4 + 600000 * d ^ 3 + 1150464 * d ^ 2 + 1221120 * d + 552960) * x ^ 6 * b ^ 2 * v +
      (54 * d ^ 7 + 1242 * d ^ 6 + 12150 * d ^ 5 + 65556 * d ^ 4 + 210816 * d ^ 3 + 404352 * d ^ 2 + 428544 * d + 155520) * x ^ 6 * b ^ 3 := by
    have hDne : D ≠ 0 := hD.ne'
    have hDm1ne : D - 1 ≠ 0 := hDm1.ne'
    field_simp [hDne, hDm1ne]
    dsimp [D, R, E, u, v]
    ring
  have hrem_nn : 0 ≤
      81 * D ^ 2 * (D - 1) ^ 2 *
        (16 * (R - 1) * E + 16 * (4 * R * E - R ^ 3) / 9 -
         (32 * (2 * D - 3) / (D * (D - 1))) * E ^ 2 +
         (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 3) -
      38016 * (u ^ 6 + x ^ 6) * (v ^ 3 + b ^ 3) := by
    rw [hrem_eq]; positivity
  have hlb_pos : 0 < 38016 * (u ^ 6 + x ^ 6) * (v ^ 3 + b ^ 3) := by positivity
  have hprod_pos : 0 < 81 * D ^ 2 * (D - 1) ^ 2 *
      (16 * (R - 1) * E + 16 * (4 * R * E - R ^ 3) / 9 -
       (32 * (2 * D - 3) / (D * (D - 1))) * E ^ 2 +
       (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 3) := by linarith
  exact (mul_pos_iff_of_pos_left hdenom).mp hprod_pos

set_option maxHeartbeats 400000 in
/-- **Self-Contained All-`D ≥ 4` Constant-Link `SU(2)` Strict Positivity & Zero Classification:**
    Proves directly from our exact star + skew-hexagon formula `delta_D_su2_exact` (with ZERO
    dependency on Paper #6!) that for EVERY `D ≥ 4` and EVERY `E > 0`, `Δ_D > 0` strictly! -/
theorem const_link_su2_all_D_ge_4_strict_pos (D : ℝ) (hD4 : 4 ≤ D)
    (R E detM sum_rc : ℝ)
    (hR0 : 0 ≤ R) (hRD : R ≤ D) (hEpos : 0 < E) (hE_le : 3 * E ≤ R ^ 2)
    (hdet0 : 0 ≤ detM) (hschur : 4 * R * E - R ^ 3 ≤ 9 * detM)
    (hrc_R : sum_rc ≤ R * E) (hrc_2 : sum_rc ≤ 2 * E) :
    0 < 16 * R * E - 8 * sum_rc + 16 * detM -
        (32 * (2 * D - 3) / (D * (D - 1))) * E ^ 2 +
        (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 3 := by
  have hDpos : 0 < D := by linarith
  have hDm1 : 0 < D - 1 := by linarith
  have hDm2 : 0 < D - 2 := by linarith
  have hcubic_pos : 0 < (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 3 := by positivity
  by_cases hR2 : R ≤ 2
  · by_cases hE4 : 4 * E ≤ R ^ 2
    · -- Subcase A: R ≤ 2, 4*E ≤ R^2 => 2*E ≤ R and 2*(2D-3)/(D(D-1)) ≤ 1 (since D≥4 => D^2-5D+6 ≥ 2 > 0)!
      have hcoef : (32 * (2 * D - 3) / (D * (D - 1))) * E ^ 2 ≤ 16 * E ^ 2 := by
        have hratio : 2 * (2 * D - 3) ≤ D * (D - 1) := by nlinarith
        have hdiv : 32 * (2 * D - 3) / (D * (D - 1)) ≤ 16 := by
          rw [div_le_iff₀ (mul_pos hDpos hDm1)]; linarith
        exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg E)
      have h1 : 16 * R * E - 8 * sum_rc ≥ 8 * R * E := by linarith
      have h2 : 2 * E ≤ R := by nlinarith
      have h3 : 16 * E ^ 2 ≤ 8 * R * E := by nlinarith
      linarith
    · -- Subcase B: R ≤ 2, 4*E > R^2 => E = t*R^2, t ∈ (1/4, 1/3]
      push Not at hE4
      have hRgt : 0 < R := by nlinarith
      set t := E / R ^ 2
      have ht_lo : (1 / 4 : ℝ) ≤ t := by dsimp [t]; rw [le_div_iff₀ (sq_pos_of_pos hRgt)]; linarith
      have ht_hi : t ≤ 1 / 3 := by dsimp [t]; rw [div_le_iff₀ (sq_pos_of_pos hRgt)]; linarith
      have hEeq : E = t * R ^ 2 := by dsimp [t]; field_simp [hRgt.ne']
      -- Compare coeff of E^2: for D ≥ 4, (2D-3)/(D(D-1)) ≤ 5/12!
      have hcoef : 32 * (2 * D - 3) / (D * (D - 1)) ≤ 40 / 3 := by
        rw [div_le_iff₀ (mul_pos hDpos hDm1)]
        have : 0 ≤ (D - 4) * (5 * D - 1) := by nlinarith
        nlinarith
      have hE2_le : (32 * (2 * D - 3) / (D * (D - 1))) * E ^ 2 ≤ (40 / 3 : ℝ) * E ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg E)
      have hstep : 8 * R * E + 16 * (4 * R * E - R ^ 3) / 9 - (40 / 3 : ℝ) * E ^ 2 <
          16 * R * E - 8 * sum_rc + 16 * detM - (32 * (2 * D - 3) / (D * (D - 1))) * E ^ 2 +
          (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 3 := by linarith
      -- Since R ≤ 2, E^2 = t^2 * R^4 ≤ 2 * t^2 * R^3, so:
      -- 8*R*E + 16/9*(4RE - R^3) - (40/3)*E^2 ≥ R^3 * ( (8 + 64/9)*t - 16/9 - (80/3)*t^2 )
      -- = (8/9)*R^3 * (17*t - 2 - 30*t^2) ≥ (8/27)*R^3 > 0 on t ∈ [1/4, 1/3]!
      have hR4_le : t ^ 2 * R ^ 4 ≤ 2 * t ^ 2 * R ^ 3 := by
        have : 0 ≤ t ^ 2 * R ^ 3 := by positivity
        nlinarith
      have hpoly : (8 / 9 : ℝ) * R ^ 3 * (17 * t - 2 - 30 * t ^ 2) ≤
          8 * R * E + 16 * (4 * R * E - R ^ 3) / 9 - (40 / 3 : ℝ) * E ^ 2 := by
        rw [hEeq]; nlinarith
      have hquad : (1 / 3 : ℝ) ≤ 17 * t - 2 - 30 * t ^ 2 := by
        have hfac : (17 * t - 2 - 30 * t ^ 2) - 1 / 3 = (1 / 3 - t) * (30 * t - 7) := by ring
        have h1 : 0 ≤ 1 / 3 - t := by linarith
        have h2 : 0 ≤ 30 * t - 7 := by linarith
        nlinarith
      have hR3p : 0 < (8 / 9 : ℝ) * R ^ 3 := by positivity
      nlinarith
  · push Not at hR2
    set d : ℝ := D - 4
    have hd0 : 0 ≤ d := by dsimp [d]; linarith
    have hDeq : D = 4 + d := by dsimp [d]; ring
    set x : ℝ := (R - 2) / (2 + d)
    have h2d : 0 < 2 + d := by linarith
    have hx0 : 0 ≤ x := by dsimp [x]; exact div_nonneg (by linarith) h2d.le
    have hx1 : x ≤ 1 := by dsimp [x]; rw [div_le_iff₀ h2d]; linarith
    have hReq : R = 2 + x * (2 + d) := by dsimp [x]; field_simp [h2d.ne']; ring
    by_cases hE4 : 4 * E ≤ R ^ 2
    · -- Subcase C: R ∈ (2, D], E ≤ R^2/4 => quadratic in E decreasing on [0, R^2/4], apply Bernstein!
      have hstep : E * (16 * (R - 1) - (32 * (2 * D - 3) / (D * (D - 1))) * E +
          (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 2) ≤
          16 * R * E - 8 * sum_rc + 16 * detM - (32 * (2 * D - 3) / (D * (D - 1))) * E ^ 2 +
          (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 3 := by
        have h1 : 16 * (R - 1) * E ≤ 16 * R * E - 8 * sum_rc + 16 * detM := by linarith
        have h2 : E * (16 * (R - 1) - (32 * (2 * D - 3) / (D * (D - 1))) * E +
            (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 2) =
            16 * (R - 1) * E - (32 * (2 * D - 3) / (D * (D - 1))) * E ^ 2 +
            (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 3 := by ring
        linarith
      have hEmon :
          16 * (R - 1) - (32 * (2 * D - 3) / (D * (D - 1))) * (R ^ 2 / 4) +
          (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * (R ^ 2 / 4) ^ 2 ≤
          16 * (R - 1) - (32 * (2 * D - 3) / (D * (D - 1))) * E +
          (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 2 := by
        have hdiff :
            (16 * (R - 1) - (32 * (2 * D - 3) / (D * (D - 1))) * E +
              (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 2) -
            (16 * (R - 1) - (32 * (2 * D - 3) / (D * (D - 1))) * (R ^ 2 / 4) +
              (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * (R ^ 2 / 4) ^ 2) =
            (R ^ 2 / 4 - E) * (32 * (2 * D - 3) / (D * (D - 1)) -
              (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * (E + R ^ 2 / 4)) := by ring
        have h1 : 0 ≤ R ^ 2 / 4 - E := by linarith
        have hER : E + R ^ 2 / 4 ≤ D ^ 2 / 2 := by nlinarith
        have hbr : 0 ≤ 32 * (2 * D - 3) / (D * (D - 1)) -
            (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * (E + R ^ 2 / 4) := by
          have hstep2 : (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * (E + R ^ 2 / 4) ≤
              (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * (D ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hER (by positivity)
          have hcmp : (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * (D ^ 2 / 2) ≤
              32 * (2 * D - 3) / (D * (D - 1)) := by
            have hdn : 0 < 3 * D ^ 2 * (D - 1) ^ 2 := by positivity
            rw [← sub_nonneg]
            have hrew : 32 * (2 * D - 3) / (D * (D - 1)) -
                (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * (D ^ 2 / 2) =
                32 * D * (4 * D ^ 2 - 11 * D + 9) / (3 * D ^ 2 * (D - 1) ^ 2) := by
              field_simp [hDpos.ne', hDm1.ne']; ring
            rw [hrew]
            apply div_nonneg _ hdn.le
            have hq : 0 ≤ 4 * D ^ 2 - 11 * D + 9 := by nlinarith
            exact mul_nonneg (by linarith) hq
          linarith
        have hprod : 0 ≤ (R ^ 2 / 4 - E) * (32 * (2 * D - 3) / (D * (D - 1)) -
            (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * (E + R ^ 2 / 4)) := mul_nonneg h1 hbr
        linarith only [hdiff, hprod]
      have hbern := d_ge_4_subcase_C_bernstein d x hd0 hx0 hx1
      rw [← hDeq, ← hReq] at hbern
      nlinarith
    · -- Subcase D: R ∈ (2, D], E ∈ (R^2/4, R^2/3] => 28-term all-D Bernstein!
      push Not at hE4
      have hRpos : 0 < R := by linarith
      set b := 4 - 12 * E / R ^ 2
      have hb0 : 0 ≤ b := by
        dsimp [b]; have : 12 * E / R ^ 2 ≤ 4 := by rw [div_le_iff₀ (sq_pos_of_pos hRpos)]; linarith
        linarith
      have hb1 : b ≤ 1 := by
        dsimp [b]; have : 3 ≤ 12 * E / R ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hRpos)]; linarith
        linarith
      have hEeq : E = (1 / 3 - b / 12) * R ^ 2 := by dsimp [b]; field_simp [hRpos.ne']; ring
      have hbern := d_ge_4_subcase_D_bernstein d x b hd0 hx0 hx1 hb0 hb1
      dsimp only at hbern
      rw [← hDeq, ← hReq, ← hEeq] at hbern
      linarith

theorem const_link_su2_all_D_ge_4_positivity (D : ℝ) (hD4 : 4 ≤ D)
    (R E detM sum_rc : ℝ)
    (hR0 : 0 ≤ R) (hRD : R ≤ D) (hE0 : 0 ≤ E) (hE_le : 3 * E ≤ R ^ 2)
    (hdet0 : 0 ≤ detM) (hschur : 4 * R * E - R ^ 3 ≤ 9 * detM)
    (hrc_R : sum_rc ≤ R * E) (hrc_2 : sum_rc ≤ 2 * E) :
    0 ≤ 16 * R * E - 8 * sum_rc + 16 * detM -
        (32 * (2 * D - 3) / (D * (D - 1))) * E ^ 2 +
        (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 3 := by
  by_cases hE : E = 0
  · subst hE; linarith
  · exact (const_link_su2_all_D_ge_4_strict_pos D hD4 R E detM sum_rc hR0 hRD
      (lt_of_le_of_ne hE0 (Ne.symm hE)) hE_le hdet0 hschur hrc_R hrc_2).le

theorem const_link_su2_all_D_ge_4_eq_zero_iff (D : ℝ) (hD4 : 4 ≤ D)
    (R E detM sum_rc : ℝ)
    (hR0 : 0 ≤ R) (hRD : R ≤ D) (hE0 : 0 ≤ E) (hE_le : 3 * E ≤ R ^ 2)
    (hdet0 : 0 ≤ detM) (hschur : 4 * R * E - R ^ 3 ≤ 9 * detM)
    (hrc_R : sum_rc ≤ R * E) (hrc_2 : sum_rc ≤ 2 * E)
    (hzero : 16 * R * E - 8 * sum_rc + 16 * detM -
        (32 * (2 * D - 3) / (D * (D - 1))) * E ^ 2 +
        (128 * (D - 2) / (3 * D ^ 2 * (D - 1) ^ 2)) * E ^ 3 = 0) :
    E = 0 := by
  by_contra hE
  have hpos := const_link_su2_all_D_ge_4_strict_pos D hD4 R E detM sum_rc hR0 hRD
    (lt_of_le_of_ne hE0 (Ne.symm hE)) hE_le hdet0 hschur hrc_R hrc_2
  linarith

end Envelope7
