module
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# U(N) cube links and local cost identities

The finite matrix model realizes six shortest paths across a unit
three-cube from twelve unitary links. Its holonomies reproduce the six
faces and four equators. A sum-of-squares identity expresses the two
local cost deficits in terms of Frobenius residuals.
-/

@[expose] public noncomputable section

namespace Envelope4D

open scoped Matrix.Norms.Frobenius

abbrev M (ι : Type) := Matrix ι ι ℂ
abbrev G (ι : Type) [Fintype ι] [DecidableEq ι] := ↥(unitary (M ι))

variable {ι : Type} [Fintype ι]

abbrev dim (ι : Type) [Fintype ι] : ℝ := Fintype.card ι
def tr (a : M ι) : ℝ := a.trace.re
def dot (a b : M ι) : ℝ := tr (a * star b)
def ns (a : M ι) : ℝ := dot a a

scoped notation "⟪" a "," b "⟫" => Envelope4D.dot a b

theorem tr_add (a b : M ι) : tr (a + b) = tr a + tr b := by
  simp [tr]

theorem tr_sub (a b : M ι) : tr (a - b) = tr a - tr b := by
  simp [tr]

theorem tr_neg (a : M ι) : tr (-a) = -tr a := by
  simp [tr]

theorem tr_smul (c : ℝ) (a : M ι) : tr (c • a) = c * tr a := by
  simp [tr]

theorem tr_one [DecidableEq ι] : tr (1 : M ι) = dim ι := by
  simp [tr, dim]

theorem re_cyc (p q : M ι) : tr (p * q) = tr (q * p) := by
  unfold tr
  rw [Matrix.trace_mul_comm]

theorem tr_star (p : M ι) : tr (star p) = tr p := by
  simp [tr, Matrix.star_eq_conjTranspose]

theorem dot_comm (a b : M ι) : ⟪b, a⟫ = ⟪a, b⟫ := by
  rw [dot, ← tr_star, star_mul, star_star, dot]

theorem dot_add_left (x y z : M ι) : ⟪x + y, z⟫ = ⟪x, z⟫ + ⟪y, z⟫ := by
  simp [dot, tr, add_mul]

theorem dot_sub_left (x y z : M ι) : ⟪x - y, z⟫ = ⟪x, z⟫ - ⟪y, z⟫ := by
  simp [dot, tr, sub_mul]

theorem dot_add_right (x y z : M ι) : ⟪x, y + z⟫ = ⟪x, y⟫ + ⟪x, z⟫ := by
  simp [dot, tr, mul_add]

theorem dot_sub_right (x y z : M ι) : ⟪x, y - z⟫ = ⟪x, y⟫ - ⟪x, z⟫ := by
  simp [dot, tr, mul_sub]

theorem dot_neg_left (x y : M ι) : ⟪-x, y⟫ = -⟪x, y⟫ := by
  simp [dot, tr]

theorem dot_neg_right (x y : M ι) : ⟪x, -y⟫ = -⟪x, y⟫ := by
  simp [dot, tr]

theorem dot_smul_left (c : ℝ) (x y : M ι) : ⟪c • x, y⟫ = c * ⟪x, y⟫ := by
  simp [dot, tr]

theorem dot_smul_right (c : ℝ) (x y : M ι) : ⟪x, c • y⟫ = c * ⟪x, y⟫ := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem ns_eq (x : M ι) : ns x = ‖x‖ ^ 2 := by
  simp only [ns, dot, tr, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem ns_nonneg (x : M ι) : 0 ≤ ns x := by
  rw [ns_eq]; positivity

theorem ns_eq_zero_iff (x : M ι) : ns x = 0 ↔ x = 0 := by
  rw [ns_eq, sq_eq_zero_iff, norm_eq_zero]

theorem ns_star (x : M ι) : ns (star x) = ns x := by
  rw [ns, dot, star_star, re_cyc]; rfl

theorem ns_neg (x : M ι) : ns (-x) = ns x := by
  simp [ns, dot, tr]

theorem ns_smul (c : ℝ) (x : M ι) : ns (c • x) = c ^ 2 * ns x := by
  rw [ns, dot_smul_left, dot_smul_right]
  change c * (c * ns x) = c ^ 2 * ns x
  ring

theorem ns_add (x y : M ι) : ns (x + y) = ns x + ns y + 2 * ⟪x, y⟫ := by
  simp only [ns, dot_add_right, dot_comm]
  ring

theorem ns_sub (x y : M ι) : ns (x - y) = ns x + ns y - 2 * ⟪x, y⟫ := by
  simp only [ns, dot_sub_right, dot_comm]
  ring

theorem ns_add_le_weighted (r : ℝ) (hr : 0 < r) (x y : M ι) :
    ns (x + y) ≤ (1 + r) * ns x + (1 + 1 / r) * ns y := by
  have h : 0 ≤ ns (Real.sqrt r • x - (1 / Real.sqrt r) • y) := ns_nonneg _
  rw [ns_sub, ns_smul, ns_smul, dot_smul_left, dot_smul_right] at h
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (le_of_lt hr)
  have hpos : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
  have hinv : (1 / Real.sqrt r) ^ 2 = 1 / r := by
    rw [div_pow, one_pow, hsq]
  have hprod : Real.sqrt r * (1 / Real.sqrt r) = 1 := by field_simp [hpos]
  rw [hsq, hinv] at h
  have hmul : Real.sqrt r * ((1 / Real.sqrt r) * ⟪x, y⟫) = ⟪x, y⟫ := by
    rw [← mul_assoc, hprod, one_mul]
  rw [hmul] at h
  rw [ns_add]
  linarith

variable [DecidableEq ι]

theorem inv_coe (x : G ι) : ((x⁻¹ : G ι) : M ι) = star (x : M ι) := rfl
theorem mul_coe (x y : G ι) : ((x * y : G ι) : M ι) = (x : M ι) * (y : M ι) := rfl
theorem unit_mul_star (x : G ι) : (x : M ι) * star (x : M ι) = 1 := x.property.2
theorem unit_star_mul (x : G ι) : star (x : M ι) * (x : M ι) = 1 := x.property.1

theorem unit_sq (x : G ι) : ns (x : M ι) = dim ι := by
  simp [ns, dot, tr, dim]

theorem dot_one_right (x : M ι) : ⟪x, (1 : M ι)⟫ = tr x := by
  simp [dot]

theorem strip_right (a b : M ι) (x : G ι) :
    ⟪a * (x : M ι), b * (x : M ι)⟫ = ⟪a, b⟫ := by
  simp only [dot, star_mul, mul_assoc]
  rw [← mul_assoc (x : M ι), unit_mul_star, one_mul]

theorem strip_left (x : G ι) (a b : M ι) :
    ⟪(x : M ι) * a, (x : M ι) * b⟫ = ⟪a, b⟫ := by
  rw [dot, star_mul, mul_assoc, re_cyc]
  simp only [mul_assoc, unit_star_mul, mul_one, dot]

theorem ns_mul_unit_right (a : M ι) (x : G ι) : ns (a * (x : M ι)) = ns a :=
  strip_right a a x

theorem ns_mul_unit_left (x : G ι) (a : M ι) : ns ((x : M ι) * a) = ns a :=
  strip_left x a a

theorem ns_mul_star_right (a : M ι) (x : G ι) : ns (a * star (x : M ι)) = ns a := by
  rw [← inv_coe, ns_mul_unit_right]

theorem ns_mul_star_left (x : G ι) (a : M ι) : ns (star (x : M ι) * a) = ns a := by
  rw [← inv_coe, ns_mul_unit_left]

/-- Raw Wilson cost between two unitary holonomies. -/
def cost (x y : G ι) : ℝ := dim ι - ⟪(x : M ι), (y : M ι)⟫

theorem cost_comm (x y : G ι) : cost x y = cost y x := by
  simp only [cost, dot_comm]

theorem cost_eq_half_ns_sub (x y : G ι) :
    cost x y = (1 / 2 : ℝ) * ns ((x : M ι) - (y : M ι)) := by
  rw [ns_sub, unit_sq, unit_sq, cost]; ring

theorem cost_eq_two_dim_sub_half_ns_add (x y : G ι) :
    cost x y = 2 * dim ι - (1 / 2 : ℝ) * ns ((x : M ι) + (y : M ι)) := by
  rw [ns_add, unit_sq, unit_sq, cost]; ring

theorem cost_nonneg (x y : G ι) : 0 ≤ cost x y := by
  rw [cost_eq_half_ns_sub]; linarith [ns_nonneg ((x : M ι) - (y : M ι))]

/-- A six-tuple of unitary shortest-path holonomies encoding a unit 3-cube. -/
structure Hex (ι : Type) [Fintype ι] [DecidableEq ι] where
  a : G ι
  b : G ι
  c : G ι
  d : G ι
  e : G ι
  f : G ι

namespace Hex

variable (h : Hex ι)

def W : G ι := h.b * h.c⁻¹ * h.d * h.e⁻¹ * h.f * h.a⁻¹

def Sf : ℝ :=
  cost h.a h.b + cost h.b h.c + cost h.c h.d + cost h.d h.e + cost h.e h.f + cost h.f h.a

def Sh : ℝ :=
  cost h.a h.d + cost h.b h.e + cost h.c h.f + (dim ι - tr (h.W : M ι))

def u1 : M ι := (h.a : M ι) + (h.d : M ι)
def u2 : M ι := (h.b : M ι) + (h.e : M ι)
def u3 : M ι := (h.c : M ι) + (h.f : M ι)
def z : M ι := (h.a : M ι) - (h.b : M ι) + (h.c : M ι) - (h.d : M ι) + (h.e : M ι) - (h.f : M ι)
def q : ℝ := ns (h.u1 - h.u2) + ns (h.u2 - h.u3) + ns (h.u3 - h.u1)


/-- Corner plaquettes of the 3-cube at the base vertex `x`:
    `P01 = a f^*`, `P02 = b c^*`, `P12 = e d^*`. -/
def P01 : G ι := h.a * h.f⁻¹
def P02 : G ι := h.b * h.c⁻¹
def P12 : G ι := h.e * h.d⁻¹

/-- Opposite faces parallel-transported to `x`. -/
def P12_opp : G ι := h.a * h.b⁻¹
def P01_opp : G ι := h.c * h.d⁻¹
def P02_opp : G ι := h.e * h.f⁻¹

/-- The three single-vertex plaquette residuals `e1, e2, e3`. -/
def e1 : M ι := (h.P01 : M ι) + (h.P02 : M ι) - 1
def e2 : M ι := (h.P12 : M ι) + (h.P02 : M ι) - 1
def e3 : M ι := (h.P12 : M ι) + star (h.P01 : M ι) - 1

/-- The three half-alternating combinations `v1, v2, v3`. -/
def v1 : M ι := (h.a : M ι) - (h.b : M ι) + (h.c : M ι)
def v2 : M ι := -(h.b : M ι) + (h.c : M ι) - (h.d : M ι)
def v3 : M ι := (h.d : M ι) - (h.e : M ι) + (h.f : M ι)

theorem W_cost_eq : dim ι - tr (h.W : M ι) = 2 * dim ι - (1 / 2 : ℝ) * ns ((h.W : M ι) + 1) := by
  have h1 : ns ((h.W : M ι) + 1) = dim ι + dim ι + 2 * tr (h.W : M ι) := by
    rw [ns_add, unit_sq, ns, dot_one_right, tr_one, dot_one_right]
  linarith

theorem W_eq_corner_plaqs :
    (h.W : M ι) = (h.P02 : M ι) * star (h.P12 : M ι) * star (h.P01 : M ι) := by
  unfold W P02 P12 P01
  simp only [mul_coe, inv_coe, star_mul, star_star, mul_assoc]

theorem eight_dim_sub_Sh :
    8 * dim ι - h.Sh = (1 / 2 : ℝ) * (ns h.u1 + ns h.u2 + ns h.u3 + ns ((h.W : M ι) + 1)) := by
  unfold Sh u1 u2 u3
  rw [cost_eq_two_dim_sub_half_ns_add, cost_eq_two_dim_sub_half_ns_add,
      cost_eq_two_dim_sub_half_ns_add, W_cost_eq]
  ring

theorem Sh_le_eight_dim : h.Sh ≤ 8 * dim ι := by
  have h1 := h.eight_dim_sub_Sh
  have hz1 := ns_nonneg h.u1
  have hz2 := ns_nonneg h.u2
  have hz3 := ns_nonneg h.u3
  have hzW := ns_nonneg ((h.W : M ι) + 1)
  linarith

theorem q_nonneg : 0 ≤ h.q := by
  unfold q
  linarith [ns_nonneg (h.u1 - h.u2), ns_nonneg (h.u2 - h.u3), ns_nonneg (h.u3 - h.u1)]

/-- Fundamental algebraic identity relating `q`, `ns z`, `Sf`, and the three straight equators. -/
theorem straight_equators_identity :
    cost h.a h.d + cost h.b h.e + cost h.c h.f = 2 * h.Sf - (1 / 2 : ℝ) * (h.q + ns h.z) := by
  unfold Sf q z u1 u2 u3 cost
  have hq1 : ns ((h.a : M ι) + (h.d : M ι) - ((h.b : M ι) + (h.e : M ι))) =
      4 * dim ι + 2 * ⟪(h.a : M ι), (h.d : M ι)⟫ + 2 * ⟪(h.b : M ι), (h.e : M ι)⟫
      - 2 * ⟪(h.a : M ι), (h.b : M ι)⟫ - 2 * ⟪(h.a : M ι), (h.e : M ι)⟫
      - 2 * ⟪(h.d : M ι), (h.b : M ι)⟫ - 2 * ⟪(h.d : M ι), (h.e : M ι)⟫ := by
    rw [ns_sub, ns_add, ns_add, unit_sq, unit_sq, unit_sq, unit_sq]
    simp only [dot_add_left, dot_add_right]
    ring
  have hq2 : ns ((h.b : M ι) + (h.e : M ι) - ((h.c : M ι) + (h.f : M ι))) =
      4 * dim ι + 2 * ⟪(h.b : M ι), (h.e : M ι)⟫ + 2 * ⟪(h.c : M ι), (h.f : M ι)⟫
      - 2 * ⟪(h.b : M ι), (h.c : M ι)⟫ - 2 * ⟪(h.b : M ι), (h.f : M ι)⟫
      - 2 * ⟪(h.e : M ι), (h.c : M ι)⟫ - 2 * ⟪(h.e : M ι), (h.f : M ι)⟫ := by
    rw [ns_sub, ns_add, ns_add, unit_sq, unit_sq, unit_sq, unit_sq]
    simp only [dot_add_left, dot_add_right]
    ring
  have hq3 : ns ((h.c : M ι) + (h.f : M ι) - ((h.a : M ι) + (h.d : M ι))) =
      4 * dim ι + 2 * ⟪(h.c : M ι), (h.f : M ι)⟫ + 2 * ⟪(h.a : M ι), (h.d : M ι)⟫
      - 2 * ⟪(h.c : M ι), (h.a : M ι)⟫ - 2 * ⟪(h.c : M ι), (h.d : M ι)⟫
      - 2 * ⟪(h.f : M ι), (h.a : M ι)⟫ - 2 * ⟪(h.f : M ι), (h.d : M ι)⟫ := by
    rw [ns_sub, ns_add, ns_add, unit_sq, unit_sq, unit_sq, unit_sq]
    simp only [dot_add_left, dot_add_right]
    ring
  have hz : ns ((h.a : M ι) - (h.b : M ι) + (h.c : M ι) - (h.d : M ι) + (h.e : M ι) - (h.f : M ι)) =
      6 * dim ι
      - 2 * ⟪(h.a : M ι), (h.b : M ι)⟫ + 2 * ⟪(h.a : M ι), (h.c : M ι)⟫ - 2 * ⟪(h.a : M ι), (h.d : M ι)⟫
      + 2 * ⟪(h.a : M ι), (h.e : M ι)⟫ - 2 * ⟪(h.a : M ι), (h.f : M ι)⟫
      - 2 * ⟪(h.b : M ι), (h.c : M ι)⟫ + 2 * ⟪(h.b : M ι), (h.d : M ι)⟫ - 2 * ⟪(h.b : M ι), (h.e : M ι)⟫
      + 2 * ⟪(h.b : M ι), (h.f : M ι)⟫
      - 2 * ⟪(h.c : M ι), (h.d : M ι)⟫ + 2 * ⟪(h.c : M ι), (h.e : M ι)⟫ - 2 * ⟪(h.c : M ι), (h.f : M ι)⟫
      - 2 * ⟪(h.d : M ι), (h.e : M ι)⟫ + 2 * ⟪(h.d : M ι), (h.f : M ι)⟫
      - 2 * ⟪(h.e : M ι), (h.f : M ι)⟫ := by
    have hsplit : (h.a : M ι) - (h.b : M ι) + (h.c : M ι) - (h.d : M ι) + (h.e : M ι) - (h.f : M ι) =
        ((h.a : M ι) + (h.c : M ι) + (h.e : M ι)) - ((h.b : M ι) + (h.d : M ι) + (h.f : M ι)) := by abel
    rw [hsplit, ns_sub]
    have h1 : ns ((h.a : M ι) + (h.c : M ι) + (h.e : M ι)) =
        3 * dim ι + 2 * ⟪(h.a : M ι), (h.c : M ι)⟫ + 2 * ⟪(h.a : M ι), (h.e : M ι)⟫ + 2 * ⟪(h.c : M ι), (h.e : M ι)⟫ := by
      rw [ns_add, ns_add, unit_sq, unit_sq, unit_sq, dot_add_left]; ring
    have h2 : ns ((h.b : M ι) + (h.d : M ι) + (h.f : M ι)) =
        3 * dim ι + 2 * ⟪(h.b : M ι), (h.d : M ι)⟫ + 2 * ⟪(h.b : M ι), (h.f : M ι)⟫ + 2 * ⟪(h.d : M ι), (h.f : M ι)⟫ := by
      rw [ns_add, ns_add, unit_sq, unit_sq, unit_sq, dot_add_left]; ring
    rw [h1, h2]
    simp only [dot_add_left, dot_add_right]
    rw [dot_comm (h.c : M ι) (h.b : M ι), dot_comm (h.e : M ι) (h.b : M ι), dot_comm (h.e : M ι) (h.d : M ι)]
    ring
  rw [hq1, hq2, hq3, hz]
  rw [dot_comm (h.d : M ι) (h.b : M ι), dot_comm (h.e : M ι) (h.c : M ι),
      dot_comm (h.c : M ι) (h.a : M ι), dot_comm (h.f : M ι) (h.d : M ι), dot_comm (h.f : M ι) (h.a : M ι)]
  ring

/-- **Exact Non-Abelian 3-Cube Sum-of-Squares Identity.** -/
theorem cube_sos_identity :
    ((8 / 3 : ℝ) * h.Sf - h.Sh) + (8 * dim ι - h.Sh) =
      (2 / 3 : ℝ) * (ns h.z + h.q)
      + (1 / 3 : ℝ) * (ns h.u1 + ns h.u2 + ns h.u3)
      + ns ((h.W : M ι) + 1) := by
  have h1 := h.straight_equators_identity
  have h2 := h.eight_dim_sub_Sh
  have h3 : cost h.a h.d + cost h.b h.e + cost h.c h.f =
      6 * dim ι - (1 / 2 : ℝ) * (ns h.u1 + ns h.u2 + ns h.u3) := by
    unfold u1 u2 u3
    rw [cost_eq_two_dim_sub_half_ns_add, cost_eq_two_dim_sub_half_ns_add,
        cost_eq_two_dim_sub_half_ns_add]
    ring
  linarith

/-- Exact 1-term expressions for `v1, v2, v3` in terms of `z, u1, u2, u3`. -/
theorem v1_eq : h.v1 = (1 / 2 : ℝ) • (h.z + h.u1 - h.u2 + h.u3) := by
  unfold v1 z u1 u2 u3
  ext i j; simp; ring

theorem v2_eq : h.v2 = (1 / 2 : ℝ) • (h.z - h.u1 - h.u2 + h.u3) := by
  unfold v2 z u1 u2 u3
  ext i j; simp; ring

theorem v3_eq : h.v3 = (1 / 2 : ℝ) • (-h.z + h.u1 - h.u2 + h.u3) := by
  unfold v3 z u1 u2 u3
  ext i j; simp; ring

/-- Three exact 1-term single-vertex plaquette residual identities. -/
theorem e1_eq : h.e1 = -(h.v1 * star (h.c : M ι)) + (h.a : M ι) * star h.u3 := by
  unfold e1 P01 P02 v1 u3
  have hc : (h.c : M ι) * star (h.c : M ι) = 1 := unit_mul_star h.c
  simp only [mul_coe, inv_coe, star_add, add_mul, sub_mul, mul_add, neg_add, neg_sub, hc]
  abel

theorem e2_star_eq : star h.e2 = h.v2 * star (h.b : M ι) + (h.d : M ι) * star h.u2 := by
  unfold e2 P12 P02 v2 u2
  have hb : (h.b : M ι) * star (h.b : M ι) = 1 := unit_mul_star h.b
  simp only [mul_coe, inv_coe, star_sub, star_add, star_mul, star_star, star_one,
    add_mul, sub_mul, neg_mul, mul_add, hb]
  abel

theorem e3_eq : h.e3 = -(h.v3 * star (h.d : M ι)) + (h.f : M ι) * star h.u1 := by
  unfold e3 P12 P01 v3 u1
  have hd : (h.d : M ι) * star (h.d : M ι) = 1 := unit_mul_star h.d
  simp only [mul_coe, inv_coe, star_mul, star_star, star_add, add_mul, sub_mul,
    mul_add, neg_add, neg_sub, hd]
  abel

end Hex

/-- The 12 unitary link variables of a lattice unit 3-cube `[0,1]^3` along directions `(i, j, k)`. -/
structure CubeLinks (ι : Type) [Fintype ι] [DecidableEq ι] where
  i000 : G ι
  j000 : G ι
  k000 : G ι
  j100 : G ι
  k100 : G ι
  i010 : G ι
  k010 : G ι
  i001 : G ι
  j001 : G ι
  k110 : G ι
  j101 : G ι
  i011 : G ι

namespace CubeLinks

/-- The six shortest paths from `(0,0,0)` to `(1,1,1)` in cyclic order around the unit 3-cube. -/
def toHex (L : CubeLinks ι) : Hex ι where
  a := L.i000 * L.j100 * L.k110
  b := L.i000 * L.k100 * L.j101
  c := L.k000 * L.i001 * L.j101
  d := L.k000 * L.j001 * L.i011
  e := L.j000 * L.k010 * L.i011
  f := L.j000 * L.i010 * L.k110

/-- **Exact 12-Link Lattice-to-Six-Tuple Bridge (all `U(N)`, `N ≥ 1`):**
    For arbitrary non-commuting unitary links on a unit 3-cube, the six shortest paths
    `L.toHex` reproduce all three corner plaquettes, all three parallel-transported opposite
    faces, and all four genuine 6-link skew-hexagon equators (with `W = b c⁻¹ d e⁻¹ f a⁻¹`
    equal to the fourth 6-link equator around `(000,111)` conjugated by `i000`). -/
theorem toHex_bridge (L : CubeLinks ι) :
    (L.toHex.P01 = L.i000 * L.j100 * L.i010⁻¹ * L.j000⁻¹) ∧
    (L.toHex.P02 = L.i000 * L.k100 * L.i001⁻¹ * L.k000⁻¹) ∧
    (L.toHex.P12 = L.j000 * L.k010 * L.j001⁻¹ * L.k000⁻¹) ∧
    (L.toHex.P12_opp = L.i000 * (L.j100 * L.k110 * L.j101⁻¹ * L.k100⁻¹) * L.i000⁻¹) ∧
    (L.toHex.P01_opp = L.k000 * (L.i001 * L.j101 * L.i011⁻¹ * L.j001⁻¹) * L.k000⁻¹) ∧
    (L.toHex.P02_opp = L.j000 * (L.k010 * L.i011 * L.k110⁻¹ * L.i010⁻¹) * L.j000⁻¹) ∧
    (L.toHex.a * L.toHex.d⁻¹ = L.i000 * L.j100 * L.k110 * L.i011⁻¹ * L.j001⁻¹ * L.k000⁻¹) ∧
    (L.toHex.b * L.toHex.e⁻¹ = L.i000 * L.k100 * L.j101 * L.i011⁻¹ * L.k010⁻¹ * L.j000⁻¹) ∧
    (L.toHex.c * L.toHex.f⁻¹ = L.k000 * L.i001 * L.j101 * L.k110⁻¹ * L.i010⁻¹ * L.j000⁻¹) ∧
    (L.toHex.W = L.i000 * (L.k100 * L.i001⁻¹ * L.j001 * L.k010⁻¹ * L.i010 * L.j100⁻¹) * L.i000⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [toHex, Hex.P01, Hex.P02, Hex.P12, Hex.P12_opp, Hex.P01_opp, Hex.P02_opp, Hex.W, mul_assoc]

end CubeLinks

end Envelope4D
