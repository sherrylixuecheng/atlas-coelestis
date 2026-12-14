import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CP-04 · Kramers–Wannier duality map and the self-dual coupling (proof)

Proofs of the statements in `CoelestisStatements/CriticalPhenomena/KramersWannier.lean`, under the
same names. Catalogue id CP-04.

**Proof sketch.** Put `x = e^{−2K}`; for `K > 0`, `0 < x < 1`. By definition
`K* = ½ log((1 + x)/(1 − x))`, so `e^{−2K*} = (1 − x)/(1 + x)`. Since `tanh L = (1 − e^{−2L})/(1 + e^{−2L})`
and `sinh 2L = (1 − e^{−4L})/(2 e^{−2L})`, the relations `tanh K* = x` and `sinh 2K · sinh 2K* = 1`
are rational identities in `x`. The map `x ↦ (1 − x)/(1 + x)` is an involution of `(0, 1)`, so
`K** = K` by injectivity of `exp`; `(1 + x)/(1 − x)` increases with `x`, which decreases with `K`,
so `K ↦ K*` is strictly decreasing. At a fixed point `sinh² 2K = 1` with `sinh 2K > 0`; conversely
`sinh 2K = 1` forces `sinh 2K* = 1`, and `sinh` is injective. Finally
`sinh(log(1 + √2)) = ((1 + √2) − (√2 − 1))/2 = 1`.
-/

namespace Coelestis.CriticalPhenomena

/-- Kramers–Wannier dual coupling `K* = ½ log((1 + e^{−2K})/(1 − e^{−2K})) = artanh(e^{−2K})`. -/
noncomputable def dualCoupling (K : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + Real.exp (-2 * K)) / (1 - Real.exp (-2 * K)))

/-- The self-dual coupling `K_c = ½ log(1 + √2)`. -/
noncomputable def criticalCoupling : ℝ :=
  (1 / 2) * Real.log (1 + Real.sqrt 2)

private theorem exp_bounds {K : ℝ} (hK : 0 < K) :
    0 < Real.exp (-2 * K) ∧ Real.exp (-2 * K) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

/-- `e^{−2K*} = (1 − x)/(1 + x)` with `x = e^{−2K}`. -/
private theorem exp_dual {K : ℝ} (hK : 0 < K) :
    Real.exp (-2 * dualCoupling K) =
      (1 - Real.exp (-2 * K)) / (1 + Real.exp (-2 * K)) := by
  obtain ⟨hx0, hx1⟩ := exp_bounds hK
  have hy : 0 < (1 + Real.exp (-2 * K)) / (1 - Real.exp (-2 * K)) :=
    div_pos (by linarith) (by linarith)
  have : -2 * dualCoupling K = -Real.log ((1 + Real.exp (-2 * K)) / (1 - Real.exp (-2 * K))) := by
    unfold dualCoupling; ring
  rw [this, Real.exp_neg, Real.exp_log hy, inv_div]

private theorem tanh_eq_exp (L : ℝ) :
    Real.tanh L = (1 - Real.exp (-2 * L)) / (1 + Real.exp (-2 * L)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h2 : Real.exp (-2 * L) = Real.exp (-L) * Real.exp (-L) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-L)
  rw [h2]
  field_simp
  nlinarith [h1]

private theorem sinh_two_mul_eq_exp (L : ℝ) :
    Real.sinh (2 * L) = (1 - Real.exp (-2 * L) ^ 2) / (2 * Real.exp (-2 * L)) := by
  rw [Real.sinh_eq]
  have hInv : Real.exp (2 * L) = (Real.exp (-2 * L))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hNeg : Real.exp (-(2 * L)) = Real.exp (-2 * L) := by ring_nf
  have hp := Real.exp_pos (-2 * L)
  rw [hInv, hNeg]
  field_simp

/-- **Kramers–Wannier relation.** For `K > 0`, `tanh K* = e^{−2K}`. -/
theorem tanh_dualCoupling {K : ℝ} (hK : 0 < K) :
    Real.tanh (dualCoupling K) = Real.exp (-2 * K) := by
  obtain ⟨hx0, hx1⟩ := exp_bounds hK
  rw [tanh_eq_exp, exp_dual hK]
  have h1 : (1 + Real.exp (-2 * K)) ≠ 0 := by positivity
  field_simp
  ring

/-- The dual coupling is the only real `L` with `tanh L = e^{−2K}`. -/
theorem eq_dualCoupling_of_tanh {K L : ℝ} (hK : 0 < K) (hTanh : Real.tanh L = Real.exp (-2 * K)) :
    L = dualCoupling K := by
  obtain ⟨hx0, hx1⟩ := exp_bounds hK
  have hu := Real.exp_pos (-2 * L)
  rw [tanh_eq_exp] at hTanh
  have hExp : Real.exp (-2 * L) = Real.exp (-2 * dualCoupling K) := by
    rw [exp_dual hK]
    rw [div_eq_iff (by positivity)] at hTanh
    rw [eq_div_iff (by positivity)]
    linarith
  have := Real.exp_injective hExp
  linarith

/-- **Symmetric form.** For `K > 0`, `sinh 2K · sinh 2K* = 1`. -/
theorem sinh_two_mul_dualCoupling {K : ℝ} (hK : 0 < K) :
    Real.sinh (2 * K) * Real.sinh (2 * dualCoupling K) = 1 := by
  obtain ⟨hx0, hx1⟩ := exp_bounds hK
  rw [sinh_two_mul_eq_exp K, sinh_two_mul_eq_exp (dualCoupling K), exp_dual hK]
  set x := Real.exp (-2 * K)
  have h1 : 1 - x ≠ 0 := by linarith
  have h2 : 1 + x ≠ 0 := by linarith
  field_simp
  ring

/-- The dual of a positive coupling is positive. -/
theorem dualCoupling_pos {K : ℝ} (hK : 0 < K) : 0 < dualCoupling K := by
  obtain ⟨hx0, hx1⟩ := exp_bounds hK
  unfold dualCoupling
  have : 1 < (1 + Real.exp (-2 * K)) / (1 - Real.exp (-2 * K)) := by
    rw [one_lt_div (by linarith)]; linarith
  have := Real.log_pos this
  positivity

/-- **Involution.** For `K > 0`, `K** = K`. -/
theorem dualCoupling_dualCoupling {K : ℝ} (hK : 0 < K) :
    dualCoupling (dualCoupling K) = K := by
  obtain ⟨hx0, hx1⟩ := exp_bounds hK
  have hExp : Real.exp (-2 * dualCoupling (dualCoupling K)) = Real.exp (-2 * K) := by
    rw [exp_dual (dualCoupling_pos hK), exp_dual hK]
    set x := Real.exp (-2 * K)
    have h2 : 1 + x ≠ 0 := by linarith
    field_simp
    ring
  have := Real.exp_injective hExp
  linarith

/-- **Duality reverses order.** `K ↦ K*` is strictly decreasing on `(0, ∞)`. -/
theorem dualCoupling_strictAntiOn : StrictAntiOn dualCoupling (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  obtain ⟨ha0, ha1⟩ := exp_bounds ha
  obtain ⟨hb0, hb1⟩ := exp_bounds hb
  have hx : Real.exp (-2 * b) < Real.exp (-2 * a) := Real.exp_lt_exp.mpr (by linarith)
  unfold dualCoupling
  have hlt : (1 + Real.exp (-2 * b)) / (1 - Real.exp (-2 * b)) <
      (1 + Real.exp (-2 * a)) / (1 - Real.exp (-2 * a)) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have := Real.log_lt_log (div_pos (by linarith) (by linarith)) hlt
  linarith

/-- **Self-dual point.** For `K > 0`, `K* = K` exactly when `sinh 2K = 1`. -/
theorem dualCoupling_eq_self_iff {K : ℝ} (hK : 0 < K) :
    dualCoupling K = K ↔ Real.sinh (2 * K) = 1 := by
  have hProd := sinh_two_mul_dualCoupling hK
  constructor
  · intro hFix
    rw [hFix] at hProd
    have hpos : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.mpr (by linarith)
    nlinarith
  · intro hSinh
    rw [hSinh, one_mul] at hProd
    have := Real.sinh_injective (hProd.trans hSinh.symm)
    linarith

/-- **Kramers–Wannier critical coupling.** `K_c = ½ log(1 + √2)` satisfies `sinh 2K_c = 1`. -/
theorem sinh_two_mul_criticalCoupling : Real.sinh (2 * criticalCoupling) = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hz : 0 < 1 + Real.sqrt 2 := by linarith
  have h2 : 2 * criticalCoupling = Real.log (1 + Real.sqrt 2) := by
    unfold criticalCoupling; ring
  rw [h2, Real.sinh_eq, Real.exp_neg, Real.exp_log hz]
  field_simp
  nlinarith [hs]

/-- `K_c > 0`. -/
theorem criticalCoupling_pos : 0 < criticalCoupling := by
  unfold criticalCoupling
  have : 1 < 1 + Real.sqrt 2 := by
    have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num); linarith
  have := Real.log_pos this
  positivity

/-- **Uniqueness of the self-dual point.** On `(0, ∞)`, `K* = K` exactly when `K = K_c`. -/
theorem dualCoupling_eq_self_iff_eq_criticalCoupling {K : ℝ} (hK : 0 < K) :
    dualCoupling K = K ↔ K = criticalCoupling := by
  rw [dualCoupling_eq_self_iff hK, ← sinh_two_mul_criticalCoupling]
  constructor
  · intro h
    have := Real.sinh_injective h
    linarith
  · intro h; rw [h]

end Coelestis.CriticalPhenomena
