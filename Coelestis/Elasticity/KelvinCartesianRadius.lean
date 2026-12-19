import Mathlib

/-!
# EA-21 · Cartesian derivatives of the reciprocal radius

Translate a three-dimensional point along each Cartesian basis direction.
Where the squared radius is positive, differentiate the reciprocal square
root on two successive coordinate slices. Its mixed derivative is the
radial scalar Hessian used in the Kelvin Navier residual calculation.
The Kelvin tensor product terms and the distributional force at the
origin are outside this module.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open Filter
open scoped BigOperators Topology

/-- Translate in the j-th Cartesian direction. -/
def kelvinTranslate (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) (i : Fin 3) : ℝ :=
  x i + t * (if i = j then 1 else 0)

/-- The inverse distance to the source point. -/
noncomputable def kelvinInvRadius (x : Fin 3 → ℝ) : ℝ :=
  (Real.sqrt (∑ i, x i ^ 2))⁻¹

/-- First Cartesian derivative off the pole. -/
theorem kelvin_invRadius_partial (x : Fin 3 → ℝ) (j : Fin 3)
    (hx : 0 < ∑ i, x i ^ 2) :
    HasDerivAt (fun t => kelvinInvRadius (kelvinTranslate x j t))
      (-x j * kelvinInvRadius x ^ 3) 0 := by
  let s := fun t : ℝ => ∑ i, kelvinTranslate x j t i ^ 2
  let r := Real.sqrt (∑ i, x i ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 hx
  have hsEq (t : ℝ) : s t = (∑ i, x i ^ 2) + 2 * x j * t + t ^ 2 := by
    fin_cases j <;> simp [s, kelvinTranslate, Fin.sum_univ_three] <;> ring
  have hs : HasDerivAt s (2 * x j) 0 := by
    have ht := hasDerivAt_id' (0 : ℝ)
    have hd := ((ht.const_mul (2 * x j)).const_add (∑ i, x i ^ 2)).add (ht.pow 2)
    convert hd using 1
    · funext t
      exact hsEq t
    · simp
  have hs0 : s 0 = ∑ i, x i ^ 2 := by simp [hsEq]
  have hroot : HasDerivAt (fun t => Real.sqrt (s t)) (x j / r) 0 := by
    apply (hs.sqrt (hs0.symm ▸ hx.ne')).congr_deriv
    rw [hs0]
    change (2 * x j) / (2 * r) = x j / r
    field_simp [hr.ne'] <;> ring
  have h := hroot.inv (by rw [hs0]; exact hr.ne')
  apply h.congr_deriv
  change - (x j / r) / (Real.sqrt (s 0)) ^ 2 = -x j * r⁻¹ ^ 3
  rw [hs0]
  change - (x j / r) / r ^ 2 = -x j * r⁻¹ ^ 3
  field_simp [hr.ne'] <;> ring

/-- The mixed second Cartesian derivative is the radial Hessian away from the source. -/
theorem kelvin_invRadius_mixed_partial (x : Fin 3 → ℝ) (j k : Fin 3)
    (hx : 0 < ∑ i, x i ^ 2) :
    HasDerivAt
      (fun t => deriv (fun s => kelvinInvRadius
        (kelvinTranslate (kelvinTranslate x k t) j s)) 0)
      (3 * x j * x k * kelvinInvRadius x ^ 5 -
        (if j = k then 1 else 0) * kelvinInvRadius x ^ 3) 0 := by
  let w := kelvinInvRadius x
  let δ : ℝ := if j = k then 1 else 0
  have hw := kelvin_invRadius_partial x k hx
  have hj : HasDerivAt (fun t => kelvinTranslate x k t j) δ 0 := by
    simpa [kelvinTranslate, δ, mul_comm] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const δ).const_add (x j))
  have hW0 : kelvinInvRadius (kelvinTranslate x k 0) = w := by
    have hX : kelvinTranslate x k 0 = x := by funext i; simp [kelvinTranslate]
    rw [hX]
  have h := (hj.neg).mul (hw.pow 3)
  have hd : HasDerivAt
      (fun t => -kelvinTranslate x k t j * kelvinInvRadius (kelvinTranslate x k t) ^ 3)
      (3 * x j * x k * w ^ 5 - δ * w ^ 3) 0 := by
    apply h.congr_deriv
    simp only [Pi.pow_apply, Pi.neg_apply, hW0, kelvinTranslate, zero_mul, add_zero, show (3 : ℕ) - 1 = 2 from rfl]
    change _ = 3 * x j * x k * w ^ 5 - δ * w ^ 3
    dsimp only [w]
    ring
  apply hd.congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ => ∑ i, kelvinTranslate x k t i ^ 2) := by
    unfold kelvinTranslate
    fun_prop
  have hz : ∀ᶠ t : ℝ in 𝓝 0, 0 < ∑ i, kelvinTranslate x k t i ^ 2 :=
    continuousAt_const.eventually_lt hc.continuousAt (by simpa [kelvinTranslate] using hx)
  filter_upwards [hz] with t ht
  exact (kelvin_invRadius_partial (kelvinTranslate x k t) j ht).deriv

end Coelestis.Elasticity
