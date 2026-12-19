import Mathlib.Analysis.MeanInequalities

/-!
# Hölder interpolation on a finite index set, with constant `1`

One inequality: for nonnegative `x, y : ι → ℝ` and `θ ∈ (0,1)`,

    ∑_{i ∈ s} x_i^{1−θ} y_i^θ ≤ (∑_{i ∈ s} x_i)^{1−θ} (∑_{i ∈ s} y_i)^θ .

This is Mathlib's `Finset.inner_le_Lp_mul_Lq_of_nonneg` at the conjugate pair
`((1−θ)⁻¹, θ⁻¹)`, with the two `rpow` round-trips `(x^{1−θ})^{(1−θ)⁻¹} = x` discharged. It is
recorded separately because the constant matters: applying Hölder *twice* — once inside each
summand and once on the index set — introduces a factor `(#s)^θ`, whereas keeping both families
varying and applying it **once** gives the constant `1` on the nose.
-/

namespace FunctionSpaces

open Finset

/-- **Hölder on a finite index set, constant `1`.**

`∑ x_i^{1−θ} y_i^θ ≤ (∑ x_i)^{1−θ} (∑ y_i)^θ` for nonnegative `x`, `y` and `θ ∈ (0,1)`. -/
theorem sum_rpow_interp_le {ι : Type*} (s : Finset ι) {x y : ι → ℝ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, x i ^ (1 - θ) * y i ^ θ
      ≤ (∑ i ∈ s, x i) ^ (1 - θ) * (∑ i ∈ s, y i) ^ θ := by
  have h1θ : (0 : ℝ) < 1 - θ := by linarith
  have hconj : Real.HolderConjugate (1 - θ)⁻¹ θ⁻¹ :=
    Real.HolderConjugate.one_sub_inv_inv hθ0 hθ1
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) hconj
    (f := fun i => x i ^ (1 - θ)) (g := fun i => y i ^ θ)
    (fun i hi => Real.rpow_nonneg (hx i hi) _) (fun i hi => Real.rpow_nonneg (hy i hi) _)
  have hxr : ∑ i ∈ s, (x i ^ (1 - θ)) ^ (1 - θ)⁻¹ = ∑ i ∈ s, x i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Real.rpow_mul (hx i hi), mul_inv_cancel₀ (ne_of_gt h1θ), Real.rpow_one]
  have hyr : ∑ i ∈ s, (y i ^ θ) ^ θ⁻¹ = ∑ i ∈ s, y i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Real.rpow_mul (hy i hi), mul_inv_cancel₀ (ne_of_gt hθ0), Real.rpow_one]
  rw [hxr, hyr, one_div, inv_inv, one_div, inv_inv] at h
  exact h

end FunctionSpaces
