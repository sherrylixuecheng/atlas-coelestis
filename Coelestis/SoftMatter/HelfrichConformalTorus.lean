import Mathlib

/-!
# PS-20 · Gaussian Helfrich energy for periodic conformal metrics

The metric exp(2u)(dx² + dy²) has conformal connection entries determined
by p = ∂ₓu and q = ∂ᵧu. The products of connection coefficients cancel in
the Gaussian curvature times the area density. On a rectangle whose
opposite sides are identified, periodic first derivatives make the two
remaining divergence integrals zero. This covers doubly periodic conformal
metrics on a rectangular torus. General surface charts and discrete
convergence are separate steps.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory Set

/-- The coordinate curvature component divided by the conformal metric factor. -/
noncomputable def helfrichConformalGaussian (u p q dp dq : ℝ) : ℝ :=
  (-dp - dq + ((-p) * p + q * q) - (q * q + (-p) * p)) / Real.exp (2 * u)

/-- The area-weighted curvature is the negative coordinate divergence. -/
theorem helfrich_conformal_gaussian_density (u p q dp dq : ℝ) :
    helfrichConformalGaussian u p q dp dq * Real.exp (2 * u) = -dp - dq := by
  rw [helfrichConformalGaussian, div_mul_cancel₀ _ (Real.exp_pos _).ne']
  ring

/-- Periodic first partial derivatives have zero total Gaussian energy on the cell. -/
theorem helfrich_periodic_conformal_gaussian_energy
    (u p q dp dq : ℝ × ℝ → ℝ) (a b c d κbar : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (hDp : Continuous dp) (hDq : Continuous dq)
    (hp : ∀ x y, HasDerivAt (fun s => p (s, y)) (dp (x, y)) x)
    (hq : ∀ x y, HasDerivAt (fun s => q (x, s)) (dq (x, y)) y)
    (hpPeriodic : ∀ y, p (b, y) = p (a, y))
    (hqPeriodic : ∀ x, q (x, d) = q (x, c)) :
    (∫ z, κbar * (helfrichConformalGaussian (u z) (p z) (q z) (dp z) (dq z) *
      Real.exp (2 * u z)) ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let ν : Measure ℝ := volume.restrict (Ioc c d)
  have hInt (f : ℝ × ℝ → ℝ) (hf : Continuous f) : Integrable f (μ.prod ν) := by
    change Integrable f ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hX (y : ℝ) : (∫ x, dp (x, y) ∂μ) = 0 := by
    change (∫ x in Ioc a b, dp (x, y)) = 0
    rw [← intervalIntegral.integral_of_le hab]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x y)
      ((hDp.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)]
    exact sub_eq_zero.mpr (hpPeriodic y)
  have hY (x : ℝ) : (∫ y, dq (x, y) ∂ν) = 0 := by
    change (∫ y in Ioc c d, dq (x, y)) = 0
    rw [← intervalIntegral.integral_of_le hcd]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hq x y)
      ((hDq.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d)]
    exact sub_eq_zero.mpr (hqPeriodic x)
  have hIX : ∫ z, dp z ∂(μ.prod ν) = 0 := by
    rw [integral_prod_symm _ (hInt dp hDp)]
    simp only [hX, integral_zero]
  have hIY : ∫ z, dq z ∂(μ.prod ν) = 0 := by
    rw [integral_prod _ (hInt dq hDq)]
    simp only [hY, integral_zero]
  change (∫ z, κbar * _ ∂(μ.prod ν)) = 0
  simp only [helfrich_conformal_gaussian_density]
  rw [integral_const_mul, integral_sub ((hInt dp hDp).fun_neg) (hInt dq hDq),
    integral_neg, hIX, hIY, neg_zero, sub_self, mul_zero]

end Coelestis.SoftMatter
