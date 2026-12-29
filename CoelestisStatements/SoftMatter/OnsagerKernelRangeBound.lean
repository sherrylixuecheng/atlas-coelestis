import CoelestisStatements.SoftMatter.OnsagerDiluteGlobalMinimum
import CoelestisStatements.SoftMatter.OnsagerPairCentering

/-!
# PS-13 · Kernel-range bound for the dilute Onsager functional

The orientation law is a probability measure and the admissible density is nonnegative,
normalized, and has finite relative entropy. A constant added to a quadratic interaction of
the density deviation has no effect because the deviation has zero mass. For a kernel with
values in `[lo, hi]`, subtracting its midpoint reduces its absolute bound to `(hi − lo)/2`.
The existing entropy estimate thus gives the coefficient `1 − 2 C (hi − lo)` for coupling `C`.
For a symmetric kernel with constant row mean, the estimate applies to the original pair
energy relative to the isotropic density.

This is a sufficient dilute bound, with the excluded-volume kernel supplied as an input.
The exact transition and coexistence are outside the scope of the argument.
The underlying model is due to Onsager (1949), DOI `10.1111/j.1749-6632.1949.tb27296.x`.
Catalogue id PS-13. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory Filter

/-- The centered free-energy bound depends on the width of the interaction kernel's range. -/
theorem onsager_dilute_kernel_range {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (K : X × X → ℝ) (C lo hi : ℝ)
    (hC : 0 ≤ C) (hRange : lo ≤ hi)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hNorm : ∫ x, f x ∂μ = 1)
    (hEnt : Integrable (fun x => f x * Real.log (f x) - f x + 1) μ)
    (hK : AEStronglyMeasurable K (μ.prod μ)) (hBounds : ∀ z, lo ≤ K z ∧ K z ≤ hi) :
    (1 - 2 * C * (hi - lo)) * (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) ≤
      (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) +
        C * (∫ z, K z * ((f z.1 - 1) * (f z.2 - 1)) ∂(μ.prod μ)) := by
  sorry

/-- For a symmetric constant-row kernel, the same bound compares physical pair energies. -/
theorem onsager_dilute_pair_energy_range {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (K : X × X → ℝ) (C lo hi m : ℝ)
    (hC : 0 ≤ C) (hRange : lo ≤ hi)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hNorm : ∫ x, f x ∂μ = 1)
    (hEnt : Integrable (fun x => f x * Real.log (f x) - f x + 1) μ)
    (hK : AEStronglyMeasurable K (μ.prod μ)) (hBounds : ∀ z, lo ≤ K z ∧ K z ≤ hi)
    (hSymm : ∀ x y, K (x, y) = K (y, x)) (hRow : ∀ x, (∫ y, K (x, y) ∂μ) = m) :
    (1 - 2 * C * (hi - lo)) * (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) ≤
      (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) +
        C * ((∫ z, K z * (f z.1 * f z.2) ∂(μ.prod μ)) - m) := by
  sorry

end Coelestis.SoftMatter
