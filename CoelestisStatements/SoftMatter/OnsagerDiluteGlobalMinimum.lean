import Mathlib

/-!
# PS-13 · A global dilute-regime bound for the centered Onsager energy

For normalized orientational densities the relative entropy controls the
square of the L¹ distance to isotropy. The centered interaction of a
bounded kernel is bounded in absolute value by that same squared
distance times the kernel bound. Thus at sufficiently small concentration
the isotropic density globally minimizes the centered functional. For a rotationally
invariant excluded-volume kernel the cross terms vanish by its constant
isotropic row and column averages. The ordered branch and coexistence
among all orientations are separate questions.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory Filter

/-- A pointwise lower bound on the normalized relative entropy density. -/
theorem onsager_entropy_hellinger_le (t : ℝ) (ht : 0 ≤ t) :
    (Real.sqrt t - 1) ^ 2 ≤ t * Real.log t - t + 1 := by
  sorry

/-- Entropy of any normalized density controls its squared L¹ distance to one. -/
theorem onsager_entropy_controls_l1 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf : Integrable f μ) (hNorm : ∫ x, f x ∂μ = 1)
    (hEnt : Integrable (fun x => f x * Real.log (f x) - f x + 1) μ) :
    (∫ x, |f x - 1| ∂μ) ^ 2 ≤ 4 * ∫ x, (f x * Real.log (f x) - f x + 1) ∂μ := by
  sorry

/-- Every admissible orientational density has nonnegative centered free energy at low coupling. -/
theorem onsager_dilute_global_minimum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (K : X × X → ℝ) (C B : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hNorm : ∫ x, f x ∂μ = 1)
    (hEnt : Integrable (fun x => f x * Real.log (f x) - f x + 1) μ)
    (hK : AEStronglyMeasurable K (μ.prod μ)) (hBound : ∀ z, |K z| ≤ B) :
    (1 - 4 * C * B) * (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) ≤
      (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) +
        C * (∫ z, K z * ((f z.1 - 1) * (f z.2 - 1)) ∂(μ.prod μ)) := by
  sorry

end Coelestis.SoftMatter
