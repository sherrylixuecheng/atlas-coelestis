import Mathlib.MeasureTheory.Function.Jacobian

/-!
# FL-25 · Pulling an integral back from a moving material volume

Apply finite-dimensional Haar-measure change of variables to a
differentiable injective material map. The positive-orientation
hypothesis removes the absolute value from its Jacobian. The result
supplies the two spatial integral identities needed in the Reynolds
transport theorem, with either the transported field or its material
rate as integrand.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.ContinuumMechanics

theorem material_volume_change_variables
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : Set E) (hU : MeasurableSet U) (X : E → E)
    (F : E → E →L[ℝ] E) (hX : ∀ a ∈ U, HasFDerivWithinAt X (F a) U a)
    (hinj : InjOn X U) (horient : ∀ a ∈ U, 0 ≤ (F a).det) (q : E → ℝ) :
    (∫ x in X '' U, q x ∂μ) = ∫ a in U, q (X a) * (F a).det ∂μ := by
  sorry
end Coelestis.ContinuumMechanics
