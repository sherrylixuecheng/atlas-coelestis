import Mathlib

/-!
# PL-05 · Casimir conservation by phase-space characteristics

For a differentiable distribution satisfying the transport PDE, the
ordinary differential equation of the characteristics cancels the
spatial derivative. A supplied measure-preserving characteristic
equivalence then conserves every integrable function of the distribution,
including mass. Existence of the global characteristic map and the
Liouville property for a self-consistent field are separate steps.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.Plasma

theorem vlasov_casimir_by_characteristics
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    (μ : Measure X) (Φ : ℝ → X ≃ᵐ X) (f : ℝ × X → ℝ)
    (df : ℝ × X → (ℝ × X) →L[ℝ] ℝ) (b : ℝ → X → X)
    (h₀ : ∀ x, Φ 0 x = x) (hVol : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hFlow : ∀ t x, HasDerivAt (fun s => Φ s x) (b t (Φ t x)) t)
    (hDiff : ∀ z, HasFDerivAt f (df z) z)
    (hPDE : ∀ t x, df (t, x) (1, b t x) = 0)
    (G : ℝ → ℝ) (t : ℝ) :
    (∫ x, G (f (t, x)) ∂μ) = ∫ x, G (f (0, x)) ∂μ := by
  sorry
end Coelestis.Plasma
