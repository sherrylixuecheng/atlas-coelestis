import CoelestisStatements.Microstructure.GrooveEnergyUniqueness
import Mathlib

/-!
# MK-44 · Energy differentiability from the groove equation (part of MK-22)

For the linear half-line surface-diffusion equation, assume each
spatial point has the stated time derivative and the product of the
profile with its fourth derivative has a local integrable envelope.
Dominated differentiation gives the derivative of the squared
spatial energy. This yields uniqueness under the previously established
root, far-field and initial-energy conditions. Construction of a
nonhomogeneous groove profile remains separate.
-/

set_option autoImplicit false
namespace Coelestis.Microstructure

open Filter MeasureTheory Set
open scoped Topology

/-- Sufficient pointwise time regularity and domination for the groove energy law. -/
theorem groove_energy_differentiation (u u₄ : ℝ → ℝ → ℝ) (B t : ℝ)
    (ht : 0 < t)
    (hL2 : IntegrableOn (fun x => u t x ^ 2) (Ioi 0))
    (hMeas : ∀ s > 0, AEStronglyMeasurable (u s) (volume.restrict (Ioi 0)))
    (hDerMeas : AEStronglyMeasurable (u₄ t) (volume.restrict (Ioi 0)))
    (hTime : ∀ s > 0, ∀ x > 0, HasDerivAt (fun r => u r x) (-B * u₄ s x) s)
    (hDom : ∃ (δ : ℝ) (bound : ℝ → ℝ), 0 < δ ∧ δ < t ∧
      IntegrableOn bound (Ioi 0) ∧
      ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball t δ,
        ‖-2 * B * (u s x * u₄ s x)‖ ≤ bound x) :
    HasDerivAt (fun s => ∫ x in Ioi (0 : ℝ), u s x ^ 2)
      (-2 * B * (∫ x in Ioi (0 : ℝ), u t x * u₄ t x)) t := by
  sorry

/-- Uniqueness with an integrable derivative envelope in place of a prescribed energy derivative. -/
theorem groove_homogeneous_unique_of_dominated_time
    (B : ℝ) (hB : 0 ≤ B) (u u₁ u₂ u₃ u₄ : ℝ → ℝ → ℝ)
    (hd : ∀ t > 0, ∀ x ≥ 0, HasDerivAt (u t) (u₁ t x) x ∧
      HasDerivAt (u₁ t) (u₂ t x) x ∧ HasDerivAt (u₂ t) (u₃ t x) x ∧
      HasDerivAt (u₃ t) (u₄ t x) x)
    (hroot : ∀ t > 0, u₁ t 0 = 0 ∧ u₃ t 0 = 0)
    (hi : ∀ t > 0, IntegrableOn (u t * u₄ t) (Ioi 0) ∧
      IntegrableOn (u₁ t * u₃ t) (Ioi 0) ∧ IntegrableOn (u₂ t * u₂ t) (Ioi 0))
    (hfar : ∀ t > 0, Tendsto (u t * u₃ t) atTop (𝓝 0) ∧
      Tendsto (u₁ t * u₂ t) atTop (𝓝 0))
    (hL2 : ∀ t > 0, IntegrableOn (fun x => u t x ^ 2) (Ioi 0))
    (hMeas : ∀ s > 0, AEStronglyMeasurable (u s) (volume.restrict (Ioi 0)))
    (hDerMeas : ∀ t > 0, AEStronglyMeasurable (u₄ t) (volume.restrict (Ioi 0)))
    (hTime : ∀ s > 0, ∀ x > 0, HasDerivAt (fun r => u r x) (-B * u₄ s x) s)
    (hDom : ∀ t > 0, ∃ (δ : ℝ) (bound : ℝ → ℝ), 0 < δ ∧ δ < t ∧
      IntegrableOn bound (Ioi 0) ∧
      ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ s ∈ Metric.ball t δ,
        ‖-2 * B * (u s x * u₄ s x)‖ ≤ bound x)
    (hInitial : Tendsto (fun t => ∫ x in Ioi 0, u t x ^ 2) (𝓝[>] 0) (𝓝 0)) :
    ∀ t > 0, ∀ x > 0, u t x = 0 := by
  sorry

end Coelestis.Microstructure
