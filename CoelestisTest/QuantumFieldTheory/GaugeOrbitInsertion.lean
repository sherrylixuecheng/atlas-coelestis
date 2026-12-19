import Coelestis.QuantumFieldTheory.GaugeOrbitInsertion

/-! Known-answer examples for QuantumFieldTheory/GaugeOrbitInsertion. -/
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
open MeasureTheory

example (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ x, (3 : ℝ) * (2 : ℝ) ∂μ) = 2 * ∫ _x, (3 : ℝ) ∂μ := by
  exact gauge_orbit_insertion μ μ (fun _ => MeasurableEquiv.refl ℝ)
    (fun _ => 3) (fun _ => 2) 2 (fun _ => MeasurePreserving.id μ)
    (by intros; rfl) (by simp) (integrable_const _)

end Coelestis.QuantumFieldTheory
