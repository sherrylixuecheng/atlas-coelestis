import Coelestis.QuantumFieldTheory.HaarLocalGauge

/-! Known-answer checks for `HaarLocalGauge`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory

example {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction G Ω]
    (haar : Measure G) [IsProbabilityMeasure haar] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hInvariant : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ) :
    (∫ _ : Ω, (2 : ℝ) ∂μ) = 2 := by
  rw [haar_localGauge_expectation_eq_average haar μ (fun _ => 2) hInvariant
    (integrable_const _)]
  simp

end Coelestis.QuantumFieldTheory
