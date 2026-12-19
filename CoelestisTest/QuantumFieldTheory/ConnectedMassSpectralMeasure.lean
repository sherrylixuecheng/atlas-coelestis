import Coelestis.QuantumFieldTheory.ConnectedMassSpectralMeasure

/-! Known-answer checks for `ConnectedMassSpectralMeasure`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Hilbert6.Spectral
open scoped InnerProductSpace NNReal

example {X : Type*} [MeasurableSpace X]
    (P : ProjectionValuedMeasure X ℂ) (massSq : X → ℝ≥0) (hMass : Measurable massSq) :
    ((connectedMassMeasure P massSq 0 1) Set.univ).toReal = 1 := by
  rw [connected_mass_measure_borel P massSq hMass 0 1 Set.univ MeasurableSet.univ]
  simp [P.apply_univ, connectedFieldVector, inner_self_eq_norm_sq_to_K]

end Coelestis.QuantumFieldTheory
