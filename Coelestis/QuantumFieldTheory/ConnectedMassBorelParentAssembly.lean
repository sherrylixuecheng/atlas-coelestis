import Coelestis.QuantumFieldTheory.ConnectedMassSpectralMeasure
set_option autoImplicit false
open MeasureTheory Hilbert6.Spectral
open scoped InnerProductSpace NNReal
namespace Coelestis.QuantumFieldTheory
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Human reference: the Borel pushforward form is the scalar
Källén--Lehmann spectral measure construction. -/
theorem connected_mass_borel_parent_assembly (P : ProjectionValuedMeasure X H) (massSq : X → ℝ≥0)
    (hMass : Measurable massSq) (vacuum fieldVacuum : H) (E : Set ℝ≥0) (hE : MeasurableSet E) :
    ((connectedMassMeasure P massSq vacuum fieldVacuum) E).toReal =
      (⟪connectedFieldVector vacuum fieldVacuum,
        P (massSq ⁻¹' E) (connectedFieldVector vacuum fieldVacuum)⟫_ℂ).re :=
  connected_mass_measure_borel P massSq hMass vacuum fieldVacuum E hE
end Coelestis.QuantumFieldTheory
