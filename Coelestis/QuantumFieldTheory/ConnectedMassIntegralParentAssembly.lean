import Coelestis.QuantumFieldTheory.ConnectedMassSpectralMeasure
set_option autoImplicit false
open MeasureTheory Hilbert6.Spectral
open scoped InnerProductSpace NNReal
namespace Coelestis.QuantumFieldTheory
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Human reference: bounded mass kernels reproduce connected matrix elements
in the Källén--Lehmann spectral construction. -/
theorem connected_mass_integral_parent_assembly (P : ProjectionValuedMeasure X H) (massSq : X → ℝ≥0)
    (hMass : Measurable massSq) (vacuum fieldVacuum : H)
    (f : ℝ≥0 → ℂ) (hf : f ∈ BddMeasurable ℝ≥0) :
    (∫ s, f s ∂connectedMassMeasure P massSq vacuum fieldVacuum) =
      ⟪connectedFieldVector vacuum fieldVacuum,
        P.integral (f ∘ massSq) (connectedFieldVector vacuum fieldVacuum)⟫_ℂ :=
  connected_mass_measure_integral P massSq hMass vacuum fieldVacuum f hf
end Coelestis.QuantumFieldTheory
