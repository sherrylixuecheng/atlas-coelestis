import CoelestisStatements.QuantumFieldTheory.ConnectedMassSpectralMeasure
import Mathlib
set_option autoImplicit false
open MeasureTheory Hilbert6.Spectral
open scoped InnerProductSpace NNReal
namespace Coelestis.QuantumFieldTheory
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
theorem connected_mass_zero_parent_assembly
    (P : ProjectionValuedMeasure X H) (massSq : X → ℝ≥0)
    (vacuum : H) (hField : (0 : H) = 0) :
    connectedMassMeasure P massSq vacuum 0 = 0 := by
  exact connected_mass_measure_zero_of_zero_field P massSq vacuum hField
end Coelestis.QuantumFieldTheory
