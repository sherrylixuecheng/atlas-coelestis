import CoelestisStatements.QuantumFieldTheory.ConnectedMassSpectralMeasure
import Mathlib
set_option autoImplicit false
open MeasureTheory Hilbert6.Spectral
open scoped InnerProductSpace NNReal
namespace Coelestis.QuantumFieldTheory
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
theorem connected_field_parent_orthogonal (vacuum fieldVacuum : H) (hVac : ‖vacuum‖ = 1) :
    ⟪vacuum, connectedFieldVector vacuum fieldVacuum⟫_ℂ = 0 := by
  exact connected_field_vector_orthogonal vacuum fieldVacuum hVac
end Coelestis.QuantumFieldTheory
