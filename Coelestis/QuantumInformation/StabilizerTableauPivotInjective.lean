import Coelestis.QuantumInformation.StabilizerTableauSynthesis
import Coelestis.QuantumInformation.StabilizerPivotCapacity

/-!
# QI-125 · Pivot capacity corollary for a finite stabilizer tableau

The pivot-injectivity theorem is defined by the tableau synthesis module.  This
module keeps the derived cardinality corollary: a finite tableau with distinct
selected pivots cannot have more rows than physical qubits.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- A finite tableau cannot have more rows than physical qubits. -/
theorem GkTableau.row_count_le_qubits {m n : ℕ} (T : GkTableau m n) :
    m ≤ n := by
  exact gk_pivot_capacity T.pivots T.pivots_injective

end Coelestis.QuantumInformation
