import Coelestis.QuantumInformation.StabilizerTableauSynthesis

/-!
# QI-125 · Pivot injectivity for a finite stabilizer tableau

Disjoint active supports force the selected pivot qubits to be distinct.  This
is the finite row-independence invariant needed before recursive tableau
elimination can be scheduled.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- Pivots selected from pairwise disjoint active supports are injective. -/
theorem GkTableau.pivots_injective {m n : ℕ} (T : GkTableau m n) :
    Function.Injective T.pivots := by
  intro i j hij
  by_contra hne
  have hdis : Disjoint (T.active i) (T.active j) := T.disjoint i j hne
  have hmemI : T.pivots i ∈ T.active i := T.pivot_mem i
  have hmemJ : T.pivots j ∈ T.active j := by
    simpa [hij] using T.pivot_mem j
  exact (Finset.disjoint_left.1 hdis) hmemI hmemJ

/-- A finite tableau cannot have more rows than physical qubits. -/
theorem GkTableau.row_count_le_qubits {m n : ℕ} (T : GkTableau m n) :
    m ≤ n := by
  exact gk_pivot_capacity T.pivots T.pivots_injective

end Coelestis.QuantumInformation
