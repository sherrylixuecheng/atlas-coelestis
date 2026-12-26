import Coelestis.Correlation.TruncatedCCSizeConsistency
import Coelestis.Correlation.TruncatedCCNonvariational

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # CR-10: two copies of a truncated solution that is not an exact eigenstate. -/

set_option autoImplicit false

namespace CoelestisTest.Correlation

open Coelestis.Correlation Matrix FQChem.VariationalMethods

private theorem singles (a : Fin 4) (ha : a ∈ ({1, 2} : Set (Fin 4))) :
    transformed truncCCHamiltonian truncCCCluster a 0 = 0 := by
  rcases ha with rfl | rfl
  · exact truncCC_equations.1
  · exact truncCC_equations.2.1

/-- The dimer energy is twice the fragment energy `-1`. -/
example : transformed (kroneckerSum truncCCHamiltonian truncCCHamiltonian)
    (kroneckerSum truncCCCluster truncCCCluster) (0, 0) (0, 0) = -2 := by
  rw [(truncated_cc_size_consistent truncCCHamiltonian truncCCCluster truncCCHamiltonian
    truncCCCluster 0 0 {1, 2} {1, 2} singles singles).2, truncCC_equations.2.2]
  norm_num

/-- The residual on the simultaneous single excitation of both copies vanishes. -/
example : transformed (kroneckerSum truncCCHamiltonian truncCCHamiltonian)
    (kroneckerSum truncCCCluster truncCCCluster) (1, 2) (0, 0) = 0 :=
  (truncated_cc_size_consistent truncCCHamiltonian truncCCCluster truncCCHamiltonian
    truncCCCluster 0 0 {1, 2} {1, 2} singles singles).1 1 2 (Or.inr (by simp))
    (Or.inr (by simp)) (Or.inl (by decide))

end CoelestisTest.Correlation
