import FQChem.StatePrep.PerturbationTheory.CoupledCluster
import Mathlib.Tactic.NoncommRing

/-!
# CR-17 · Locality of the transformed Hamiltonian for independent clusters

For two independent fragments with commuting cluster operators and each
cluster commuting with the opposite fragment Hamiltonian, the full
similarity-transformed Hamiltonian is the sum of the separately
transformed fragment Hamiltonians. The equality holds for arbitrary
local cluster truncations satisfying these commutation relations,
without assuming that the reference states solve the eigenproblem.
-/
namespace Coelestis.Correlation

open FQChem.VariationalMethods NormedSpace

/-- A commuting spectator cluster cancels out of a fragment's transform. -/
theorem cc_spectator_cancels {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H T U : Matrix ι ι ℂ) (hTU : Commute T U) (hHU : Commute H U) :
    transformed H (T + U) = transformed H T := by
  sorry

/-- Independent local clusters give an additive transformed Hamiltonian. -/
theorem cc_fragment_additivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (HA HB TA TB : Matrix ι ι ℂ) (hT : Commute TA TB)
    (hA : Commute HA TB) (hB : Commute HB TA) :
    transformed (HA + HB) (TA + TB) = transformed HA TA + transformed HB TB := by
  sorry

end Coelestis.Correlation
