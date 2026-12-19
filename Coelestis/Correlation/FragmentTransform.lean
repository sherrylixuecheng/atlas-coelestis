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
  unfold transformed
  rw [neg_add, Matrix.exp_add_of_commute _ _ (hTU.neg_left.neg_right),
    add_comm T U, Matrix.exp_add_of_commute _ _ hTU.symm]
  have hComm : Commute (exp (-U)) H := hHU.symm.neg_left.exp_left
  calc
    _ = exp (-T) * (exp (-U) * H * exp U) * exp T := by noncomm_ring
    _ = _ := by rw [hComm.eq, mul_assoc H, expClusterInverse, mul_one]

/-- Independent local clusters give an additive transformed Hamiltonian. -/
theorem cc_fragment_additivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (HA HB TA TB : Matrix ι ι ℂ) (hT : Commute TA TB)
    (hA : Commute HA TB) (hB : Commute HB TA) :
    transformed (HA + HB) (TA + TB) = transformed HA TA + transformed HB TB := by
  calc
    transformed (HA + HB) (TA + TB) =
        transformed HA (TA + TB) + transformed HB (TA + TB) := by
      simp [transformed, mul_add, add_mul]
    _ = _ := by rw [cc_spectator_cancels HA TA TB hT hA, add_comm TA TB,
                   cc_spectator_cancels HB TB TA hT.symm hB]

end Coelestis.Correlation
