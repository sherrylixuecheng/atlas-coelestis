import CoelestisStatements.ManyBody.JordanWignerDirac
import FermionicLean.Fock.Majorana
import QM.ManyBody.Fock
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# MB-02 · The finite occupation matrices in the Jordan–Wigner bit basis

For an arbitrary finite number of ordered modes on complex Fock space, identify each bit
configuration with the set of its nonzero bits. The induced change of basis identifies
the occupation creation and annihilation matrices with the corresponding Dirac
linear combinations of Majorana Pauli strings. To compare entries, a bit flip adds an
unoccupied mode, and the preceding-mode product of PauliZ signs is the parity of the
occupied modes below it. The statement concerns the canonical finite representation.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open Fermionic Matrix

/-- The bit configuration and occupied-set labels for the same orthonormal basis vector. -/
def jordanWignerOccupationEquiv (n : ℕ) : FockIndex n ≃ Finset (Fin n) where
  toFun s := Finset.univ.filter fun k => s k ≠ 0
  invFun s k := if k ∈ s then 1 else 0
  left_inv s := by
    funext k
    change (if k ∈ Finset.univ.filter (fun l => s l ≠ 0) then (1 : Fin 2) else 0) = s k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize s k = b
    fin_cases b <;> decide
  right_inv s := by
    ext k
    change k ∈ Finset.univ.filter (fun l => (if l ∈ s then (1 : Fin 2) else 0) ≠ 0) ↔
      k ∈ s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : k ∈ s <;> simp [h]

/-- Relabeling the occupied-set basis as occupation bits gives both Dirac Pauli-string matrices. -/
theorem jordanWigner_occupation_matrices {n : ℕ} (j : Fin n) :
    Matrix.reindexStarAlgEquiv ℂ ℂ (jordanWignerOccupationEquiv n).symm (QM.ManyBody.ann j) =
      (2 : ℂ)⁻¹ • (majorana (Sum.inl j) + Complex.I • majorana (Sum.inr j)) ∧
    Matrix.reindexStarAlgEquiv ℂ ℂ (jordanWignerOccupationEquiv n).symm (QM.ManyBody.cre j) =
      (2 : ℂ)⁻¹ • (majorana (Sum.inl j) - Complex.I • majorana (Sum.inr j)) := by
  sorry

end Coelestis.ManyBody
