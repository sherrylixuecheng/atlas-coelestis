import Mathlib

/-!
# QI-125 · Binary symplectic pivot data

This file supplies the first constructive layer below the tableau contract.  A
binary Pauli row is represented by its X/Z bits.  Every nonzero row has a
canonical first active qubit, which is the pivot used by an elimination step.
The later row operations must still prove that chosen pivots remain independent.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

abbrev BinaryPauliRow (n : ℕ) := Fin n → Bool × Bool

def binaryActiveSupport {n : ℕ} (r : BinaryPauliRow n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => r j ≠ (false, false))

def binaryRowNonzero {n : ℕ} (r : BinaryPauliRow n) : Prop :=
  ∃ j, r j ≠ (false, false)

noncomputable def binaryPivot {n : ℕ} (r : BinaryPauliRow n) (hr : binaryRowNonzero r) : Fin n :=
  Classical.choose (show ∃ j, j ∈ binaryActiveSupport r from by
    rcases hr with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)

theorem binaryPivot_mem {n : ℕ} (r : BinaryPauliRow n) (hr : binaryRowNonzero r) :
    binaryPivot r hr ∈ binaryActiveSupport r := by
  unfold binaryPivot
  exact Classical.choose_spec (show ∃ j, j ∈ binaryActiveSupport r from by
    rcases hr with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)

theorem binaryPivot_active {n : ℕ} (r : BinaryPauliRow n) (hr : binaryRowNonzero r) :
    r (binaryPivot r hr) ≠ (false, false) := by
  have hp := binaryPivot_mem r hr
  exact (Finset.mem_filter.mp hp).2

theorem binary_activeSupport_nonempty {n : ℕ} (r : BinaryPauliRow n)
    (hr : binaryRowNonzero r) : (binaryActiveSupport r).Nonempty := by
  rcases hr with ⟨j, hj⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩

end Coelestis.QuantumInformation

namespace Coelestis.QuantumInformation

theorem binaryPivot_ne_of_disjoint {m n : ℕ}
    (rows : Fin m → BinaryPauliRow n)
    (hrs : ∀ i, binaryRowNonzero (rows i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (binaryActiveSupport (rows i))
      (binaryActiveSupport (rows j))) :
    Function.Injective (fun i => binaryPivot (rows i) (hrs i)) := by
  intro i j heq
  by_contra hij
  have hmemi := binaryPivot_mem (rows i) (hrs i)
  have hmemj := binaryPivot_mem (rows j) (hrs j)
  have hnd := hdisj i j hij
  have hmemj' : binaryPivot (rows i) (hrs i) ∈ binaryActiveSupport (rows j) := by
    simpa [heq] using hmemj
  exact (Finset.disjoint_left.mp hnd hmemi hmemj')

end Coelestis.QuantumInformation
