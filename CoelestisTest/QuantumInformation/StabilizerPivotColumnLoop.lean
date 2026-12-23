import Coelestis.QuantumInformation.StabilizerPivotColumnLoop

/-! QI-125 tests for the finite pivot-column loop on one-qubit binary rows. -/

set_option autoImplicit false
namespace Coelestis.QuantumInformation
namespace StabilizerPivotColumnLoopTest

/-- One-qubit binary tableau with the symplectic form `x z' + z x'`. -/
def oneQubit : BinarySymplecticTableau Unit (ZMod 2 × ZMod 2) where
  form a b := a.1 * b.2 + a.2 * b.1
  add_left a b c := by simp only [Prod.fst_add, Prod.snd_add]; ring
  add_right a b c := by simp only [Prod.fst_add, Prod.snd_add]; ring
  alternating a := by
    show a.1 * a.2 + a.2 * a.1 = 0
    rw [mul_comm a.2 a.1]
    exact ZModModule.add_self _

private theorem fst_add (a b : ZMod 2 × ZMod 2) : (a + b).1 = a.1 + b.1 := rfl

/-- Known answer: clearing the x-column with source `X` maps `[X, Y, Z, I]`
to `[I, Z, Z, I]`. -/
example : clearPivotColumn oneQubit (1, 0) Prod.fst fst_add
    [(1, 0), (1, 1), (0, 1), (0, 0)] 1 = [(0, 0), (0, 1), (0, 1), (0, 0)] := by
  decide

/-- Witness: the source `X` has x-bit one, so every returned row has x-bit zero. -/
example : ∀ r ∈ clearPivotColumn oneQubit (1, 0) Prod.fst fst_add
    [(1, 0), (1, 1), (0, 1), (0, 0)] 1, r.1 = 0 :=
  clearPivotColumn_coord_zero oneQubit (1, 0) Prod.fst fst_add rfl _

end StabilizerPivotColumnLoopTest
end Coelestis.QuantumInformation
