import Coelestis.QuantumInformation.StabilizerPivotColumnElimination

/-! QI-125 tests for pivot-column elimination on a one-qubit binary tableau. -/

set_option autoImplicit false
namespace Coelestis.QuantumInformation
namespace StabilizerPivotColumnEliminationTest

/-- One-qubit binary tableau with the symplectic form `x z' + z x'`. -/
def oneQubit : BinarySymplecticTableau (Fin 2) (ZMod 2 × ZMod 2) where
  form a b := a.1 * b.2 + a.2 * b.1
  add_left a b c := by simp only [Prod.fst_add, Prod.snd_add]; ring
  add_right a b c := by simp only [Prod.fst_add, Prod.snd_add]; ring
  alternating a := by
    show a.1 * a.2 + a.2 * a.1 = 0
    rw [mul_comm a.2 a.1]
    exact ZModModule.add_self _

/-- Rows `X = (1,0)` (pivot source) and `Y = (1,1)` (target). -/
def rows : Fin 2 → ZMod 2 × ZMod 2 := ![(1, 0), (1, 1)]

/-- Witness: the x-column entries agree, so the target x-entry is cleared and
the source is unchanged. -/
example :
    (Function.update rows 1 (oneQubit.rowAdd (rows 0) (rows 1)) 1).1 = 0 ∧
    Function.update rows 1 (oneQubit.rowAdd (rows 0) (rows 1)) 0 = rows 0 :=
  binary_pivot_clears_target oneQubit rows 0 1 Prod.fst (fun _ _ => rfl)
    (by decide) rfl

/-- Known answer: the eliminated target row is `Z = (0,1)`. -/
example : Function.update rows 1 (oneQubit.rowAdd (rows 0) (rows 1)) 1 = (0, 1) := by
  decide

end StabilizerPivotColumnEliminationTest
end Coelestis.QuantumInformation
