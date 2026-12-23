import Coelestis.QuantumInformation.StabilizerRowAddInvolution

/-! QI-125 regression checks for binary tableau row-addition reversibility. -/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

example {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T : BinarySymplecticTableau ι V) (source target : V) :
    T.rowAdd source (T.rowAdd source target) = target := by
  exact T.rowAdd_involutive source target

example {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module (ZMod 2) V]
    (T : BinarySymplecticTableau ι V) {rows : ι → V}
    (source target : ι) (hne : source ≠ target) :
    Function.update
        (Function.update rows target (T.rowAdd (rows source) (rows target)))
        target (T.rowAdd (rows source) (T.rowAdd (rows source) (rows target))) = rows := by
  exact BinarySymplecticTableau.rowAdd_update_involutive (T := T) (rows := rows)
    source target hne

example :
    let T : BinarySymplecticTableau Unit (ZMod 2) :=
      { form := fun _ _ => 0
        add_left := by intros; simp
        add_right := by intros; simp
        alternating := by intro; simp }
    T.rowAdd 1 (T.rowAdd 1 0) = 0 := by
  dsimp
  change (1 : ZMod 2) + 1 = 0
  exact ZModModule.add_self 1

/-- One-qubit tableau with the symplectic form `x z' + z x'`, rows indexed by `Fin 3`. -/
private def oneQubit : BinarySymplecticTableau (Fin 3) (ZMod 2 × ZMod 2) where
  form a b := a.1 * b.2 + a.2 * b.1
  add_left a b c := by simp only [Prod.fst_add, Prod.snd_add]; ring
  add_right a b c := by simp only [Prod.fst_add, Prod.snd_add]; ring
  alternating a := by
    show a.1 * a.2 + a.2 * a.1 = 0
    rw [mul_comm a.2 a.1]
    exact ZModModule.add_self _

/-- Known answers: adding `Y = (1,1)` to `Z = (0,1)` gives `X = (1,0)`, and adding `Y`
again restores `Z`. -/
example : oneQubit.rowAdd (1, 1) (0, 1) = (1, 0) ∧
    oneQubit.rowAdd (1, 1) (oneQubit.rowAdd (1, 1) (0, 1)) = (0, 1) :=
  ⟨by decide, oneQubit.rowAdd_involutive _ _⟩

/-- Reversing the row operation `row 2 := row 2 + row 0` on the tableau `[X, Y, Z]`. -/
example : Function.update
    (Function.update ![((1, 0) : ZMod 2 × ZMod 2), (1, 1), (0, 1)] 2
      (oneQubit.rowAdd (1, 0) (0, 1))) 2
    (oneQubit.rowAdd (1, 0) (oneQubit.rowAdd (1, 0) (0, 1))) =
    ![((1, 0) : ZMod 2 × ZMod 2), (1, 1), (0, 1)] :=
  BinarySymplecticTableau.rowAdd_update_involutive (T := oneQubit)
    (rows := ![((1, 0) : ZMod 2 × ZMod 2), (1, 1), (0, 1)]) 0 2 (by decide)

end Coelestis.QuantumInformation
