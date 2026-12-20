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

end Coelestis.QuantumInformation
