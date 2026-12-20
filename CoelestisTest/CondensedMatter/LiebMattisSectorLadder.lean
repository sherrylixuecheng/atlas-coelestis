import Coelestis.CondensedMatter.LiebMattisSectorLadder

/-! # CD-22 · Raising in the finite down-site basis -/

set_option autoImplicit false
open Matrix QM.ManyBody Coelestis.CondensedMatter

private def oneDown : SpinSector (Fin 3) 1 :=
  ⟨{0}, show ({0} : Finset (Fin 3)).card = 1 by decide⟩

private def twoDown : SpinSector (Fin 3) 2 :=
  ⟨{0, 1}, show ({0, 1} : Finset (Fin 3)).card = 2 by decide⟩

private def otherTwoDown : SpinSector (Fin 3) 2 :=
  ⟨{1, 2}, show ({1, 2} : Finset (Fin 3)).card = 2 by decide⟩

example :
    heisenberg (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 1 * liebMattisRaise 1 =
      liebMattisRaise 1 * heisenberg (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 2 :=
  lieb_mattis_raise_intertwines_heisenberg (⊤ : SimpleGraph (Fin 2)) {0} (fun _ _ => 1) 1

example : liebMattisRaise 1 oneDown twoDown = 1 := by
  rw [liebMattisRaise, ite_eq_left (by decide)]

example : liebMattisRaise 1 oneDown otherTwoDown = 0 := by
  rw [liebMattisRaise, ite_eq_right (by decide)]
