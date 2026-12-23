import Coelestis.CriticalPhenomena.IsingCurrentPathSwitch

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

open Set
open scoped symmDiff

example : isingCurrentParity (fun _ : Unit => (Set.univ : Set Unit)) ({()} : Set Unit) () = 1 := by
  simp [isingCurrentParity]

example : (∅ : Set Unit) ∆ ({()} : Set Unit) = ({()} : Set Unit) := by simp

/-- Two parallel current copies at one vertex: switching the closed path `{0, 1}`
toggles the parity of the one-copy coloring by `|{0,1}| mod 2 = 0`, through the
toggle theorem. -/
example :
    isingCurrentParity (fun _ : Unit => (Set.univ : Set (Fin 2)))
      (({0} : Set (Fin 2)) ∆ Set.univ) () = 1 := by
  rw [ising_current_path_toggle]
  simp [isingCurrentParity, Set.ncard_univ]

/-- Non-vacuity of the switching bijection: a path inside the allowed set and
source parities below two. -/
example :=
  ising_current_switch_equiv (fun _ : Unit => (Set.univ : Set (Fin 2)))
    (Set.univ : Set (Fin 2)) Set.univ subset_rfl (fun _ => 0) (fun _ => Nat.zero_lt_two)

example :
    isingCurrentParity (fun _ : Unit => (Set.univ : Set (Fin 2)))
      (({0} : Set (Fin 2)) ∆ {0}) () = 0 :=
  ising_current_parity_self_toggle _ _ _

end Coelestis.CriticalPhenomena
