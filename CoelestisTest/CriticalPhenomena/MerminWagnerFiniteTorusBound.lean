import Coelestis.CriticalPhenomena.MerminWagnerFiniteTorusBound

set_option autoImplicit false
open scoped BigOperators
namespace Coelestis.CriticalPhenomena

example : mwFiniteTorusInfraredSum ({()} : Finset Unit) (fun _ => (1 : ℝ)) = 1 := by
  simp [mwFiniteTorusInfraredSum]

example :
    let X : Unit → Matrix Empty Empty ℂ := fun _ => 0
    let Y : Unit → Matrix Empty Empty ℂ := fun _ => 0
    let Z : Unit → Matrix Empty Empty ℂ := fun _ => 0
    let s : MWSpinSites X Y Z := {
      herm := by intro i; ext a b; exact Empty.elim a
      xx := by intro i j; ext a b; exact Empty.elim a
      xy := by intro i; ext a b; exact Empty.elim a
      xz := by intro i; ext a b; exact Empty.elim a
      xy_off := by intro i j h; ext a b; exact Empty.elim a
      xz_off := by intro i j h; ext a b; exact Empty.elim a }
    mw_finite_torus_correlation_bound s 2 ({()} : Finset Unit) (fun _ => (1 : ℝ)) 4
      (by simp) (by simp) (by norm_num [mwFiniteTorusInfraredSum]) := by
  norm_num [mwFiniteTorusInfraredSum]

end Coelestis.CriticalPhenomena
