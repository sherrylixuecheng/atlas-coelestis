import Coelestis.CondensedMatter.LSMExchangePhase

set_option autoImplicit false
namespace Coelestis.CondensedMatter

example : lsmOrientedHopping (fun _ : Unit => (1 : ℂ)) (Equiv.refl _) Finset.univ = 1 := by
  simp [lsmOrientedHopping]

example : ‖lsmOrientedHopping (fun _ : Unit => (1 : ℂ)) (Equiv.refl _) Finset.univ‖ ≤ 1 :=
  lsm_oriented_hopping_bound _ _ _ (by simp)

end Coelestis.CondensedMatter
