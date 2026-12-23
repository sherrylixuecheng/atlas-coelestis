import Coelestis.CondensedMatter.LSMExchangePhase

set_option autoImplicit false
namespace Coelestis.CondensedMatter

example : lsmOrientedHopping (fun _ : Unit => (1 : ℂ)) (Equiv.refl _) Finset.univ = 1 := by
  simp [lsmOrientedHopping]

example : ‖lsmOrientedHopping (fun _ : Unit => (1 : ℂ)) (Equiv.refl _) Finset.univ‖ ≤ 1 :=
  lsm_oriented_hopping_bound _ _ _ (by simp)

end Coelestis.CondensedMatter

namespace LSMTest
open Coelestis.CondensedMatter

-- LSM hopping: normalized real state (3/5, 4/5) on two sites, swap: hopping 24/25 ≤ 1.
example : lsmOrientedHopping ![((3 / 5 : ℝ) : ℂ), ((4 / 5 : ℝ) : ℂ)] (Equiv.swap 0 1)
    Finset.univ = 24 / 25 := by
  simp [lsmOrientedHopping, Fin.sum_univ_two, map_ofNat]
  norm_num

example : ‖lsmOrientedHopping ![((3 / 5 : ℝ) : ℂ), ((4 / 5 : ℝ) : ℂ)] (Equiv.swap 0 1)
    Finset.univ‖ ≤ 1 :=
  lsm_oriented_hopping_bound _ _ _ (by
    simp [Fin.sum_univ_two]
    norm_num)

end LSMTest
