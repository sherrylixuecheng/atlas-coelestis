import Coelestis.CondensedMatter.LSMTwistMomentum

/-! The two-site, one-down-spin configuration changes twist phase from 1 to −1. -/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

private def twoSiteOccupation (i : Fin 2) : Bool := decide (i = 0)

example : (-1 : ℂ) ^ lsmOccupation twoSiteOccupation = -1 := by
  norm_num [lsmOccupation, twoSiteOccupation, Fin.sum_univ_two]

example : lsmTwistPhase (-1) (lsmShift twoSiteOccupation) = -1 := by
  rw [lsmTwistPhase_shift_neg twoSiteOccupation (-1) (by norm_num)
    (by norm_num [lsmOccupation, twoSiteOccupation, Fin.sum_univ_two])]
  norm_num [lsmTwistPhase, twoSiteOccupation, Fin.sum_univ_two]

end Coelestis.CondensedMatter
