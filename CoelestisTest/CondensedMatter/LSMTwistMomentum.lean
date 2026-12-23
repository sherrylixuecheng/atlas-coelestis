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

namespace LSMTest
open Coelestis.CondensedMatter

-- LSM twist: four sites at half filling with z = i: (↓,↑,↓,↑) has phase i² = -1 and the
-- translated configuration has phase 1.
private def fourSite : Fin 4 → Bool := ![true, false, true, false]

private theorem fourSite_occ : lsmOccupation fourSite = 2 := by decide

example : lsmTwistPhase Complex.I (lsmShift fourSite) = 1 := by
  rw [lsmTwistPhase_shift_neg fourSite Complex.I (by norm_num [Complex.I_pow_four])
    (by rw [fourSite_occ, Complex.I_sq])]
  have hexp : (∑ i : Fin 4, i.val * (if fourSite i then 1 else 0)) = 2 := by decide
  rw [lsmTwistPhase, hexp, Complex.I_sq, neg_neg]

end LSMTest
