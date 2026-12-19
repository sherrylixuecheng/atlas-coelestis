import Coelestis.CriticalPhenomena.SimonLiebDecay

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

private def twoSiteDistance (x y : Bool) : ℕ := if x = y then 0 else 1
private noncomputable def twoSiteCorr (x y : Bool) : ℝ := if x = y then 1 else 1 / 2
private def twoSiteBoundary (x : Bool) : Finset Bool := {!x}

-- The two-site witness has a nonempty cut and saturates the one-block estimate.
example : twoSiteCorr false true ≤ (1 / 2 : ℝ) ^ (1 : ℕ) := by
  refine simonLieb_le_pow twoSiteDistance twoSiteCorr twoSiteBoundary (fun _ _ => 1 / 2)
    1 (1 / 2) ?_ ?_ ?_ ?_ ?_ ?_ 1 false true (by decide)
  · intro x z y
    cases x <;> cases z <;> cases y <;> decide
  · intro x z _
    cases x <;> cases z <;> decide
  · intro _ _ _
    norm_num
  · intro x
    simp [twoSiteBoundary]
  · intro x y
    cases x <;> cases y <;> norm_num [twoSiteCorr]
  · intro x y h
    cases x <;> cases y <;> norm_num [twoSiteDistance] at h <;>
      norm_num [twoSiteCorr, twoSiteBoundary]

example : twoSiteCorr false true = 1 / 2 := by
  rfl

end Coelestis.CriticalPhenomena
