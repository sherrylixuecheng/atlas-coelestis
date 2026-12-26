import Coelestis.CriticalPhenomena.WidomOneSidedMagnetization

/-!
# Tests for the one-sided Widom magnetization (CP-10)

Mean-field powers `a_t = 1/2`, `a_h = 3/4` give `β = 1/2`. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena.Test

open Set

/-- Known answer: the mean-field magnetization exponent. -/
example : widomBeta (1 / 2) (3 / 4) = 1 / 2 := by
  norm_num [widomBeta]

/-- Known answer: the corner free energy at `t = -1`, `h = 2`. -/
example : cornerFreeEnergy (1 / 2) (3 / 4) (-1) 2 = -2 := by
  norm_num [cornerFreeEnergy]

/-- All hypotheses of the one-sided power law hold for the corner free energy with `m = 1`. -/
example {t : ℝ} (ht : t < 0) :
    HasDerivWithinAt (cornerFreeEnergy (1 / 2) (3 / 4) t)
      (-((-t) ^ widomBeta (1 / 2) (3 / 4) * 1)) (Ici 0) 0 := by
  have hUnit := (widom_two_sided_magnetization_counterexample (aT := 1 / 2) (3 / 4)
    (show (-1 : ℝ) < 0 by norm_num)).2.1
  rw [neg_neg, Real.one_rpow] at hUnit
  exact widom_one_sided_magnetization (by norm_num)
    (cornerFreeEnergy_homogeneous (3 / 4) (by norm_num)) hUnit ht

end Coelestis.CriticalPhenomena.Test
