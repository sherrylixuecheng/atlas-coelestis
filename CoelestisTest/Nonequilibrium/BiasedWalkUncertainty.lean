import Coelestis.Nonequilibrium.BiasedWalkUncertainty

namespace Coelestis.Nonequilibrium.Test

/-- Rates two and one at unit duration have variance three, mean one and entropy log two. -/
example : (3 : ℝ) ≥ 2 / Real.log 2 := by
  have h := biasedWalkUncertainty (a := 2) (b := 1) (T := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end Coelestis.Nonequilibrium.Test
