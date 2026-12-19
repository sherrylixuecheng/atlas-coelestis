import Coelestis.Nonequilibrium.BernoulliCramer

namespace Coelestis.Nonequilibrium.Test

/-- At the mean of a fair Bernoulli law, the optimal tilt and the objective value are zero. -/
example (t : ℝ) : (1 / 2 : ℝ) * t - Real.log ((1 / 2 : ℝ) + (1 / 2) * Real.exp t) ≤ 0 := by
  have h := bernoulliCramer_optimalTilt (p := 1 / 2) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t
  norm_num at h ⊢
  exact h

end Coelestis.Nonequilibrium.Test
