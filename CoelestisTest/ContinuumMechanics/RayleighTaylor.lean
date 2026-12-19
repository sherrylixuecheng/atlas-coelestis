import Coelestis.ContinuumMechanics.RayleighTaylor

namespace Coelestis.ContinuumMechanics

/-- The heavier upper fluid admits a growing mode with unit real growth exponent. -/
example : ∃ a b : ℝ, 1 * a = 1 ∧ -(1 : ℝ) * b = 1 ∧
    1 * (1 * a + 2) = 3 * (1 * b + 2) :=
  (rayleigh_taylor_growth_sq_iff (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

end Coelestis.ContinuumMechanics
