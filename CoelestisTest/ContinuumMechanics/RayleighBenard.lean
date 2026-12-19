import Coelestis.ContinuumMechanics.RayleighBenard

namespace Coelestis.ContinuumMechanics

/-- The stationary amplitude equations admit a nonzero mode at a = 1 and b = 2. -/
example : ∃ w θ : ℝ, w ≠ 0 ∧ (1 + 2) ^ 2 * w = 27 * 1 * θ ∧ (1 + 2) * θ = w :=
  (rayleigh_benard_stationary_mode_iff (by norm_num) (by norm_num)).mpr (by norm_num)

end Coelestis.ContinuumMechanics
