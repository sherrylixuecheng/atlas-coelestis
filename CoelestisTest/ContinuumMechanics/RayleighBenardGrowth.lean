import Coelestis.ContinuumMechanics.RayleighBenardGrowth

namespace Coelestis.ContinuumMechanics

/-- For q = Pr = a = 1 and Ra = 4 the growing real root σ = 1 solves
the characteristic equation. -/
example : (1 + (1 : ℂ)) * (1 + (((1 : ℝ) * 1 : ℝ) : ℂ)) * 1 = (4 : ℂ) := by
  norm_num

example : ∃ σ : ℝ, 0 ≤ σ ∧ (σ + 1) * (σ + 1 * 1) * 1 = 1 * 4 * 1 :=
  rayleigh_benard_nondamped_mode_exists (a := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Coelestis.ContinuumMechanics
