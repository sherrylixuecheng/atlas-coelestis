import Coelestis.ClassicalMechanics.KAMCorrectionDecay

namespace Coelestis.ClassicalMechanics

example : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
  apply kam_newton_correction_tendsto_zero
  simpa [abs_of_nonneg] using (summable_geometric_of_norm_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1))

end Coelestis.ClassicalMechanics
