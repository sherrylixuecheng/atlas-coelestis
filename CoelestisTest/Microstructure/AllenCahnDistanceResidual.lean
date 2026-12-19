import Coelestis.Microstructure.AllenCahnDistanceResidual

/-! Non-vacuity and known-answer checks. -/
set_option autoImplicit false

namespace Coelestis.Microstructure

example : ∃ ε : ℝ, 0 < ε ∧
    -(deriv (deriv (allenCahnWave ε)) 0 * 1) +
      (allenCahnWave ε 0 ^ 3 - allenCahnWave ε 0) / ε ^ 2 = 0 := by
  refine ⟨1, by norm_num, ?_⟩
  simpa using allenCahn_distance_residual (ε := 1) (s := 0) (dt := 0)
    (lap := 0) (gradSq := 1) (by norm_num)

end Coelestis.Microstructure
