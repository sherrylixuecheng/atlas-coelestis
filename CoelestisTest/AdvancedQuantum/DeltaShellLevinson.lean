import Coelestis.AdvancedQuantum.DeltaShellLevinson

/-! QA-07 · Quarter-period shell matching and the resonant Levinson limit. -/

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace Coelestis.AdvancedQuantum

example :
    deltaShellPhaseX (Real.pi / 2) (Real.pi / 2) = 1 ∧
      deltaShellPhaseY (Real.pi / 2) (Real.pi / 2) = 1 := by
  have hp : 0 < Real.pi / 2 := by positivity
  constructor
  · rw [deltaShellPhaseX, show 2 * (Real.pi / 2) = Real.pi by ring,
      Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]
    simp
  · rw [deltaShellPhaseY, Real.sinc_of_ne_zero hp.ne', Real.sin_pi_div_two]
    field_simp [hp.ne']

example : Tendsto (deltaShellPhase 1) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
  have h := (delta_shell_levinson 1 1 (by norm_num) (by norm_num)).2
  rw [if_congr (delta_shell_positive_rate_exists_unique 1 1 (by norm_num) (by norm_num))
    rfl rfl] at h
  simpa using h

end Coelestis.AdvancedQuantum
