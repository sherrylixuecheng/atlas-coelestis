import Coelestis.Microstructure.KohnOttoAveragedCoarsening

/-! Non-vacuity and known-answer checks. -/
set_option autoImplicit false

namespace Coelestis.Microstructure

example : (1 : ℝ) ^ 3 + 3 * 1 / 16 ≤ ((1 : ℝ) + 1) ^ 3 := by
  simpa using kohnOtto_integrated_energy_cube (T := 1) (by norm_num)
    (fun _ => 1) (fun _ => 1) id (fun _ => 0) (fun _ => 0)
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    (by intros; exact hasDerivAt_const _ _) (by intros; exact hasDerivAt_const _ _)
    (by intro t _; simpa using hasDerivAt_id t) rfl

example : (3 : ℝ) * 128 / 128 ≤ 128 ^ 3 := by
  apply kohnOtto_integrated_energy_long_time (L₀ := 1) <;> norm_num

end Coelestis.Microstructure
