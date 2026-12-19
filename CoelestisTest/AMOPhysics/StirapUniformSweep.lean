import Coelestis.AMOPhysics.StirapUniformSweep

/-! Witnesses and known answers. -/

set_option autoImplicit false
namespace Coelestis.AMOPhysics

example (t : ℝ) : 0 ≤ 1 - (1 : ℝ) ^ 2 ∧ 1 - (1 : ℝ) ^ 2 ≤ 4 * (0 / (2 : ℝ)) ^ 2 := by
  apply stirap_uniform_leakage 2 0 (by norm_num) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    _ _ _ rfl rfl rfl t
  all_goals intro s; simp [hasDerivAt_const]

example : 4 * ((1 : ℝ) / 10) ^ 2 = 1 / 25 := by norm_num

end Coelestis.AMOPhysics
