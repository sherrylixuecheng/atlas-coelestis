import Coelestis.ContinuumMechanics.KolmogorovInertialLimit

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics

open Filter
open scoped Topology

example : Tendsto (fun n : ℕ => (0 : ℝ) / 1) atTop (𝓝 (-(4 / 5 : ℝ) * 0)) := by
  refine kolmogorov_moving_separation (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => 1) (fun _ => 0) (fun _ => 2) (fun _ => 1) (fun _ => 0) 0
    (by simp) (by intro n; constructor <;> norm_num) ?_ ?_ ?_ (by simp) ?_ ?_
  · exact fun _ _ _ => hasDerivAt_const _ _
  · intro n
    simpa only [mul_zero, sub_zero] using
      (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) (0 : ℝ) from continuousAt_const)
  · intro n s _
    simpa using (hasDerivAt_const s (0 : ℝ))
  · simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  · exact tendsto_const_nhds

end Coelestis.ContinuumMechanics
