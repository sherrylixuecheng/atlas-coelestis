import Coelestis.ContinuumMechanics.VortexLinePushforward

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics

example (s : ℝ) : HasDerivAt (fun r : ℝ => r + 1) 1 s := by
  exact (hasDerivAt_id s).add_const 1

example (s : ℝ) : HasDerivAt (id ∘ (fun r : ℝ => r + 1)) 1 s := by
  simpa using vortex_line_pushforward id
    (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 1) (fun _ => 1)
    (fun _ => hasFDerivAt_id _) (by simp)
    (fun r : ℝ => r + 1) (fun _ => 1)
    (fun r => by simpa using (hasDerivAt_id r).add_const 1) s

end Coelestis.ContinuumMechanics
