import Coelestis.ContinuumMechanics.VortexLinePushforward

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics

example (s : ℝ) : HasDerivAt (id ∘ (fun r : ℝ => r + 1)) 1 s := by
  simpa using vortex_line_pushforward id
    (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 1) (fun _ => 1)
    (fun _ => hasFDerivAt_id _) (by simp)
    (fun r : ℝ => r + 1) (fun _ => 1)
    (fun r => by simpa using (hasDerivAt_id r).add_const 1) s

end Coelestis.ContinuumMechanics

namespace VLTest
open Coelestis.ContinuumMechanics

-- Vortex line: Φ = exp with L x = eˣ, ω₀ ≡ 1, ω(y) = y, γ(r) = 2r, ρ ≡ 2.
example (s : ℝ) : HasDerivAt (Real.exp ∘ fun r : ℝ => 2 * r) (2 * Real.exp (2 * s)) s := by
  simpa using vortex_line_pushforward Real.exp
    (fun x => Real.exp x • ContinuousLinearMap.id ℝ ℝ) (fun _ => 1) id
    (fun x => by
      have := (Real.hasDerivAt_exp x).hasFDerivAt
      convert this using 1
      ext
      simp) (by simp)
    (fun r : ℝ => 2 * r) (fun _ => 2)
    (fun r => by simpa using (hasDerivAt_id r).const_mul 2) s

end VLTest
