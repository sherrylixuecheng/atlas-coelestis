import Coelestis.ParticlePhysics.BetaSchemeTwoLoopInvariant

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.ParticlePhysics

private def testScheme (g : ℝ) : ℝ := g + 2 * g^3
private def testBeta (g : ℝ) : ℝ := -3 * g^3 + 7 * g^5

private theorem testScheme_derivative (g : ℝ) : HasDerivAt testScheme (1 + 3 * 2 * g^2) g := by
  have h := (hasDerivAt_id g).add ((hasDerivAt_pow 3 g).const_mul (2 : ℝ))
  apply h.congr_deriv
  ring

/-- The nonzero cubic change of coupling preserves a nonzero quintic coefficient. -/
example :
    Tendsto (fun g => (deriv testScheme g * testBeta g - (-3) * (testScheme g)^3) /
      (testScheme g)^5) (𝓝[≠] (0 : ℝ)) (𝓝 7) := by
  refine (beta_scheme_two_loop_limits testScheme testBeta (fun _ => 0) (fun _ => 0)
    (fun _ => 0) 2 (-3) 7 continuousAt_const continuousAt_const continuousAt_const
    ?_ ?_ ?_).2
  · exact Eventually.of_forall fun g => by simp [testScheme]
  · exact Eventually.of_forall fun g => by simpa using testScheme_derivative g
  · exact Eventually.of_forall fun g => by simp [testBeta]

/-- A higher-order residual remains detectable at finite coupling. -/
example : deriv testScheme 1 * testBeta 1 -
    ((-3) * (testScheme 1)^3 + 7 * (testScheme 1)^5) = -1592 := by
  rw [(testScheme_derivative 1).deriv]
  norm_num [testScheme, testBeta]

end Coelestis.ParticlePhysics
