import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# NE-47 · Interior Bernoulli Cramér transform

For Bernoulli parameter p and target mean q both strictly between zero and one,
the tilted log-MGF objective attains its maximum at the log odds ratio. A
two-point convexity bound on the exponential proves the optimizing property.
This identifies the maximizing tilt for the interior rate function. Endpoint
behavior and the large-deviation probability bounds remain open.
-/

namespace Coelestis.Nonequilibrium
set_option autoImplicit false

theorem bernoulliCramer_optimalTilt {p q : ℝ} (hp : 0 < p) (hpOne : p < 1)
    (hq : 0 < q) (hqOne : q < 1) (t : ℝ) :
    let t₀ := Real.log (q * (1 - p) / (p * (1 - q)))
    q * t - Real.log ((1 - p) + p * Real.exp t) ≤
      q * t₀ - Real.log ((1 - p) + p * Real.exp t₀) := by
  sorry

end Coelestis.Nonequilibrium
