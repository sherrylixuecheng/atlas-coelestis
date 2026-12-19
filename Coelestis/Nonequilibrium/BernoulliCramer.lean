import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# NE-43 · Interior Bernoulli Cramér transform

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
  let t₀ := Real.log (q * (1 - p) / (p * (1 - q)))
  change _ ≤ q * t₀ - Real.log ((1 - p) + p * Real.exp t₀)
  have hp' : 0 < 1 - p := sub_pos.2 hpOne
  have hq' : 0 < 1 - q := sub_pos.2 hqOne
  have htilt : Real.exp t₀ = q * (1 - p) / (p * (1 - q)) :=
    Real.exp_log (by positivity)
  have hsum : (1 - p) + p * Real.exp t₀ = (1 - p) / (1 - q) := by
    rw [htilt]
    field_simp [hp.ne', hq'.ne']
    <;> ring
  have hfactor : (1 - p) + p * Real.exp t =
      ((1 - p) / (1 - q)) * ((1 - q) + q * Real.exp (t - t₀)) := by
    rw [show t = t₀ + (t - t₀) by ring, Real.exp_add, htilt]
    have hsame : t₀ + (t - t₀) - t₀ = t - t₀ := by ring
    rw [hsame]
    field_simp [hp.ne', hq'.ne']
    <;> ring
  have hjensen := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t - t₀))
    hq'.le hq.le (show (1 - q) + q = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hjensen
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp] at hlog
  rw [hsum, hfactor, Real.log_mul (by positivity) (by positivity)]
  linarith

end Coelestis.Nonequilibrium
