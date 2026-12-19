import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# PP-13 · Negative one-loop beta function for colour SU(3)

In four-dimensional colour SU(3) with a fixed number `n_f` of fundamental
Dirac flavours, take the one-loop formula for `d g / d log μ` as input.
For positive gauge coupling `g`, the sign follows from the coefficient
`11 - 2 n_f / 3`, which is positive exactly for `n_f < 17`.
The loop calculation, flavour thresholds, higher-order corrections and
ultraviolet limits of the running coupling are outside this result.
-/

namespace Coelestis.ParticlePhysics

/-- The one-loop truncation of `d g / d log μ` for colour SU(3). -/
noncomputable def su3OneLoopBeta (n_f : ℕ) (g : ℝ) : ℝ :=
  -(11 - (2 * (n_f : ℝ)) / 3) * g ^ 3 / (16 * Real.pi ^ 2)

/-- For positive coupling the given one-loop beta function is negative exactly up to 16 flavours. -/
theorem su3_one_loop_beta_neg_iff (n_f : ℕ) {g : ℝ} (hg : 0 < g) :
    su3OneLoopBeta n_f g < 0 ↔ n_f < 17 := by
  sorry

end Coelestis.ParticlePhysics
