import Mathlib

/-!
# AM-20 · Uniform resonant STIRAP sweep

The pulse pair has constant strength Ω and mixing angle ωt. In the rotating
dark/bright basis let the intermediate amplitude be −i c. Assume the real
resonant evolution equations and initial dark state. The generator preserves
the norm and Ωd + ωc. These two invariants bound leakage at every time,
including the quarter-turn at which d² is the target population. No pulse
shaping, detuning, or general adiabatic theorem is assumed or proved.
-/

set_option autoImplicit false
namespace Coelestis.AMOPhysics

/-- Quadratic leakage bound for any global solution of the rotating-frame ODE. -/
theorem stirap_uniform_leakage (Ω ω : ℝ) (hΩ : 0 < Ω) (d b c : ℝ → ℝ)
    (hd : ∀ t, HasDerivAt d (-ω * b t) t)
    (hb : ∀ t, HasDerivAt b (ω * d t - Ω * c t) t)
    (hc : ∀ t, HasDerivAt c (Ω * b t) t)
    (hd₀ : d 0 = 1) (hb₀ : b 0 = 0) (hc₀ : c 0 = 0) (t : ℝ) :
    0 ≤ 1 - d t ^ 2 ∧ 1 - d t ^ 2 ≤ 4 * (ω / Ω) ^ 2 := by
  sorry

end Coelestis.AMOPhysics
