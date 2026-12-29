import CoelestisStatements.ContinuumMechanics.RayleighBenard
import CoelestisStatements.ContinuumMechanics.RayleighBenardGrowth

/-!
# FL-20 · Free-free neutral-curve isolation near onset

For each vertical sine mode the neutral curve is `(a+b)^3/a`, with
horizontal squared wave number a > 0 and vertical squared wave number
b = (nπ)^2. Factor the excess over that mode's minimum. The factor gives
a quantitative restriction on horizontal wave numbers near onset.
Below the second vertical threshold only the fundamental mode can
have its neutral value at or below the supplied Rayleigh number.
At the global critical value the admissible mode and positive wave
number are unique. The argument applies to the linear free-free
dispersion model and makes no assertion about nonlinear evolution.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- The neutral-curve excess over the minimum of a fixed vertical mode. -/
theorem rayleigh_benard_neutral_curve_excess (a b : ℝ) (ha : 0 < a) :
    (a + b) ^ 3 / a - 27 * b ^ 2 / 4 = (2 * a - b) ^ 2 * (a + 4 * b) / (4 * a) := by
  sorry

/-- Below the second vertical threshold, the neutral curve admits only
the fundamental vertical mode, with an explicit bound on its horizontal mismatch. -/
theorem rayleigh_benard_neutral_window (k Ra : ℝ) (n : ℕ) (hk : 0 < k) (hn : 1 ≤ n)
    (hUpper : Ra < 108 * Real.pi ^ 4)
    (hNeutral : (k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2 ≤ Ra) :
    n = 1 ∧ (2 * k ^ 2 - Real.pi ^ 2) ^ 2 ≤ 4 * (Ra - 27 * Real.pi ^ 4 / 4) := by
  sorry

/-- The critical value is attained only by the fundamental vertical mode
and the positive horizontal wave number π/√2. -/
theorem rayleigh_benard_neutral_critical_iff (k : ℝ) (n : ℕ) (hk : 0 < k) (hn : 1 ≤ n) :
    (k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2 = 27 * Real.pi ^ 4 / 4 ↔
      n = 1 ∧ k = Real.pi / Real.sqrt 2 := by
  sorry

/-- A nondecaying free-free sine mode below the second vertical threshold
is nonoscillatory and satisfies the fundamental-mode horizontal bound. -/
theorem rayleigh_benard_nondamped_mode_window (k Ra Pr : ℝ) (n : ℕ) (σ : ℂ)
    (hk : 0 < k) (hn : 1 ≤ n) (hPr : 0 < Pr) (hσ : 0 ≤ σ.re)
    (hUpper : Ra < 108 * Real.pi ^ 4)
    (hDisp : let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
      (σ + (q : ℂ)) * (σ + ((Pr * q : ℝ) : ℂ)) * (q : ℂ) =
        ((Pr * Ra * k ^ 2 : ℝ) : ℂ)) :
    σ.im = 0 ∧ n = 1 ∧
      (2 * k ^ 2 - Real.pi ^ 2) ^ 2 ≤ 4 * (Ra - 27 * Real.pi ^ 4 / 4) := by
  sorry

end Coelestis.ContinuumMechanics
