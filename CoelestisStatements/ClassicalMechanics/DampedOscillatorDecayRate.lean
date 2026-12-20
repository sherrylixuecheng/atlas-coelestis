import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Decay rates of the damped oscillator and optimality of critical damping (CM-18 extension)

Theory: for the damped oscillator `m x'' + γ x' + k x = 0` with `m, k > 0` and `γ ≥ 0`,
the characteristic roots are `(-γ ± √(γ² - 4mk))/(2m)`. The slowest mode decays at the rate
`σ(γ) = (γ - √(γ² - 4mk))/(2m)` when `γ² ≥ 4mk`, and at `σ(γ) = γ/(2m)` (with oscillation
frequency `ω_d = √(4mk - γ²)/(2m)`) when `γ² < 4mk`. Among all damping constants the slowest
rate is largest exactly at critical damping `γ = 2√(mk)`, where it equals the undamped
frequency `ω₀ = √(k/m)`.

Setting and assumptions: a real scalar coordinate `x(t)`, real parameters `m > 0`, `k > 0`,
`γ ≥ 0` (each result lists the ones it uses as explicit hypotheses), and the regime
conditions `γ² < 4mk` (underdamped), `γ² = 4mk` (critical), `γ² > 4mk` (overdamped).

Version: `dampedSlowRate m γ k = (γ - √(γ² - 4mk))/(2m)` with Mathlib's `Real.sqrt`, which is
`0` on negative arguments; it therefore equals `γ/(2m)` in the underdamped regime
(`damped_slowRate_underdamped`) and is the single "slowest-mode rate" in all regimes.
Decay rates are stated for explicit modes: every real characteristic root `r` satisfies
`r ≤ -σ`; `exp(-σt)` solves the equation when `γ² ≥ 4mk`; `t exp(-σt)` solves it at
critical damping; and in the underdamped regime every
`exp(-σt)(A cos ω_d t + B sin ω_d t)` solves it and is bounded by `(|A| + |B|) exp(-σt)`.
Optimality: `σ(γ) ≤ √(k/m)`, with equality if and only if `γ = 2√(mk)`.

Proof sketch: derivatives with `HasDerivAt`; the characteristic identities
`mσ² - γσ + k = 0` (real regime), `2mσ = γ` (critical) and
`m(σ² - ω_d²) - γσ + k = 0`, `2mσ = γ` (underdamped) close the equations by
`linear_combination`. For optimality, `σ = γ/(2m) < ω₀` below critical damping, and above it
`σ · σ' = ω₀²` with the fast rate `σ' = (γ + √(γ² - 4mk))/(2m) > σ`, so `σ < ω₀`.

Not covered: that every solution of the equation is a combination of these modes (CM-18.6,
Physlib uniqueness, is not imported here), the overdamped general solution bound, complex
characteristic roots, driven oscillators (CM-40) and energy-decay (Lyapunov) rates.
Catalogue id: CM-18 (new local extension; parent unchanged). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- Decay rate of the slowest mode, `(γ - √(γ² - 4mk))/(2m)`; since `Real.sqrt` vanishes on
negative arguments this is `γ/(2m)` in the underdamped regime. -/
noncomputable def dampedSlowRate (m γ k : ℝ) : ℝ :=
  (γ - Real.sqrt (γ ^ 2 - 4 * m * k)) / (2 * m)

/-- Damped angular frequency `ω_d = √(4mk - γ²)/(2m)` (zero unless underdamped). -/
noncomputable def dampedFreq (m γ k : ℝ) : ℝ :=
  Real.sqrt (4 * m * k - γ ^ 2) / (2 * m)

/-- Underdamped regime: the slowest rate is the envelope rate `γ/(2m)`. -/
theorem damped_slowRate_underdamped {m γ k : ℝ} (hUnder : γ ^ 2 < 4 * m * k) :
    dampedSlowRate m γ k = γ / (2 * m) := by
  sorry

/-- Critical damping: the rate is `γ/(2m) = √(k/m)`, the undamped frequency. -/
theorem damped_slowRate_critical {m γ k : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ)
    (hCrit : γ ^ 2 = 4 * m * k) :
    dampedSlowRate m γ k = γ / (2 * m) ∧ dampedSlowRate m γ k = Real.sqrt (k / m) := by
  sorry

/-- Overdamped regime: the slowest rate is positive and below the envelope rate `γ/(2m)`. -/
theorem damped_slowRate_overdamped {m γ k : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ)
    (hOver : 4 * m * k < γ ^ 2) :
    0 < dampedSlowRate m γ k ∧ dampedSlowRate m γ k < γ / (2 * m) := by
  sorry

/-- Every real characteristic root `r` (an exponential mode `exp(r t)`) satisfies
`r ≤ -σ`: no real mode decays more slowly than the slowest rate. -/
theorem damped_real_root_le_neg_slowRate {m γ k : ℝ} (hm : 0 < m) {r : ℝ}
    (hRoot : m * r ^ 2 + γ * r + k = 0) :
    r ≤ -dampedSlowRate m γ k := by
  sorry

/-- For `γ² ≥ 4mk` the slowest mode `exp(-σt)` solves `m x'' + γ x' + k x = 0`. -/
theorem damped_slow_mode_solution {m γ k : ℝ} (hm : 0 < m) (hReal : 4 * m * k ≤ γ ^ 2)
    (t : ℝ) :
    m * deriv (deriv (fun s => Real.exp (-dampedSlowRate m γ k * s))) t
      + γ * deriv (fun s => Real.exp (-dampedSlowRate m γ k * s)) t
      + k * Real.exp (-dampedSlowRate m γ k * t) = 0 := by
  sorry

/-- At critical damping the secular mode `t exp(-σt)` also solves the equation. -/
theorem damped_critical_secular_mode {m γ k : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ)
    (hCrit : γ ^ 2 = 4 * m * k) (t : ℝ) :
    m * deriv (deriv (fun s => s * Real.exp (-dampedSlowRate m γ k * s))) t
      + γ * deriv (fun s => s * Real.exp (-dampedSlowRate m γ k * s)) t
      + k * (t * Real.exp (-dampedSlowRate m γ k * t)) = 0 := by
  sorry

/-- Underdamped regime: every `exp(-σt)(A cos ω_d t + B sin ω_d t)` solves the equation and
is bounded by `(|A| + |B|) exp(-σt)`, with `σ = γ/(2m)`. -/
theorem damped_underdamped_solution {m γ k : ℝ} (hm : 0 < m) (hUnder : γ ^ 2 < 4 * m * k)
    (A B : ℝ) :
    (∀ t, m * deriv (deriv (fun s => Real.exp (-dampedSlowRate m γ k * s)
          * (A * Real.cos (dampedFreq m γ k * s) + B * Real.sin (dampedFreq m γ k * s)))) t
        + γ * deriv (fun s => Real.exp (-dampedSlowRate m γ k * s)
          * (A * Real.cos (dampedFreq m γ k * s) + B * Real.sin (dampedFreq m γ k * s))) t
        + k * (Real.exp (-dampedSlowRate m γ k * t)
          * (A * Real.cos (dampedFreq m γ k * t) + B * Real.sin (dampedFreq m γ k * t))) = 0) ∧
    ∀ t, |Real.exp (-dampedSlowRate m γ k * t)
          * (A * Real.cos (dampedFreq m γ k * t) + B * Real.sin (dampedFreq m γ k * t))|
        ≤ (|A| + |B|) * Real.exp (-dampedSlowRate m γ k * t) := by
  sorry

/-- Optimality of critical damping: the slowest rate never exceeds the undamped frequency
`√(k/m)`, and equals it exactly at critical damping `γ = 2√(mk)`. -/
theorem damped_slowRate_le_critical {m γ k : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ) :
    dampedSlowRate m γ k ≤ Real.sqrt (k / m) ∧
      (dampedSlowRate m γ k = Real.sqrt (k / m) ↔ γ = 2 * Real.sqrt (m * k)) := by
  sorry

end Coelestis.ClassicalMechanics
