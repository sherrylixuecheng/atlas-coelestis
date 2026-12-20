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

private lemma slowRate_root {m γ k : ℝ} (hm : 0 < m) (hReal : 4 * m * k ≤ γ ^ 2) :
    m * dampedSlowRate m γ k ^ 2 - γ * dampedSlowRate m γ k + k = 0 := by
  have hs2 : Real.sqrt (γ ^ 2 - 4 * m * k) ^ 2 = γ ^ 2 - 4 * m * k :=
    Real.sq_sqrt (by linarith)
  have hσ : dampedSlowRate m γ k * (2 * m) = γ - Real.sqrt (γ ^ 2 - 4 * m * k) := by
    unfold dampedSlowRate
    exact div_mul_cancel₀ _ (by positivity)
  have key : (4 * m) * (m * dampedSlowRate m γ k ^ 2 - γ * dampedSlowRate m γ k + k) = 0 := by
    linear_combination (dampedSlowRate m γ k * (2 * m)
      + (γ - Real.sqrt (γ ^ 2 - 4 * m * k)) - 2 * γ) * hσ + hs2
  exact (mul_eq_zero.mp key).resolve_left (by positivity : (4 : ℝ) * m ≠ 0)

private lemma hasDerivAt_osc (a b A B t : ℝ) :
    HasDerivAt (fun s => Real.exp (a * s) * (A * Real.cos (b * s) + B * Real.sin (b * s)))
      (Real.exp (a * t) * ((a * A + b * B) * Real.cos (b * t)
        + (a * B - b * A) * Real.sin (b * t))) t := by
  have he : HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * t) * (a * 1)) t :=
    ((hasDerivAt_id' t).const_mul a).exp
  have hc : HasDerivAt (fun s => Real.cos (b * s)) (-Real.sin (b * t) * (b * 1)) t :=
    ((hasDerivAt_id' t).const_mul b).cos
  have hs : HasDerivAt (fun s => Real.sin (b * s)) (Real.cos (b * t) * (b * 1)) t :=
    ((hasDerivAt_id' t).const_mul b).sin
  exact (he.mul ((hc.const_mul A).fun_add (hs.const_mul B))).congr_deriv (by ring)

/-- Underdamped regime: the slowest rate is the envelope rate `γ/(2m)`. -/
theorem damped_slowRate_underdamped {m γ k : ℝ} (hUnder : γ ^ 2 < 4 * m * k) :
    dampedSlowRate m γ k = γ / (2 * m) := by
  unfold dampedSlowRate
  rw [Real.sqrt_eq_zero'.mpr (by linarith), sub_zero]

/-- Critical damping: the rate is `γ/(2m) = √(k/m)`, the undamped frequency. -/
theorem damped_slowRate_critical {m γ k : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ)
    (hCrit : γ ^ 2 = 4 * m * k) :
    dampedSlowRate m γ k = γ / (2 * m) ∧ dampedSlowRate m γ k = Real.sqrt (k / m) := by
  have h1 : dampedSlowRate m γ k = γ / (2 * m) := by
    unfold dampedSlowRate
    rw [hCrit, sub_self, Real.sqrt_zero, sub_zero]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hsq : (γ / (2 * m)) ^ 2 = k / m := by
    rw [div_pow, hCrit, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- Overdamped regime: the slowest rate is positive and below the envelope rate `γ/(2m)`. -/
theorem damped_slowRate_overdamped {m γ k : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ)
    (hOver : 4 * m * k < γ ^ 2) :
    0 < dampedSlowRate m γ k ∧ dampedSlowRate m γ k < γ / (2 * m) := by
  have hmk : 0 < m * k := mul_pos hm hk
  have hs : 0 < Real.sqrt (γ ^ 2 - 4 * m * k) := Real.sqrt_pos.mpr (by linarith)
  have hγpos : 0 < γ := by
    by_contra hneg
    have h0 : γ = 0 := le_antisymm (not_lt.mp hneg) hγ
    rw [h0] at hOver
    nlinarith
  have hslt : Real.sqrt (γ ^ 2 - 4 * m * k) < γ :=
    (Real.sqrt_lt' hγpos).mpr (by linarith)
  unfold dampedSlowRate
  exact ⟨div_pos (by linarith) (by positivity),
    div_lt_div_of_pos_right (by linarith) (by positivity)⟩

/-- Every real characteristic root `r` (an exponential mode `exp(r t)`) satisfies
`r ≤ -σ`: no real mode decays more slowly than the slowest rate. -/
theorem damped_real_root_le_neg_slowRate {m γ k : ℝ} (hm : 0 < m) {r : ℝ}
    (hRoot : m * r ^ 2 + γ * r + k = 0) :
    r ≤ -dampedSlowRate m γ k := by
  have hsq : (2 * m * r + γ) ^ 2 = γ ^ 2 - 4 * m * k := by
    linear_combination (4 * m) * hRoot
  have hs : Real.sqrt (γ ^ 2 - 4 * m * k) = |2 * m * r + γ| := by
    rw [← hsq, Real.sqrt_sq_eq_abs]
  have hle : 2 * m * r + γ ≤ Real.sqrt (γ ^ 2 - 4 * m * k) := by
    rw [hs]
    exact le_abs_self _
  have hneg : -dampedSlowRate m γ k = (Real.sqrt (γ ^ 2 - 4 * m * k) - γ) / (2 * m) := by
    unfold dampedSlowRate
    ring
  rw [hneg, le_div_iff₀ (by positivity)]
  linarith

/-- For `γ² ≥ 4mk` the slowest mode `exp(-σt)` solves `m x'' + γ x' + k x = 0`. -/
theorem damped_slow_mode_solution {m γ k : ℝ} (hm : 0 < m) (hReal : 4 * m * k ≤ γ ^ 2)
    (t : ℝ) :
    m * deriv (deriv (fun s => Real.exp (-dampedSlowRate m γ k * s))) t
      + γ * deriv (fun s => Real.exp (-dampedSlowRate m γ k * s)) t
      + k * Real.exp (-dampedSlowRate m γ k * t) = 0 := by
  have hroot := slowRate_root hm hReal
  have hd : ∀ s, HasDerivAt (fun s => Real.exp (-dampedSlowRate m γ k * s))
      (Real.exp (-dampedSlowRate m γ k * s) * -dampedSlowRate m γ k) s := fun s =>
    ((hasDerivAt_id' s).const_mul (-dampedSlowRate m γ k)).exp.congr_deriv (by ring)
  have hdf : deriv (fun s => Real.exp (-dampedSlowRate m γ k * s))
      = fun s => Real.exp (-dampedSlowRate m γ k * s) * -dampedSlowRate m γ k :=
    funext fun s => (hd s).deriv
  rw [(hd t).deriv, hdf, ((hd t).mul_const (-dampedSlowRate m γ k)).deriv]
  linear_combination Real.exp (-dampedSlowRate m γ k * t) * hroot

/-- At critical damping the secular mode `t exp(-σt)` also solves the equation. -/
theorem damped_critical_secular_mode {m γ k : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ)
    (hCrit : γ ^ 2 = 4 * m * k) (t : ℝ) :
    m * deriv (deriv (fun s => s * Real.exp (-dampedSlowRate m γ k * s))) t
      + γ * deriv (fun s => s * Real.exp (-dampedSlowRate m γ k * s)) t
      + k * (t * Real.exp (-dampedSlowRate m γ k * t)) = 0 := by
  have hroot := slowRate_root hm hCrit.symm.le
  have hdouble : 2 * m * dampedSlowRate m γ k = γ := by
    have hc : γ / (2 * m) * (2 * m) = γ := div_mul_cancel₀ γ (by positivity)
    rw [(damped_slowRate_critical hm hγ hCrit).1]
    linear_combination hc
  have hd : ∀ s, HasDerivAt (fun s => Real.exp (-dampedSlowRate m γ k * s))
      (Real.exp (-dampedSlowRate m γ k * s) * -dampedSlowRate m γ k) s := fun s =>
    ((hasDerivAt_id' s).const_mul (-dampedSlowRate m γ k)).exp.congr_deriv (by ring)
  have hf : ∀ s, HasDerivAt (fun s => s * Real.exp (-dampedSlowRate m γ k * s))
      (1 * Real.exp (-dampedSlowRate m γ k * s)
        + s * (Real.exp (-dampedSlowRate m γ k * s) * -dampedSlowRate m γ k)) s :=
    fun s => (hasDerivAt_id' s).mul (hd s)
  have hdf : deriv (fun s => s * Real.exp (-dampedSlowRate m γ k * s))
      = fun s => 1 * Real.exp (-dampedSlowRate m γ k * s)
        + s * (Real.exp (-dampedSlowRate m γ k * s) * -dampedSlowRate m γ k) :=
    funext fun s => (hf s).deriv
  have hf2 : HasDerivAt (fun s => 1 * Real.exp (-dampedSlowRate m γ k * s)
        + s * (Real.exp (-dampedSlowRate m γ k * s) * -dampedSlowRate m γ k))
      (1 * (Real.exp (-dampedSlowRate m γ k * t) * -dampedSlowRate m γ k)
        + (1 * (Real.exp (-dampedSlowRate m γ k * t) * -dampedSlowRate m γ k)
          + t * (Real.exp (-dampedSlowRate m γ k * t) * -dampedSlowRate m γ k
            * -dampedSlowRate m γ k))) t :=
    (((hd t).const_mul 1).fun_add
      ((hasDerivAt_id' t).mul ((hd t).mul_const (-dampedSlowRate m γ k)))).congr_deriv
      (by ring)
  rw [(hf t).deriv, hdf, hf2.deriv]
  linear_combination (t * Real.exp (-dampedSlowRate m γ k * t)) * hroot
    - Real.exp (-dampedSlowRate m γ k * t) * hdouble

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
  have hσ : dampedSlowRate m γ k = γ / (2 * m) := damped_slowRate_underdamped hUnder
  have hc : γ / (2 * m) * (2 * m) = γ := div_mul_cancel₀ γ (by positivity)
  have hb2 : dampedFreq m γ k ^ 2 * (2 * m) ^ 2 = 4 * m * k - γ ^ 2 := by
    unfold dampedFreq
    rw [div_pow, Real.sq_sqrt (by linarith), div_mul_cancel₀ _ (by positivity)]
  have h1 : 2 * m * (-dampedSlowRate m γ k) + γ = 0 := by
    rw [hσ]
    linear_combination (-1 : ℝ) * hc
  have h2key : (4 * m) * (m * ((-dampedSlowRate m γ k) ^ 2 - dampedFreq m γ k ^ 2)
      + γ * (-dampedSlowRate m γ k) + k) = 0 := by
    rw [hσ]
    linear_combination (-1 : ℝ) * hb2 + (γ / (2 * m) * (2 * m) - γ) * hc
  have h2 := (mul_eq_zero.mp h2key).resolve_left (by positivity : (4 : ℝ) * m ≠ 0)
  constructor
  · intro t
    have hx := hasDerivAt_osc (-dampedSlowRate m γ k) (dampedFreq m γ k) A B
    have hdf : deriv (fun s => Real.exp (-dampedSlowRate m γ k * s)
          * (A * Real.cos (dampedFreq m γ k * s) + B * Real.sin (dampedFreq m γ k * s)))
        = fun s => Real.exp (-dampedSlowRate m γ k * s)
          * ((-dampedSlowRate m γ k * A + dampedFreq m γ k * B) * Real.cos (dampedFreq m γ k * s)
            + (-dampedSlowRate m γ k * B - dampedFreq m γ k * A)
              * Real.sin (dampedFreq m γ k * s)) :=
      funext fun s => (hx s).deriv
    rw [(hx t).deriv, hdf, (hasDerivAt_osc _ _ _ _ t).deriv]
    linear_combination (Real.exp (-dampedSlowRate m γ k * t)
        * (A * Real.cos (dampedFreq m γ k * t) + B * Real.sin (dampedFreq m γ k * t))) * h2
      + (Real.exp (-dampedSlowRate m γ k * t)
        * (dampedFreq m γ k * B * Real.cos (dampedFreq m γ k * t)
          - dampedFreq m γ k * A * Real.sin (dampedFreq m γ k * t))) * h1
  · intro t
    rw [abs_mul, Real.abs_exp, mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc |A * Real.cos (dampedFreq m γ k * t) + B * Real.sin (dampedFreq m γ k * t)|
        ≤ |A * Real.cos (dampedFreq m γ k * t)| + |B * Real.sin (dampedFreq m γ k * t)| :=
          abs_add_le _ _
      _ = |A| * |Real.cos (dampedFreq m γ k * t)| + |B| * |Real.sin (dampedFreq m γ k * t)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |A| * 1 + |B| * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
      _ = |A| + |B| := by ring

/-- Optimality of critical damping: the slowest rate never exceeds the undamped frequency
`√(k/m)`, and equals it exactly at critical damping `γ = 2√(mk)`. -/
theorem damped_slowRate_le_critical {m γ k : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 ≤ γ) :
    dampedSlowRate m γ k ≤ Real.sqrt (k / m) ∧
      (dampedSlowRate m γ k = Real.sqrt (k / m) ↔ γ = 2 * Real.sqrt (m * k)) := by
  have hω0 : 0 ≤ Real.sqrt (k / m) := Real.sqrt_nonneg _
  have hω0sq : Real.sqrt (k / m) ^ 2 = k / m := Real.sq_sqrt (by positivity)
  have hcrit : γ = 2 * Real.sqrt (m * k) ↔ γ ^ 2 = 4 * m * k := by
    constructor
    · intro h
      rw [h, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    · intro h
      have hsq : (2 * Real.sqrt (m * k)) ^ 2 = γ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), h]
        ring
      exact ((pow_left_inj₀ (by positivity) hγ two_ne_zero).mp hsq).symm
  rcases lt_trichotomy (γ ^ 2) (4 * m * k) with hlt | heq | hgt
  · have hσ := damped_slowRate_underdamped hlt
    have hsq : dampedSlowRate m γ k ^ 2 < Real.sqrt (k / m) ^ 2 := by
      rw [hσ, hω0sq, div_pow, div_lt_div_iff₀ (by positivity) hm]
      nlinarith
    have hlt' : dampedSlowRate m γ k < Real.sqrt (k / m) := lt_of_pow_lt_pow_left₀ 2 hω0 hsq
    exact ⟨hlt'.le, fun h => absurd h hlt'.ne, fun h => absurd (hcrit.mp h) hlt.ne⟩
  · have h := damped_slowRate_critical hm hγ heq
    exact ⟨h.2.le, fun _ => hcrit.mpr heq, fun _ => h.2⟩
  · obtain ⟨hpos, -⟩ := damped_slowRate_overdamped hm hk hγ hgt
    have hs2 : Real.sqrt (γ ^ 2 - 4 * m * k) ^ 2 = γ ^ 2 - 4 * m * k :=
      Real.sq_sqrt (by linarith)
    have hs0 : 0 < Real.sqrt (γ ^ 2 - 4 * m * k) := Real.sqrt_pos.mpr (by linarith)
    have hprod : dampedSlowRate m γ k * ((γ + Real.sqrt (γ ^ 2 - 4 * m * k)) / (2 * m))
        = Real.sqrt (k / m) ^ 2 := by
      unfold dampedSlowRate
      rw [hω0sq, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (-m) * hs2
    have hlt2 : dampedSlowRate m γ k < (γ + Real.sqrt (γ ^ 2 - 4 * m * k)) / (2 * m) := by
      unfold dampedSlowRate
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have hsq : dampedSlowRate m γ k ^ 2 < Real.sqrt (k / m) ^ 2 := by
      rw [← hprod, sq (dampedSlowRate m γ k)]
      exact mul_lt_mul_of_pos_left hlt2 hpos
    have hlt' := lt_of_pow_lt_pow_left₀ 2 hω0 hsq
    exact ⟨hlt'.le, fun h => absurd h hlt'.ne, fun h => absurd (hcrit.mp h) hgt.ne'⟩

end Coelestis.ClassicalMechanics
