import Coelestis.ClassicalMechanics.DampedOscillatorDecayRate
import CoelestisShared.Physlib.Mechanics

/-!
# Every damped-oscillator solution decays at the slowest-mode rate (CM-58 extension)

**Theory.** For the damped oscillator `m ẍ + γ ẋ + k x = 0` with `m, k > 0`, `γ ≥ 0`, every
solution is a combination of the characteristic modes, so it decays at least as fast as the
slowest mode `σ = (γ − √(γ² − 4mk))/(2m)` (CM-58's `dampedSlowRate`, which is `γ/(2m)` below
critical damping), up to a secular factor `1 + t` at critical damping.

**Setting and assumptions.** Physlib's `ClassicalMechanics.DampedHarmonicOscillator` (positive
`m`, `k`, nonnegative `γ` are fields of the structure); solutions are `C^∞` curves
`x : Time → EuclideanSpace ℝ (Fin 1)` satisfying `S.EquationOfMotion x`; the damping regime is an
explicit hypothesis (`S.IsUnderdamped`, `S.IsCriticallyDamped`, `S.IsOverdamped`). Bounds are in
terms of the initial position `x 0`, initial velocity `∂ₜ x 0`, Physlib's `decayRate = γ/(2m)` and
`angularFrequency` (the damped frequency, resp. the hyperbolic split rate).

**Version.** Explicit decay bounds for every smooth solution, with constants given by the initial
data: underdamped for all real times, critical for all real times with factor `|t|`, overdamped for
`t ≥ 0`; and a regime-free statement `‖x(t)‖ ≤ C (1 + t) e^{−σ t}` for `t ≥ 0`.

**Proof sketch.** Physlib's uniqueness theorem (`trajectories_unique`, CM-18.6) identifies a smooth
solution with the explicit trajectory with the same initial data; Physlib's regime formulas
(CM-18.8–CM-18.10) write it as `e^{−βt}` times a trigonometric, linear or hyperbolic base with
`β = γ/(2m)`. Below or at critical damping `σ = β`; above it `σ = β − Ω` with `Ω` the split rate,
and `|cosh Ωt|, |sinh Ωt| ≤ e^{Ωt}` for `t ≥ 0`. The triangle inequality finishes.

**Not covered.** Sharpness of the rate for generic initial data (the slow mode attains it,
CM-58.5); energy-decay rates; driven oscillators (CM-40).

Catalogue id: CM-58 (proposed CM-58.9–CM-58.12). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Time ContDiff

private lemma norm_smul_add_smul_le' (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 1)) :
    ‖a • u + b • v‖ ≤ |a| * ‖u‖ + |b| * ‖v‖ := by
  calc ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
    _ = |a| * ‖u‖ + |b| * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma abs_cosh_le_exp_of_nonneg {y : ℝ} (hy : 0 ≤ y) : |Real.cosh y| ≤ Real.exp y := by
  have h1 : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_pos (Real.cosh_pos y), Real.cosh_eq]
  linarith

private lemma abs_sinh_le_exp_of_nonneg {y : ℝ} (hy : 0 ≤ y) : |Real.sinh y| ≤ Real.exp y := by
  have h1 : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
  have h2 : 0 < Real.exp (-y) := Real.exp_pos _
  have h3 : 0 < Real.exp y := Real.exp_pos _
  rw [Real.sinh_eq, abs_le]
  constructor <;> linarith

/-- A smooth solution is the explicit trajectory with its own initial data, pointwise. -/
private lemma solution_apply_eq_trajectory
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (hEOM : S.EquationOfMotion x) (τ : ℝ) :
    x ⟨τ⟩ = S.trajectory ⟨x 0, ∂ₜ x 0⟩ ⟨τ⟩ :=
  congrFun (S.trajectories_unique ⟨x 0, ∂ₜ x 0⟩ x hx hEOM rfl rfl) ⟨τ⟩

private lemma gamma_sq_lt_of_underdamped
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hS : S.IsUnderdamped) :
    S.γ ^ 2 < 4 * S.m * S.k := by
  have h : S.discriminant < 0 := hS
  rw [_root_.ClassicalMechanics.DampedHarmonicOscillator.discriminant] at h
  linarith

private lemma gamma_sq_eq_of_criticallyDamped
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hS : S.IsCriticallyDamped) :
    S.γ ^ 2 = 4 * S.m * S.k := by
  have h : S.discriminant = 0 := hS
  rw [_root_.ClassicalMechanics.DampedHarmonicOscillator.discriminant] at h
  linarith

/-- Above critical damping the slowest rate is `β − Ω` (decay rate minus split rate). -/
private lemma dampedSlowRate_eq_of_overdamped
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hS : S.IsOverdamped) :
    dampedSlowRate S.m S.γ S.k = S.decayRate - S.angularFrequency := by
  rw [S.angularFrequency_eq_overdamped hS,
    _root_.ClassicalMechanics.DampedHarmonicOscillator.decayRate,
    _root_.ClassicalMechanics.DampedHarmonicOscillator.discriminant]
  unfold dampedSlowRate
  ring

/-- **Underdamped decay bound.** Every smooth solution satisfies, for all real `τ`,
`‖x(τ)‖ ≤ (‖x₀‖ + ‖v₀ + β x₀‖/ω_d) e^{−σ τ}` with `σ = γ/(2m)`. -/
theorem damped_solution_norm_le_underdamped
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hS : S.IsUnderdamped)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (hEOM : S.EquationOfMotion x) (τ : ℝ) :
    ‖x ⟨τ⟩‖ ≤ (‖x 0‖ + ‖∂ₜ x 0 + S.decayRate • x 0‖ / S.angularFrequency) *
      Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := by
  have hσ : dampedSlowRate S.m S.γ S.k = S.decayRate :=
    damped_slowRate_underdamped (gamma_sq_lt_of_underdamped S hS)
  have hΩ := S.angularFrequency_pos_of_underdamped hS
  set w := ∂ₜ x 0 + S.decayRate • x 0 with hw
  have htraj : x ⟨τ⟩ = Real.exp (-S.decayRate * τ) •
      (Real.cos (S.angularFrequency * τ) • x 0 +
        (Real.sin (S.angularFrequency * τ) / S.angularFrequency) • w) := by
    rw [solution_apply_eq_trajectory S x hx hEOM τ, S.trajectory_eq_of_underdamped _ hS]
    rfl
  rw [htraj, hσ, norm_smul, Real.norm_eq_abs, Real.abs_exp]
  have hb := norm_smul_add_smul_le' (Real.cos (S.angularFrequency * τ))
    (Real.sin (S.angularFrequency * τ) / S.angularFrequency) (x 0) w
  rw [abs_div, abs_of_pos hΩ] at hb
  have hc : |Real.cos (S.angularFrequency * τ)| * ‖x 0‖ ≤ ‖x 0‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hs : |Real.sin (S.angularFrequency * τ)| / S.angularFrequency * ‖w‖ ≤
      ‖w‖ / S.angularFrequency := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)) hΩ.le
  have hE := Real.exp_pos (-S.decayRate * τ)
  calc Real.exp (-S.decayRate * τ) * ‖Real.cos (S.angularFrequency * τ) • x 0 +
        (Real.sin (S.angularFrequency * τ) / S.angularFrequency) • w‖
      ≤ Real.exp (-S.decayRate * τ) * (‖x 0‖ + ‖w‖ / S.angularFrequency) :=
        mul_le_mul_of_nonneg_left (hb.trans (add_le_add hc hs)) hE.le
    _ = (‖x 0‖ + ‖w‖ / S.angularFrequency) * Real.exp (-S.decayRate * τ) := mul_comm _ _

/-- **Critical decay bound.** At critical damping every smooth solution satisfies, for all real
`τ`, `‖x(τ)‖ ≤ (‖x₀‖ + |τ| ‖v₀ + β x₀‖) e^{−σ τ}` with `σ = γ/(2m) = √(k/m)`. -/
theorem damped_solution_norm_le_critical
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hS : S.IsCriticallyDamped)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (hEOM : S.EquationOfMotion x) (τ : ℝ) :
    ‖x ⟨τ⟩‖ ≤ (‖x 0‖ + |τ| * ‖∂ₜ x 0 + S.decayRate • x 0‖) *
      Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := by
  have hσ : dampedSlowRate S.m S.γ S.k = S.decayRate :=
    (damped_slowRate_critical S.m_pos S.γ_nonneg (gamma_sq_eq_of_criticallyDamped S hS)).1
  set w := ∂ₜ x 0 + S.decayRate • x 0 with hw
  have htraj : x ⟨τ⟩ = Real.exp (-S.decayRate * τ) • (x 0 + τ • w) := by
    rw [solution_apply_eq_trajectory S x hx hEOM τ, S.trajectory_eq_of_criticallyDamped _ hS]
    rfl
  rw [htraj, hσ, norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc ‖x 0 + τ • w‖ ≤ ‖x 0‖ + ‖τ • w‖ := norm_add_le _ _
    _ = ‖x 0‖ + |τ| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]

/-- **Overdamped decay bound.** Above critical damping every smooth solution satisfies, for
`τ ≥ 0`, `‖x(τ)‖ ≤ (‖x₀‖ + ‖v₀ + β x₀‖/Ω) e^{−σ τ}` with `σ = β − Ω` the slowest rate. -/
theorem damped_solution_norm_le_overdamped
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hS : S.IsOverdamped)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (hEOM : S.EquationOfMotion x) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖x ⟨τ⟩‖ ≤ (‖x 0‖ + ‖∂ₜ x 0 + S.decayRate • x 0‖ / S.angularFrequency) *
      Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := by
  have hσ := dampedSlowRate_eq_of_overdamped S hS
  have hΩ := S.angularFrequency_pos_of_overdamped hS
  set w := ∂ₜ x 0 + S.decayRate • x 0 with hw
  have htraj : x ⟨τ⟩ = Real.exp (-S.decayRate * τ) •
      (Real.cosh (S.angularFrequency * τ) • x 0 +
        (Real.sinh (S.angularFrequency * τ) / S.angularFrequency) • w) := by
    rw [solution_apply_eq_trajectory S x hx hEOM τ, S.trajectory_eq_of_overdamped _ hS]
    rfl
  have hy : 0 ≤ S.angularFrequency * τ := mul_nonneg hΩ.le hτ
  have hb := norm_smul_add_smul_le' (Real.cosh (S.angularFrequency * τ))
    (Real.sinh (S.angularFrequency * τ) / S.angularFrequency) (x 0) w
  rw [abs_div, abs_of_pos hΩ] at hb
  have hc : |Real.cosh (S.angularFrequency * τ)| * ‖x 0‖ ≤
      Real.exp (S.angularFrequency * τ) * ‖x 0‖ :=
    mul_le_mul_of_nonneg_right (abs_cosh_le_exp_of_nonneg hy) (norm_nonneg _)
  have hs : |Real.sinh (S.angularFrequency * τ)| / S.angularFrequency * ‖w‖ ≤
      Real.exp (S.angularFrequency * τ) / S.angularFrequency * ‖w‖ :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_sinh_le_exp_of_nonneg hy) hΩ.le) (norm_nonneg _)
  have hexp : Real.exp (-(S.decayRate - S.angularFrequency) * τ) =
      Real.exp (-S.decayRate * τ) * Real.exp (S.angularFrequency * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [htraj, hσ, norm_smul, Real.norm_eq_abs, Real.abs_exp, hexp]
  have hE := Real.exp_pos (-S.decayRate * τ)
  calc Real.exp (-S.decayRate * τ) * ‖Real.cosh (S.angularFrequency * τ) • x 0 +
        (Real.sinh (S.angularFrequency * τ) / S.angularFrequency) • w‖
      ≤ Real.exp (-S.decayRate * τ) * (Real.exp (S.angularFrequency * τ) * ‖x 0‖ +
          Real.exp (S.angularFrequency * τ) / S.angularFrequency * ‖w‖) :=
        mul_le_mul_of_nonneg_left (hb.trans (add_le_add hc hs)) hE.le
    _ = (‖x 0‖ + ‖w‖ / S.angularFrequency) *
          (Real.exp (-S.decayRate * τ) * Real.exp (S.angularFrequency * τ)) := by
        ring

/-- **Decay at the slowest-mode rate, all regimes.** Every smooth solution of
`m ẍ + γ ẋ + k x = 0` obeys `‖x(τ)‖ ≤ C (1 + τ) e^{−σ τ}` for all `τ ≥ 0`, with
`σ = dampedSlowRate m γ k` and a constant `C ≥ 0` depending on the initial data. -/
theorem damped_solution_decay_bound
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (hEOM : S.EquationOfMotion x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 ≤ τ →
      ‖x ⟨τ⟩‖ ≤ C * (1 + τ) * Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := by
  set w := ∂ₜ x 0 + S.decayRate • x 0 with hw
  rcases S.isUnderdamped_or_isCriticallyDamped_or_isOverdamped with hS | hS | hS
  · have hΩ := S.angularFrequency_pos_of_underdamped hS
    have hC : 0 ≤ ‖x 0‖ + ‖w‖ / S.angularFrequency :=
      add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hΩ.le)
    refine ⟨_, hC, fun τ hτ => ?_⟩
    have h := damped_solution_norm_le_underdamped S hS x hx hEOM τ
    have hE := Real.exp_pos (-dampedSlowRate S.m S.γ S.k * τ)
    calc ‖x ⟨τ⟩‖ ≤ (‖x 0‖ + ‖w‖ / S.angularFrequency) *
          Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := h
      _ ≤ (‖x 0‖ + ‖w‖ / S.angularFrequency) * (1 + τ) *
          Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := by
        apply mul_le_mul_of_nonneg_right _ hE.le
        nlinarith
  · refine ⟨‖x 0‖ + ‖w‖, add_nonneg (norm_nonneg _) (norm_nonneg _), fun τ hτ => ?_⟩
    have h := damped_solution_norm_le_critical S hS x hx hEOM τ
    rw [abs_of_nonneg hτ] at h
    have hE := Real.exp_pos (-dampedSlowRate S.m S.γ S.k * τ)
    have h0 := norm_nonneg (x 0)
    have h1 := norm_nonneg w
    calc ‖x ⟨τ⟩‖ ≤ (‖x 0‖ + τ * ‖w‖) * Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := h
      _ ≤ (‖x 0‖ + ‖w‖) * (1 + τ) * Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := by
        apply mul_le_mul_of_nonneg_right _ hE.le
        nlinarith
  · have hΩ := S.angularFrequency_pos_of_overdamped hS
    have hC : 0 ≤ ‖x 0‖ + ‖w‖ / S.angularFrequency :=
      add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hΩ.le)
    refine ⟨_, hC, fun τ hτ => ?_⟩
    have h := damped_solution_norm_le_overdamped S hS x hx hEOM hτ
    have hE := Real.exp_pos (-dampedSlowRate S.m S.γ S.k * τ)
    calc ‖x ⟨τ⟩‖ ≤ (‖x 0‖ + ‖w‖ / S.angularFrequency) *
          Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := h
      _ ≤ (‖x 0‖ + ‖w‖ / S.angularFrequency) * (1 + τ) *
          Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := by
        apply mul_le_mul_of_nonneg_right _ hE.le
        nlinarith

end Coelestis.ClassicalMechanics
