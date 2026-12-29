import CoelestisStatements.ClassicalMechanics.DampedOscillatorDecayRate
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

/-- **Underdamped decay bound.** Every smooth solution satisfies, for all real `τ`,
`‖x(τ)‖ ≤ (‖x₀‖ + ‖v₀ + β x₀‖/ω_d) e^{−σ τ}` with `σ = γ/(2m)`. -/
theorem damped_solution_norm_le_underdamped
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hS : S.IsUnderdamped)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (hEOM : S.EquationOfMotion x) (τ : ℝ) :
    ‖x ⟨τ⟩‖ ≤ (‖x 0‖ + ‖∂ₜ x 0 + S.decayRate • x 0‖ / S.angularFrequency) *
      Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := by
  sorry

/-- **Critical decay bound.** At critical damping every smooth solution satisfies, for all real
`τ`, `‖x(τ)‖ ≤ (‖x₀‖ + |τ| ‖v₀ + β x₀‖) e^{−σ τ}` with `σ = γ/(2m) = √(k/m)`. -/
theorem damped_solution_norm_le_critical
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hS : S.IsCriticallyDamped)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (hEOM : S.EquationOfMotion x) (τ : ℝ) :
    ‖x ⟨τ⟩‖ ≤ (‖x 0‖ + |τ| * ‖∂ₜ x 0 + S.decayRate • x 0‖) *
      Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := by
  sorry

/-- **Overdamped decay bound.** Above critical damping every smooth solution satisfies, for
`τ ≥ 0`, `‖x(τ)‖ ≤ (‖x₀‖ + ‖v₀ + β x₀‖/Ω) e^{−σ τ}` with `σ = β − Ω` the slowest rate. -/
theorem damped_solution_norm_le_overdamped
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hS : S.IsOverdamped)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (hEOM : S.EquationOfMotion x) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖x ⟨τ⟩‖ ≤ (‖x 0‖ + ‖∂ₜ x 0 + S.decayRate • x 0‖ / S.angularFrequency) *
      Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := by
  sorry

/-- **Decay at the slowest-mode rate, all regimes.** Every smooth solution of
`m ẍ + γ ẋ + k x = 0` obeys `‖x(τ)‖ ≤ C (1 + τ) e^{−σ τ}` for all `τ ≥ 0`, with
`σ = dampedSlowRate m γ k` and a constant `C ≥ 0` depending on the initial data. -/
theorem damped_solution_decay_bound
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (hEOM : S.EquationOfMotion x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 ≤ τ →
      ‖x ⟨τ⟩‖ ≤ C * (1 + τ) * Real.exp (-dampedSlowRate S.m S.γ S.k * τ) := by
  sorry

end Coelestis.ClassicalMechanics
