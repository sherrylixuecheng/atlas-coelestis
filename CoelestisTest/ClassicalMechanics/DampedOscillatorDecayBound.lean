import Coelestis.ClassicalMechanics.DampedOscillatorDecayBound

/-!
# Tests for the damped-oscillator decay bounds (CM-58.9–CM-58.12)

Concrete oscillators with `m = 1`: underdamped (`k = 1`, `γ = 1`), critical (`k = 1`, `γ = 2`)
and overdamped (`k = 3`, `γ = 4`, roots `−1` and `−3`). Known answers: the overdamped slowest
rate is `1`; the critical one is `1`. Non-vacuity: the explicit Physlib trajectory is a smooth
solution, so each bound applies to it.
-/

set_option autoImplicit false

namespace DOBoundTest

open Coelestis.ClassicalMechanics

private noncomputable def overOsc : _root_.ClassicalMechanics.DampedHarmonicOscillator where
  m := 1
  k := 3
  m_pos := one_pos
  k_pos := by norm_num
  γ := 4
  γ_nonneg := by norm_num

private noncomputable def critOsc : _root_.ClassicalMechanics.DampedHarmonicOscillator where
  m := 1
  k := 1
  m_pos := one_pos
  k_pos := one_pos
  γ := 2
  γ_nonneg := by norm_num

private noncomputable def underOsc : _root_.ClassicalMechanics.DampedHarmonicOscillator where
  m := 1
  k := 1
  m_pos := one_pos
  k_pos := one_pos
  γ := 1
  γ_nonneg := by norm_num

private lemma overOsc_overdamped : overOsc.IsOverdamped := by
  norm_num [_root_.ClassicalMechanics.DampedHarmonicOscillator.IsOverdamped,
    _root_.ClassicalMechanics.DampedHarmonicOscillator.discriminant, overOsc]

private lemma critOsc_critical : critOsc.IsCriticallyDamped := by
  norm_num [_root_.ClassicalMechanics.DampedHarmonicOscillator.IsCriticallyDamped,
    _root_.ClassicalMechanics.DampedHarmonicOscillator.discriminant, critOsc]

private lemma underOsc_underdamped : underOsc.IsUnderdamped := by
  norm_num [_root_.ClassicalMechanics.DampedHarmonicOscillator.IsUnderdamped,
    _root_.ClassicalMechanics.DampedHarmonicOscillator.discriminant, underOsc]

/-- Known answer: for `x'' + 4x' + 3x = 0` the slowest rate is `(4 − √4)/2 = 1`. -/
example : dampedSlowRate 1 4 3 = 1 := by
  have h : Real.sqrt (4 ^ 2 - 4 * 1 * 3) = 2 := by
    rw [show (4 : ℝ) ^ 2 - 4 * 1 * 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold dampedSlowRate
  rw [h]
  norm_num

/-- Non-vacuity (overdamped): the explicit trajectory obeys the bound for `τ ≥ 0`. -/
example (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) (τ : ℝ)
    (hτ : 0 ≤ τ) :
    ‖overOsc.trajectory IC ⟨τ⟩‖ ≤
      (‖overOsc.trajectory IC 0‖ +
        ‖Time.deriv (overOsc.trajectory IC) 0 + overOsc.decayRate • overOsc.trajectory IC 0‖ /
          overOsc.angularFrequency) *
        Real.exp (-dampedSlowRate overOsc.m overOsc.γ overOsc.k * τ) :=
  damped_solution_norm_le_overdamped overOsc overOsc_overdamped _
    (overOsc.trajectory_contDiff IC) (overOsc.trajectory_equationOfMotion IC) hτ

/-- Non-vacuity (critical): the explicit trajectory obeys the bound for all `τ`. -/
example (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) (τ : ℝ) :
    ‖critOsc.trajectory IC ⟨τ⟩‖ ≤
      (‖critOsc.trajectory IC 0‖ +
        |τ| * ‖Time.deriv (critOsc.trajectory IC) 0 +
          critOsc.decayRate • critOsc.trajectory IC 0‖) *
        Real.exp (-dampedSlowRate critOsc.m critOsc.γ critOsc.k * τ) :=
  damped_solution_norm_le_critical critOsc critOsc_critical _
    (critOsc.trajectory_contDiff IC) (critOsc.trajectory_equationOfMotion IC) τ

/-- Non-vacuity (underdamped). -/
example (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) (τ : ℝ) :
    ‖underOsc.trajectory IC ⟨τ⟩‖ ≤
      (‖underOsc.trajectory IC 0‖ +
        ‖Time.deriv (underOsc.trajectory IC) 0 +
          underOsc.decayRate • underOsc.trajectory IC 0‖ / underOsc.angularFrequency) *
        Real.exp (-dampedSlowRate underOsc.m underOsc.γ underOsc.k * τ) :=
  damped_solution_norm_le_underdamped underOsc underOsc_underdamped _
    (underOsc.trajectory_contDiff IC) (underOsc.trajectory_equationOfMotion IC) τ

/-- Non-vacuity of the regime-free bound. -/
example (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 ≤ τ →
      ‖overOsc.trajectory IC ⟨τ⟩‖ ≤
        C * (1 + τ) * Real.exp (-dampedSlowRate overOsc.m overOsc.γ overOsc.k * τ) :=
  damped_solution_decay_bound overOsc _ (overOsc.trajectory_contDiff IC)
    (overOsc.trajectory_equationOfMotion IC)

end DOBoundTest
