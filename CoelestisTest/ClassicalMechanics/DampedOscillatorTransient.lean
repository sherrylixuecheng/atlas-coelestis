import Coelestis.ClassicalMechanics.DampedOscillatorTransient

/-!
# Tests for the damped-oscillator transient and undamped limit

Two concrete oscillators with `m = k = 1`: a critically damped one (`γ = 2`) satisfying the
positive-damping hypothesis, and an undamped one (`γ = 0`) satisfying `IsUndamped`. Known
answers: the decay rate `γ/(2m)` is `1`, the discriminant `γ² − 4mk` is `0`, and the undamped
natural frequency `√(k/m)` is `1`.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.Test

open Filter Topology

/-- `m = k = 1`, `γ = 2`: critically damped. -/
private noncomputable def critOsc : _root_.ClassicalMechanics.DampedHarmonicOscillator where
  m := 1
  k := 1
  m_pos := one_pos
  k_pos := one_pos
  γ := 2
  γ_nonneg := by norm_num

/-- `m = k = 1`, `γ = 0`: undamped. -/
private noncomputable def freeOsc : _root_.ClassicalMechanics.DampedHarmonicOscillator where
  m := 1
  k := 1
  m_pos := one_pos
  k_pos := one_pos
  γ := 0
  γ_nonneg := le_rfl

private lemma critOsc_gamma_pos : 0 < critOsc.γ := by
  norm_num [critOsc]

private lemma freeOsc_undamped : freeOsc.IsUndamped := by
  simp [_root_.ClassicalMechanics.DampedHarmonicOscillator.IsUndamped, freeOsc]

/-- Known answer: decay rate `γ/(2m) = 2/2 = 1`. -/
example : critOsc.decayRate = 1 := by
  norm_num [_root_.ClassicalMechanics.DampedHarmonicOscillator.decayRate, critOsc]

/-- Known answer: `γ² − 4mk = 4 − 4 = 0`, the critically damped regime. -/
example : critOsc.IsCriticallyDamped := by
  norm_num [_root_.ClassicalMechanics.DampedHarmonicOscillator.IsCriticallyDamped,
    _root_.ClassicalMechanics.DampedHarmonicOscillator.discriminant, critOsc]

/-- Known answer: the undamped natural frequency `√(k/m)` is `1`. -/
example : freeOsc.ω = 1 := by
  norm_num [_root_.ClassicalMechanics.HarmonicOscillator.ω, freeOsc]

/-- Non-vacuity of the decay hypotheses: the critically damped explicit trajectory decays. -/
example (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) :
    Tendsto (fun τ : ℝ => critOsc.trajectory IC ⟨τ⟩) atTop (𝓝 0) :=
  damped_trajectory_tendsto_zero critOsc critOsc_gamma_pos IC

/-- Non-vacuity of the solution hypotheses: the explicit trajectory is a smooth solution, so the
position and velocity statements apply to it. -/
example (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) :
    Tendsto (fun τ : ℝ => Time.deriv (critOsc.trajectory IC) ⟨τ⟩) atTop (𝓝 0) :=
  damped_oscillator_velocity_tendsto_zero critOsc critOsc_gamma_pos _
    (critOsc.trajectory_contDiff IC) (critOsc.trajectory_equationOfMotion IC)

/-- Non-vacuity of the undamped limit. -/
example (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) :
    freeOsc.trajectory IC =
      _root_.ClassicalMechanics.HarmonicOscillator.InitialConditions.trajectory
        (freeOsc.toUndamped freeOsc_undamped) ⟨IC.x₀, IC.v₀⟩ :=
  damped_trajectory_eq_undamped freeOsc freeOsc_undamped IC

end Coelestis.ClassicalMechanics.Test

namespace DOTest
open Coelestis.ClassicalMechanics Filter Topology

/-- `m = 2`, `k = 9`, `γ = 3`: underdamped (discriminant 9 - 72 = -63), decay rate 3/4. -/
private noncomputable def underOsc : _root_.ClassicalMechanics.DampedHarmonicOscillator where
  m := 2
  k := 9
  m_pos := by norm_num
  k_pos := by norm_num
  γ := 3
  γ_nonneg := by norm_num

example : underOsc.decayRate = 3 / 4 ∧ underOsc.discriminant = -63 ∧ underOsc.IsUnderdamped := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [_root_.ClassicalMechanics.DampedHarmonicOscillator.decayRate,
      _root_.ClassicalMechanics.DampedHarmonicOscillator.discriminant,
      _root_.ClassicalMechanics.DampedHarmonicOscillator.IsUnderdamped, underOsc]

example (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) :
    Tendsto (fun τ : ℝ => underOsc.trajectory IC ⟨τ⟩) atTop (𝓝 0) :=
  damped_trajectory_tendsto_zero underOsc (by norm_num [underOsc]) IC

example (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) :
    Tendsto (fun τ : ℝ => Time.deriv (underOsc.trajectory IC) ⟨τ⟩) atTop (𝓝 0) :=
  damped_oscillator_velocity_tendsto_zero underOsc (by norm_num [underOsc]) _
    (underOsc.trajectory_contDiff IC) (underOsc.trajectory_equationOfMotion IC)

end DOTest
