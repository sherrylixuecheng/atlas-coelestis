import Physlib.ClassicalMechanics.DampedHarmonicOscillator.Solution
import Physlib.ClassicalMechanics.HarmonicOscillator.Solution.Basic

/-!
# Transient decay of the damped oscillator and its undamped limit (proof)

Physlib's `ClassicalMechanics.DampedHarmonicOscillator` is the one-dimensional oscillator
`m ẍ + γ ẋ + k x = 0` with `m, k > 0` and `γ ≥ 0`; position and velocity take values in
`EuclideanSpace ℝ (Fin 1)` and time is Physlib's `Time`. Physlib gives the explicit trajectory
in each damping regime (`trajectory_eq_of_underdamped`, `_criticallyDamped`, `_overdamped`)
and its uniqueness among smooth solutions (`trajectories_unique`). This file adds:

* **Transient decay.** If `γ > 0`, every smooth solution and its velocity tend to `0` as the
  time coordinate tends to `+∞`, in all three damping regimes.
* **Undamped limit.** If `γ = 0`, the explicit damped trajectory is the undamped trajectory
  `x₀ cos ωt + (v₀/ω) sin ωt` of Physlib's `HarmonicOscillator` (CM-16), with `ω = √(k/m)`,
  and so is every smooth solution of the damped equation.

Assumptions: those of the Physlib structure (`m > 0`, `k > 0`, `γ ≥ 0`); positivity of `γ`
is an explicit hypothesis of the decay results and `S.IsUndamped` (`γ = 0`) of the limit.
Solutions are `C^∞` curves `Time → EuclideanSpace ℝ (Fin 1)`; limits are taken along the
real time coordinate, `τ ↦ x ⟨τ⟩` as `τ → +∞`.

Proof sketch. A smooth solution equals the explicit trajectory with its own initial data.
That trajectory is `exp (-β t)` times a trigonometric, linear or hyperbolic base, with
`β = γ/(2m) > 0`. Each component tends to zero: `exp (-β t)` times a bounded function;
`t exp (-β t)` from `x exp (-x) → 0`; and `exp (-β t) cosh (Ω t)`, `exp (-β t) sinh (Ω t)`
are combinations of `exp (-(β ∓ Ω) t)` with `0 < Ω < β`. The velocity of a smooth solution
is again a smooth solution (differentiate the equation), so it decays too. At `γ = 0` the
decay rate is `0` and the underdamped frequency is `ω`, so the formulas coincide.

Not covered: decay rates or the critical damping optimality of the return to equilibrium,
driven oscillators (see CM-40), and the energy-based (Lyapunov) proof of decay.

Catalogue: Atlas extension of CM-18 (proposed CM-47).
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Filter Topology Time ContDiff

/-- `exp (-c τ) → 0` as `τ → +∞` for `c > 0`. -/
private lemma exp_neg_mul_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℝ => Real.exp (-c * τ)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

/-- `exp (-c τ) u τ → 0` for a bounded `u` and `c > 0`. -/
private lemma exp_mul_bounded_tendsto_zero {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ)
    (hu : ∀ τ, |u τ| ≤ 1) :
    Tendsto (fun τ : ℝ => Real.exp (-c * τ) * u τ) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun τ => ?_) (exp_neg_mul_tendsto_zero hc)
  simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hu τ)

/-- A combination `f τ • a + g τ • b` tends to `0` when both coefficients do. -/
private lemma smul_add_smul_tendsto_zero {f g : ℝ → ℝ} (a b : EuclideanSpace ℝ (Fin 1))
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun τ => f τ • a + g τ • b) atTop (𝓝 0) := by
  simpa using (hf.smul_const a).add (hg.smul_const b)

private lemma trajectory_tendsto_zero_of_underdamped
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hγ : 0 < S.γ)
    (hS : S.IsUnderdamped)
    (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) :
    Tendsto (fun τ : ℝ => S.trajectory IC ⟨τ⟩) atTop (𝓝 0) := by
  have hβ := S.decayRate_pos hγ
  have hcos := exp_mul_bounded_tendsto_zero hβ (fun τ => Real.cos (S.angularFrequency * τ))
    (fun τ => Real.abs_cos_le_one _)
  have hsin := (exp_mul_bounded_tendsto_zero hβ (fun τ => Real.sin (S.angularFrequency * τ))
    (fun τ => Real.abs_sin_le_one _)).div_const S.angularFrequency
  rw [zero_div] at hsin
  refine (smul_add_smul_tendsto_zero IC.x₀ (IC.v₀ + S.decayRate • IC.x₀) hcos hsin).congr
    (fun τ => ?_)
  rw [S.trajectory_eq_of_underdamped IC hS]
  simp only [_root_.ClassicalMechanics.DampedHarmonicOscillator.underdampedBase]
  module

private lemma trajectory_tendsto_zero_of_criticallyDamped
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hγ : 0 < S.γ)
    (hS : S.IsCriticallyDamped)
    (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) :
    Tendsto (fun τ : ℝ => S.trajectory IC ⟨τ⟩) atTop (𝓝 0) := by
  have hβ := S.decayRate_pos hγ
  have hexp := exp_neg_mul_tendsto_zero hβ
  have hlin : Tendsto (fun τ : ℝ => τ * Real.exp (-S.decayRate * τ)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hβ)).const_mul S.decayRate⁻¹
    rw [mul_zero] at h
    refine h.congr (fun τ => ?_)
    simp only [Function.comp_apply, id_eq, pow_one]
    rw [neg_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
  refine (smul_add_smul_tendsto_zero IC.x₀ (IC.v₀ + S.decayRate • IC.x₀) hexp hlin).congr
    (fun τ => ?_)
  rw [S.trajectory_eq_of_criticallyDamped IC hS]
  simp only [_root_.ClassicalMechanics.DampedHarmonicOscillator.criticallyDampedBase]
  module

private lemma trajectory_tendsto_zero_of_overdamped
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hγ : 0 < S.γ)
    (hS : S.IsOverdamped)
    (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) :
    Tendsto (fun τ : ℝ => S.trajectory IC ⟨τ⟩) atTop (𝓝 0) := by
  have hβ := S.decayRate_pos hγ
  have hΩ := S.angularFrequency_pos_of_overdamped hS
  have hΩsq := S.angularFrequency_sq_of_overdamped hS
  have hΩβ : S.angularFrequency < S.decayRate := by
    nlinarith [S.ω_pos, mul_pos S.ω_pos S.ω_pos]
  have hA := exp_neg_mul_tendsto_zero (sub_pos.mpr hΩβ)
  have hB := exp_neg_mul_tendsto_zero (add_pos hβ hΩ)
  have hcosh := (hA.add hB).div_const 2
  have hsinh := ((hA.sub hB).div_const 2).div_const S.angularFrequency
  rw [add_zero, zero_div] at hcosh
  rw [sub_zero, zero_div, zero_div] at hsinh
  refine (smul_add_smul_tendsto_zero IC.x₀ (IC.v₀ + S.decayRate • IC.x₀) hcosh hsinh).congr
    (fun τ => ?_)
  have e1 : Real.exp (-(S.decayRate - S.angularFrequency) * τ) =
      Real.exp (-S.decayRate * τ) * Real.exp (S.angularFrequency * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (-(S.decayRate + S.angularFrequency) * τ) =
      Real.exp (-S.decayRate * τ) * Real.exp (-(S.angularFrequency * τ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [S.trajectory_eq_of_overdamped IC hS]
  simp only [_root_.ClassicalMechanics.DampedHarmonicOscillator.overdampedBase]
  rw [e1, e2, Real.cosh_eq, Real.sinh_eq]
  module

/-- For positive damping, the explicit damped-oscillator trajectory tends to `0` as time tends
to `+∞`, whatever the initial data and the damping regime. -/
theorem damped_trajectory_tendsto_zero
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hγ : 0 < S.γ)
    (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) :
    Tendsto (fun τ : ℝ => S.trajectory IC ⟨τ⟩) atTop (𝓝 0) := by
  rcases S.isUnderdamped_or_isCriticallyDamped_or_isOverdamped with hS | hS | hS
  · exact trajectory_tendsto_zero_of_underdamped S hγ hS IC
  · exact trajectory_tendsto_zero_of_criticallyDamped S hγ hS IC
  · exact trajectory_tendsto_zero_of_overdamped S hγ hS IC

/-- For positive damping, every smooth solution of `m ẍ + γ ẋ + k x = 0` tends to `0` as time
tends to `+∞`. -/
theorem damped_oscillator_position_tendsto_zero
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hγ : 0 < S.γ)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (hEOM : S.EquationOfMotion x) :
    Tendsto (fun τ : ℝ => x ⟨τ⟩) atTop (𝓝 0) := by
  rw [S.trajectories_unique ⟨x 0, ∂ₜ x 0⟩ x hx hEOM rfl rfl]
  exact damped_trajectory_tendsto_zero S hγ _

/-- For positive damping, the velocity of every smooth solution of `m ẍ + γ ẋ + k x = 0` tends
to `0` as time tends to `+∞`. -/
theorem damped_oscillator_velocity_tendsto_zero
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hγ : 0 < S.γ)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (hEOM : S.EquationOfMotion x) :
    Tendsto (fun τ : ℝ => ∂ₜ x ⟨τ⟩) atTop (𝓝 0) := by
  have hd0 : Differentiable ℝ x := hx.differentiable (by simp)
  have hx' : ContDiff ℝ ∞ (∂ₜ x) := Time.deriv_contDiff_of_contDiff x hx
  have hd1 : Differentiable ℝ (∂ₜ x) := Time.deriv_differentiable_of_contDiff x hx
  have hd2 : Differentiable ℝ (∂ₜ (∂ₜ x)) := Time.deriv_differentiable_of_contDiff (∂ₜ x) hx'
  have hEOM' : S.EquationOfMotion (∂ₜ x) := by
    intro t
    have hsum : ∂ₜ (fun s => S.m • ∂ₜ (∂ₜ x) s + S.γ • ∂ₜ x s + S.k • x s) t =
        S.m • ∂ₜ (∂ₜ (∂ₜ x)) t + S.γ • ∂ₜ (∂ₜ x) t + S.k • ∂ₜ x t := by
      rw [Time.deriv_add (fun s => S.m • ∂ₜ (∂ₜ x) s + S.γ • ∂ₜ x s) (fun s => S.k • x s)
          (((hd2.const_smul S.m).add (hd1.const_smul S.γ)) t) ((hd0.const_smul S.k) t),
        Time.deriv_add (fun s => S.m • ∂ₜ (∂ₜ x) s) (fun s => S.γ • ∂ₜ x s)
          ((hd2.const_smul S.m) t) ((hd1.const_smul S.γ) t),
        Time.deriv_smul _ _ hd2, Time.deriv_smul _ _ hd1, Time.deriv_smul _ _ hd0]
    have hzero : (fun s => S.m • ∂ₜ (∂ₜ x) s + S.γ • ∂ₜ x s + S.k • x s) =
        fun _ : Time => (0 : EuclideanSpace ℝ (Fin 1)) := funext hEOM
    rw [← hsum, hzero, Time.deriv_const]
  exact damped_oscillator_position_tendsto_zero S hγ (∂ₜ x) hx' hEOM'

/-- At zero damping, the explicit damped-oscillator trajectory is the undamped harmonic-oscillator
trajectory `x₀ cos ωt + (v₀/ω) sin ωt` of the same mass and spring constant, `ω = √(k/m)`. -/
theorem damped_trajectory_eq_undamped
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hS : S.IsUndamped)
    (IC : _root_.ClassicalMechanics.DampedHarmonicOscillator.InitialConditions) :
    S.trajectory IC =
      _root_.ClassicalMechanics.HarmonicOscillator.InitialConditions.trajectory
        (S.toUndamped hS) ⟨IC.x₀, IC.v₀⟩ := by
  have hγ : S.γ = 0 := hS
  have hU : S.IsUnderdamped := S.isUnderdamped_of_gamma_eq_zero hγ
  have hβ : S.decayRate = 0 := by
    rw [_root_.ClassicalMechanics.DampedHarmonicOscillator.decayRate, hγ, zero_div]
  have hΩ : S.angularFrequency = S.ω := by
    have hsq := S.angularFrequency_sq_of_underdamped hU
    rw [hβ] at hsq
    exact (pow_left_inj₀ (S.angularFrequency_pos_of_underdamped hU).le S.ω_pos.le
      two_ne_zero).mp (by rw [hsq]; ring)
  funext t
  rw [S.trajectory_eq_of_underdamped IC hU]
  simp only [_root_.ClassicalMechanics.DampedHarmonicOscillator.underdampedBase, hβ, hΩ,
    neg_zero, zero_mul, Real.exp_zero, one_smul, zero_smul, add_zero] <;> rfl

/-- At zero damping, every smooth solution of the damped equation is the undamped
harmonic-oscillator trajectory with the same initial position and velocity. -/
theorem damped_solution_eq_undamped_trajectory
    (S : _root_.ClassicalMechanics.DampedHarmonicOscillator) (hS : S.IsUndamped)
    (x : Time → EuclideanSpace ℝ (Fin 1)) (hx : ContDiff ℝ ∞ x)
    (hEOM : S.EquationOfMotion x) :
    x = _root_.ClassicalMechanics.HarmonicOscillator.InitialConditions.trajectory
        (S.toUndamped hS) ⟨x 0, ∂ₜ x 0⟩ :=
  (S.trajectories_unique ⟨x 0, ∂ₜ x 0⟩ x hx hEOM rfl rfl).trans
    (damped_trajectory_eq_undamped S hS _)

end Coelestis.ClassicalMechanics
