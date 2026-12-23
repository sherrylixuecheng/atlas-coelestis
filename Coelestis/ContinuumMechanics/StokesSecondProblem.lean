import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# FL-53 · Stokes' second problem: the oscillating plate

Theory: a viscous incompressible fluid fills the half-space `y > 0` above an infinite plate that
oscillates in its own plane with velocity `U cos ωt`. For a unidirectional shear flow
`u(y, t)` parallel to the plate, the Navier–Stokes equations reduce to the diffusion equation
`∂u/∂t = ν ∂²u/∂y²`. The time-periodic (long-time) solution is the Stokes layer
`u(y, t) = U e^{-k y} cos(ω t - k y)` with `k = √(ω / (2ν))`.

Setting and assumptions: kinematic viscosity `ν > 0` and angular frequency `ω > 0` are explicit
hypotheses; the amplitude `U` is any real. The reduction of Navier–Stokes to the diffusion
equation is not derived; the diffusion equation is the model.
Version: the time-periodic solution on the whole time axis (no start-up transient), with
derivatives in the classical pointwise sense.
Results: the profile solves `u_t = ν u_yy` everywhere, satisfies the no-slip condition
`u(0, t) = U cos ωt`, is bounded by `|U| e^{-k y}`, and tends to `0` as `y → ∞`.
Proof sketch: direct differentiation gives `u_t = -ω U e^{-ky} sin(ωt - ky)` and
`u_yy = -2 k² U e^{-ky} sin(ωt - ky)`; `2 ν k² = ω`.
Not covered: uniqueness among bounded solutions, the start-up transient of the impulsively
started oscillation, finite-depth channels, Stokes' first problem.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Filter Topology

/-- The Stokes penetration wavenumber `k = √(ω / (2ν))`. -/
noncomputable def stokesWavenumber (ω ν : ℝ) : ℝ := √(ω / (2 * ν))

/-- The Stokes-layer velocity `u(y, t) = U e^{-k y} cos(ω t - k y)`. -/
noncomputable def stokesLayer (U ω ν y t : ℝ) : ℝ :=
  U * Real.exp (-(stokesWavenumber ω ν * y)) *
    Real.cos (ω * t - stokesWavenumber ω ν * y)

private lemma wavenumber_sq {ω ν : ℝ} (hω : 0 < ω) (hν : 0 < ν) :
    2 * ν * stokesWavenumber ω ν ^ 2 = ω := by
  unfold stokesWavenumber
  rw [Real.sq_sqrt (by positivity)]
  field_simp

private lemma hasDerivAt_time (U ω ν y t : ℝ) :
    HasDerivAt (fun s => stokesLayer U ω ν y s)
      (-(ω * U * Real.exp (-(stokesWavenumber ω ν * y)) *
        Real.sin (ω * t - stokesWavenumber ω ν * y))) t := by
  have hθ : HasDerivAt (fun s => ω * s - stokesWavenumber ω ν * y) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).sub_const (stokesWavenumber ω ν * y)
  have h : HasDerivAt (fun s => U * Real.exp (-(stokesWavenumber ω ν * y)) *
      Real.cos (ω * s - stokesWavenumber ω ν * y))
      (U * Real.exp (-(stokesWavenumber ω ν * y)) *
        (-Real.sin (ω * t - stokesWavenumber ω ν * y) * ω)) t :=
    (hθ.cos).const_mul (U * Real.exp (-(stokesWavenumber ω ν * y)))
  exact h.congr_deriv (by ring)

/-- The first space derivative `u_y = U k e^{-ky} (sin θ - cos θ)`, `θ = ωt - ky`. -/
private noncomputable def stokesShear (U ω ν y t : ℝ) : ℝ :=
  U * stokesWavenumber ω ν * Real.exp (-(stokesWavenumber ω ν * y)) *
    (Real.sin (ω * t - stokesWavenumber ω ν * y) - Real.cos (ω * t - stokesWavenumber ω ν * y))

private lemma hasDerivAt_phase (ω k t y : ℝ) :
    HasDerivAt (fun z => ω * t - k * z) (-k) y := by
  simpa using ((hasDerivAt_id y).const_mul k).const_sub (ω * t)

private lemma hasDerivAt_decay (k y : ℝ) :
    HasDerivAt (fun z => Real.exp (-(k * z))) (Real.exp (-(k * y)) * (-k)) y := by
  simpa using ((hasDerivAt_id y).const_mul k).neg.exp

private lemma hasDerivAt_space (U ω ν y t : ℝ) :
    HasDerivAt (fun z => stokesLayer U ω ν z t) (stokesShear U ω ν y t) y := by
  have h : HasDerivAt (fun z => U * Real.exp (-(stokesWavenumber ω ν * z)) *
      Real.cos (ω * t - stokesWavenumber ω ν * z))
      (U * (Real.exp (-(stokesWavenumber ω ν * y)) * (-stokesWavenumber ω ν)) *
          Real.cos (ω * t - stokesWavenumber ω ν * y) +
        U * Real.exp (-(stokesWavenumber ω ν * y)) *
          (-Real.sin (ω * t - stokesWavenumber ω ν * y) * (-stokesWavenumber ω ν))) y :=
    ((hasDerivAt_decay _ y).const_mul U).mul (hasDerivAt_phase ω _ t y).cos
  exact h.congr_deriv (by unfold stokesShear; ring)

private lemma hasDerivAt_shear (U ω ν y t : ℝ) :
    HasDerivAt (fun z => stokesShear U ω ν z t)
      (-(2 * stokesWavenumber ω ν ^ 2 * U * Real.exp (-(stokesWavenumber ω ν * y)) *
        Real.sin (ω * t - stokesWavenumber ω ν * y))) y := by
  have hθ := hasDerivAt_phase ω (stokesWavenumber ω ν) t y
  have h : HasDerivAt (fun z => U * stokesWavenumber ω ν *
      Real.exp (-(stokesWavenumber ω ν * z)) *
      (Real.sin (ω * t - stokesWavenumber ω ν * z) - Real.cos (ω * t - stokesWavenumber ω ν * z)))
      (U * stokesWavenumber ω ν * (Real.exp (-(stokesWavenumber ω ν * y)) *
          (-stokesWavenumber ω ν)) *
          (Real.sin (ω * t - stokesWavenumber ω ν * y) -
            Real.cos (ω * t - stokesWavenumber ω ν * y)) +
        U * stokesWavenumber ω ν * Real.exp (-(stokesWavenumber ω ν * y)) *
          (Real.cos (ω * t - stokesWavenumber ω ν * y) * (-stokesWavenumber ω ν) -
            -Real.sin (ω * t - stokesWavenumber ω ν * y) * (-stokesWavenumber ω ν))) y :=
    ((hasDerivAt_decay _ y).const_mul (U * stokesWavenumber ω ν)).mul (hθ.sin.sub hθ.cos)
  exact h.congr_deriv (by ring)

/-- Stokes' second problem: for `ω > 0` and `ν > 0` the Stokes layer solves the diffusion
equation `u_t = ν u_yy` at every point, satisfies the no-slip condition `u(0, t) = U cos ωt`,
is bounded by `|U| e^{-k y}`, and decays to `0` far from the plate. -/
theorem stokes_second_problem {U ω ν : ℝ} (hω : 0 < ω) (hν : 0 < ν) :
    (∀ y t, deriv (fun s => stokesLayer U ω ν y s) t =
        ν * deriv (fun z => deriv (fun z' => stokesLayer U ω ν z' t) z) y) ∧
      (∀ t, stokesLayer U ω ν 0 t = U * Real.cos (ω * t)) ∧
      (∀ y t, |stokesLayer U ω ν y t| ≤ |U| * Real.exp (-(stokesWavenumber ω ν * y))) ∧
      (∀ t, Tendsto (fun y => stokesLayer U ω ν y t) atTop (𝓝 0)) := by
  have hk : 0 < stokesWavenumber ω ν := Real.sqrt_pos.mpr (by positivity)
  have hbound : ∀ y t, |stokesLayer U ω ν y t| ≤ |U| * Real.exp (-(stokesWavenumber ω ν * y)) := by
    intro y t
    unfold stokesLayer
    rw [abs_mul, abs_mul, Real.abs_exp]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  refine ⟨?_, ?_, hbound, ?_⟩
  · intro y t
    have hfirst : deriv (fun z' => stokesLayer U ω ν z' t) = fun z => stokesShear U ω ν z t := by
      funext z; exact (hasDerivAt_space U ω ν z t).deriv
    rw [(hasDerivAt_time U ω ν y t).deriv, hfirst, (hasDerivAt_shear U ω ν y t).deriv]
    have := wavenumber_sq hω hν
    linear_combination (U * Real.exp (-(stokesWavenumber ω ν * y)) *
      Real.sin (ω * t - stokesWavenumber ω ν * y)) * this
  · intro t
    simp [stokesLayer]
  · intro t
    have hexp : Tendsto (fun y => |U| * Real.exp (-(stokesWavenumber ω ν * y))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y => -(stokesWavenumber ω ν * y)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul |U|
    exact squeeze_zero_norm (fun y => hbound y t) hexp

end Coelestis.ContinuumMechanics
