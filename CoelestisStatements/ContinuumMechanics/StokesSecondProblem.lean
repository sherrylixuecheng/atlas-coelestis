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

/-- Stokes' second problem: for `ω > 0` and `ν > 0` the Stokes layer solves the diffusion
equation `u_t = ν u_yy` at every point, satisfies the no-slip condition `u(0, t) = U cos ωt`,
is bounded by `|U| e^{-k y}`, and decays to `0` far from the plate. -/
theorem stokes_second_problem {U ω ν : ℝ} (hω : 0 < ω) (hν : 0 < ν) :
    (∀ y t, deriv (fun s => stokesLayer U ω ν y s) t =
        ν * deriv (fun z => deriv (fun z' => stokesLayer U ω ν z' t) z) y) ∧
      (∀ t, stokesLayer U ω ν 0 t = U * Real.cos (ω * t)) ∧
      (∀ y t, |stokesLayer U ω ν y t| ≤ |U| * Real.exp (-(stokesWavenumber ω ν * y))) ∧
      (∀ t, Tendsto (fun y => stokesLayer U ω ν y t) atTop (𝓝 0)) := by
  sorry

end Coelestis.ContinuumMechanics
