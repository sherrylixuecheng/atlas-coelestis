import CoelestisStatements.AMOPhysics.DopplerBlochJump
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# AM-14 · Diffusion generator from velocity-dependent optical-molasses recoil

Consider one axial momentum coordinate of a two-level atom in six
independent beams. The isolated-beam rates follow the weak-saturation
formula with its exact dependence on Doppler detuning. The emission law
is finite, nonnegative, normalized, axially centered, and has axial
second moment one third. The physical parameters are positive and the
detuning is red.

Scale each recoil by `ε`, let the rates sample the velocity at
`ε p/M`, and accelerate the generator by `ε⁻²`. On every real
`C²` test at each fixed momentum, the limit as `ε → 0+` is the
Ornstein–Uhlenbeck generator with drift `−(β/M)p` and diffusion
`2R(ℏk)²`. The first derivative term uses the exact force derivative
at rest. The second derivative term uses the finite recoil second moment.
A Taylor remainder gives convergence on general tests. This concerns
generator convergence, with independent beams and weak saturation
retained. Construction and convergence of stochastic processes are
separate.
Catalogue id: AM-14.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- The exact velocity-dependent rate in the weak-saturation model.
The scaled momentum argument in the Doppler detuning is `ε p/M`. -/
noncomputable def molassesExactBeamRate (Γ k s δ M ε p : ℝ) (b : Fin 6) : ℝ :=
  beamScatteringRate Γ s (δ - k * molassesBeamAxial b * (ε * p / M))

/-- The nonlinear rate stays positive on the whole momentum axis. -/
theorem molasses_exact_beam_rate_pos (Γ k s δ M ε p : ℝ) (b : Fin 6)
    (hLinewidth : 0 < Γ) (hIntensity : 0 < s) :
    0 < molassesExactBeamRate Γ k s δ M ε p b := by
  sorry

/-- The actual rescaled recoil generator on a fixed twice continuously
differentiable test converges at each momentum to the axial diffusion
generator with the computed drift and diffusion coefficients. -/
theorem molasses_jump_generator_diffusion_limit {ι : Type*} [Fintype ι]
    (ℏ Γ k s δ M p : ℝ) (w u : ι → ℝ) (f : ℝ → ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s)
    (hRed : δ < 0) (hMass : 0 < M) (hWeight : ∀ j, 0 ≤ w j)
    (hSum : ∑ j, w j = 1) (hMean : ∑ j, w j * u j = 0)
    (hSecond : ∑ j, w j * u j ^ 2 = 1 / 3) (hf : ContDiff ℝ 2 f) :
    Tendsto
      (fun ε => molassesJumpGenerator (molassesExactBeamRate Γ k s δ M ε)
        (ε * ℏ) k w u f p / ε ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(dopplerFriction ℏ Γ k s δ / M) * p * deriv f p +
        2 * beamScatteringRate Γ s δ * (ℏ * k) ^ 2 * deriv (deriv f) p)) := by
  sorry

end Coelestis.AMOPhysics
