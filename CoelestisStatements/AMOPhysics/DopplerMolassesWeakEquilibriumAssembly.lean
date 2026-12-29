import CoelestisStatements.AMOPhysics.DopplerMolassesDiffusionLimitAssembly
import CoelestisStatements.Nonequilibrium.OrnsteinUhlenbeck
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# AM-14 · Integrated recoil limit and weak Gaussian equilibrium

In the six-beam weak-saturation model, the exact generator of small
recoils converges after acceleration by the inverse squared recoil
scale. For compactly supported real `C²` tests we pass this pointwise
limit through integration against an arbitrary fixed finite Borel
measure on the momentum axis. The finite kick set gives one compact
momentum support near zero recoil scale. The joint second derivative
of the actual unscaled generator gives the uniform bound on this
support by Taylor's theorem.

At red detuning, the limiting Ornstein–Uhlenbeck generator annihilates
the corresponding centered Gaussian in the weak stationary equation.
Thus the exact recoil generator's expectation under that Gaussian
tends to zero. The variance divided by mass is the Doppler energy.
No time evolution of laws or convergence of invariant laws is claimed.
Catalogue id: AM-14.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- The actual weak-saturation generator at recoil scale `ε` with
time acceleration `ε⁻²`, as a function of momentum. -/
noncomputable def molassesScaledGenerator {ι : Type*} [Fintype ι]
    (ℏ Γ k s δ M : ℝ) (w u : ι → ℝ) (f : ℝ → ℝ) (ε p : ℝ) : ℝ :=
  molassesJumpGenerator (molassesExactBeamRate Γ k s δ M ε) (ε * ℏ) k w u f p / ε ^ 2

/-- The accelerated generator on a compactly supported smooth test
is integrable at each positive scale and its expectation converges
against every fixed finite measure, with domination derived from
the recoil model. -/
theorem molasses_jump_generator_integral_diffusion_limit {ι : Type*} [Fintype ι]
    (ℏ Γ k s δ M : ℝ) (w u : ι → ℝ) (f : ℝ → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s)
    (hRed : δ < 0) (hMass : 0 < M) (hWeight : ∀ j, 0 ≤ w j)
    (hSum : ∑ j, w j = 1) (hMean : ∑ j, w j * u j = 0)
    (hSecond : ∑ j, w j * u j ^ 2 = 1 / 3)
    (hf : ContDiff ℝ 2 f) (hSupport : HasCompactSupport f) :
    (∀ ε > 0, Integrable (molassesScaledGenerator ℏ Γ k s δ M w u f ε) μ) ∧
    Tendsto (fun ε => ∫ p, molassesScaledGenerator ℏ Γ k s δ M w u f ε p ∂μ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, -(dopplerFriction ℏ Γ k s δ / M) * p * deriv f p +
        2 * beamScatteringRate Γ s δ * (ℏ * k) ^ 2 * deriv (deriv f) p ∂μ)) := by
  sorry

/-- The normalized limiting Gaussian has the calibrated Doppler
kinetic energy and is weakly stationary for the limiting generator.
The actual scaled recoil generator has vanishing expectation in the
limit against that fixed density. -/
theorem molasses_jump_generator_gaussian_weak_equilibrium {ι : Type*} [Fintype ι]
    (ℏ Γ k s δ M : ℝ) (w u : ι → ℝ) (f : ℝ → ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s)
    (hRed : δ < 0) (hMass : 0 < M) (hWeight : ∀ j, 0 ≤ w j)
    (hSum : ∑ j, w j = 1) (hMean : ∑ j, w j * u j = 0)
    (hSecond : ∑ j, w j * u j ^ 2 = 1 / 3)
    (hf : ContDiff ℝ 2 f) (hSupport : HasCompactSupport f) :
    let γ := dopplerFriction ℏ Γ k s δ / M
    let D := 2 * beamScatteringRate Γ s δ * (ℏ * k) ^ 2
    let ρ := Coelestis.Nonequilibrium.ouStationaryDensity γ D
    (∫ p, ρ p) = 1 ∧
    (∫ p, p ^ 2 * ρ p) / M = dopplerThermalEnergy ℏ Γ δ ∧
    (∫ p, ρ p * (-γ * p * deriv f p + D * deriv (deriv f) p)) = 0 ∧
    Tendsto (fun ε => ∫ p, ρ p * molassesScaledGenerator ℏ Γ k s δ M w u f ε p)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

end Coelestis.AMOPhysics
