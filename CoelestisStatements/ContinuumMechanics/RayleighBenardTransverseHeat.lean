import DFT.Continuum.Line.GroundState.Neumann.Basis
import PDE.Parabolic.Heat.Spectral.HilbertEvolution
import PDE.Parabolic.Heat.Spectral.Interval

/-!
# FL-20 · Transverse shear with free-slip plates

Each horizontal mean shear component and each passive transverse amplitude at a fixed
horizontal wavenumber satisfies a scalar Neumann heat equation on the unit interval.
The diffusivity is `Pr` and the damping is zero for the mean or `Pr * k ^ 2` at
horizontal wavenumber `k`. The normalized cosine basis is the even Fourier basis
for the doubled interval. Spectral damping defines a strongly continuous
trajectory from arbitrary real interval `L²` data, and Gaussian bounds justify
positive-time differentiation and the Neumann traces.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Coelestis.ContinuumMechanics

local notation "Iμ" => (volume.restrict (Ioo (0 : ℝ) 1))
local notation "H" => Lp ℝ 2 Iμ

/-- Arbitrary initial tangential shear has a classical positive-time solution
with free-slip traces and a strongly continuous interval `L²` trajectory.
A single component represents either tangential horizontal mean component
or the passive transverse branch at nonzero horizontal wavenumber. -/
theorem rayleigh_benard_transverse_heat (Pr d : ℝ) (hPr : 0 < Pr) (hd : 0 ≤ d) (f : H) :
    ∃ (u : ℝ → ℝ → ℝ) (U : ℝ≥0 → H),
      Continuous U ∧ U 0 = f ∧ Tendsto U (𝓝 (0 : ℝ≥0)) (𝓝 f) ∧
      (∀ t : ℝ≥0, 0 < (t : ℝ) → U t =ᵐ[Iμ] u t) ∧
      (∀ t : ℝ≥0, ‖U t‖ ≤ ‖f‖) ∧
      ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) {p | 0 < p.1} ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (u p.1) p.2) {p | 0 < p.1} ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (u p.1)) p.2) {p | 0 < p.1} ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => u t p.2) p.1) {p | 0 < p.1} ∧
      (∀ t, 0 < t → ∀ z,
        DifferentiableAt ℝ (u t) z ∧ DifferentiableAt ℝ (deriv (u t)) z ∧
        HasDerivAt (fun s => u s z) (Pr * deriv (deriv (u t)) z - d * u t z) t) ∧
      ∀ t, 0 < t → deriv (u t) 0 = 0 ∧ deriv (u t) 1 = 0 := by
  sorry

end Coelestis.ContinuumMechanics
