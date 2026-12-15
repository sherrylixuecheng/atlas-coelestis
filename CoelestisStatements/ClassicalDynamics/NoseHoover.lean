import CoelestisStatements.ClassicalDynamics.Langevin
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# MD-07 · Nosé–Hoover stationary density and canonical marginal

There are finitely many position and momentum coordinates with common mass m > 0, a
differentiable potential, inverse temperature β > 0, and one thermostat with inertia Q > 0.
For the stationary continuity equation, the position and momentum transport terms cancel
except for the friction terms. Those cancel the thermostat-coordinate divergence after summing
over the momentum coordinates. Integrating the resulting density over the thermostat variable
leaves the Gibbs density times a positive Gaussian normalization factor.
The normalized time-average result assumes convergence of the extended equilibrium average.
Establishing the global flow, invariance of its probability law and its ergodicity is separate.
-/

namespace Coelestis.ClassicalDynamics

open MeasureTheory Filter
open scoped Topology
open scoped BigOperators

local notation "Phase" "[" n "]" => EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- Unnormalized extended Boltzmann density with thermostat energy Qξ²/2. -/
noncomputable def noseHooverDensity {n : ℕ} (m β Q : ℝ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (q p : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) : ℝ :=
  Real.exp (-β * (langevinHamiltonianEuclid m U q p + Q * ξ ^ 2 / 2))

/-- Divergence of the density flux for the Nosé–Hoover vector field with equal masses.
Its components are p/m, −∇U − ξp and (‖p‖²/m − n/β)/Q. -/
noncomputable def noseHooverFluxDiv {n : ℕ} (m β Q : ℝ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) : ℝ :=
  (∑ i : Fin n,
    ((p i / m) * fderiv ℝ (fun q' => ρ q' p ξ) q (EuclideanSpace.single i 1) +
      fderiv ℝ (fun p' =>
        (-fderiv ℝ U q (EuclideanSpace.single i 1) - ξ * p' i) * ρ q p' ξ)
        p (EuclideanSpace.single i 1))) +
    ((‖p‖ ^ 2 / m - n / β) / Q) * deriv (ρ q p) ξ

/-- The extended Boltzmann density solves the stationary Nosé–Hoover continuity equation
pointwise. This is the local flux identity for a differentiable potential. -/
theorem noseHoover_fluxDiv_eq_zero {n : ℕ} {m β Q : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (hQ : 0 < Q)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ U)
    (q p : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    noseHooverFluxDiv m β Q U (noseHooverDensity m β Q U) q p ξ = 0 := by
  sorry

/-- Integrating out the thermostat coordinate gives the unnormalized Gibbs density times
the explicitly evaluated Gaussian factor. -/
theorem noseHoover_integral_thermostat {n : ℕ} (m β Q : ℝ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (q p : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ : ℝ, noseHooverDensity m β Q U q p ξ) =
      langevinGibbsEuclid m β U q p * Real.sqrt (Real.pi / (β * Q / 2)) := by
  sorry

/-- Normalized averaging of a physical observable against the extended Gibbs weight
equals normalized canonical averaging. Integrability of the physical weights is
explicit so that the Bochner integrals represent expectations. -/
theorem noseHoover_canonical_average {n : ℕ} (m : ℝ) {β Q : ℝ}
    (hβ : 0 < β) (hQ : 0 < Q) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Phase[n] → ℝ)
    (hZ : 0 < ∫ x : Phase[n], langevinGibbsEuclid m β U x.1 x.2)
    (_hA : Integrable (fun x => A x * langevinGibbsEuclid m β U x.1 x.2)) :
    (∫ x : Phase[n], A x * (∫ ξ : ℝ, noseHooverDensity m β Q U x.1 x.2 ξ)) /
        (∫ x : Phase[n], ∫ ξ : ℝ, noseHooverDensity m β Q U x.1 x.2 ξ) =
      (∫ x : Phase[n], A x * langevinGibbsEuclid m β U x.1 x.2) /
        (∫ x : Phase[n], langevinGibbsEuclid m β U x.1 x.2) := by
  sorry

/-- If the trajectory time average has the extended equilibrium limit for a physical observable,
then it converges to the canonical expectation. The hypothesis isolates the orbitwise
averaging step, which requires a global ergodic flow and a typical initial state. -/
theorem noseHoover_ergodic_average {n : ℕ} (m : ℝ) {β Q : ℝ}
    (hβ : 0 < β) (hQ : 0 < Q) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Phase[n] → ℝ)
    (hZ : 0 < ∫ x : Phase[n], langevinGibbsEuclid m β U x.1 x.2)
    (hA : Integrable (fun x => A x * langevinGibbsEuclid m β U x.1 x.2))
    (path : ℝ → Phase[n])
    (_hTime : ∀ t > 0, IntervalIntegrable (fun s => A (path s)) volume 0 t)
    (hExtended : Tendsto (fun t => (∫ s in 0..t, A (path s)) / t) atTop (𝓝
      ((∫ x : Phase[n], A x * (∫ ξ : ℝ, noseHooverDensity m β Q U x.1 x.2 ξ)) /
        (∫ x : Phase[n], ∫ ξ : ℝ, noseHooverDensity m β Q U x.1 x.2 ξ)))) :
    Tendsto (fun t => (∫ s in 0..t, A (path s)) / t) atTop (𝓝
      ((∫ x : Phase[n], A x * langevinGibbsEuclid m β U x.1 x.2) /
        (∫ x : Phase[n], langevinGibbsEuclid m β U x.1 x.2))) := by
  sorry

end Coelestis.ClassicalDynamics
