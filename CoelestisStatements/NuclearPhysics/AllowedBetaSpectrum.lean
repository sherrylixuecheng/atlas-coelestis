import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# NP-04 · Allowed beta-decay phase space and Sargent's rule

In units with c = 1, assume a massless neutrino, negligible nuclear recoil,
an energy-independent transition coefficient K, and no Coulomb distortion.
The input is the radial momentum density K p² (E₀ − E(p))² obtained after
eliminating the neutrino energy. The Jacobian of p(E) = √(E² − m²) gives
the energy density for total electron energy E in the interior of the
physical interval m < E < E₀. In the ideal massless-electron model,
integrating the polynomial spectrum gives Sargent's fifth-power law.
The momentum-density hypothesis excludes the derivation from the weak
Hamiltonian and corrections to the allowed spectrum. The last section derives
that density from three-dimensional phase-space counting with a constant
allowed matrix element.
-/

namespace Coelestis.NuclearPhysics

/-- The assumed momentum density in the allowed, recoil-free phase-space model. -/
noncomputable def allowedBetaMomentumDensity (K endpoint mass momentum : ℝ) : ℝ :=
  K * momentum ^ 2 * (endpoint - Real.sqrt (momentum ^ 2 + mass ^ 2)) ^ 2

/-- The Jacobian transforms the momentum density to K p E (E₀ − E)². -/
theorem allowed_beta_energy_density (K endpoint mass energy : ℝ)
    (hmass : 0 ≤ mass) (henergy : energy ∈ Set.Ioo mass endpoint) :
    let momentum := Real.sqrt (energy ^ 2 - mass ^ 2)
    allowedBetaMomentumDensity K endpoint mass momentum *
        deriv (fun E : ℝ => Real.sqrt (E ^ 2 - mass ^ 2)) energy =
      K * momentum * energy * (endpoint - energy) ^ 2 := by
  sorry

/-- The integrated allowed spectrum in the massless-electron model. -/
theorem allowed_beta_sargent_rule (K endpoint : ℝ) (hendpoint : 0 ≤ endpoint) :
    (∫ E in 0..endpoint, allowedBetaMomentumDensity K endpoint 0 E) = K * endpoint ^ 5 / 30 := by
  sorry

end Coelestis.NuclearPhysics

/-!
## The momentum density from three-dimensional phase-space counting

Fermi's golden rule for allowed beta decay, `dΓ ∝ |M|² ρ_f`, with an energy-independent matrix
element: the final-state density is a product of the electron and neutrino momentum state
densities. Momenta with `|p| < Q` occupy the Euclidean ball of radius `Q` in `ℝ³` (Lebesgue
measure on `EuclideanSpace ℝ (Fin 3)`), and the number of states per unit `|p|` is the
derivative of that volume, `4π Q²` (`betaShellDensity_eq`, from
`EuclideanSpace.volume_ball_fin_three`). For a massless neutrino and no recoil `|q| = E₀ - E(p)`,
so `allowedBetaMomentumDensity K E₀ m p = K p² (E₀ - E)²` equals `K / (16π²)` times the electron
shell density at `p` times the neutrino shell density at `E₀ - E(p)` for `p > 0` and
`√(p² + m²) < E₀` (`allowed_beta_density_from_phase_space`). Not covered: the golden rule
itself, the constancy of the allowed matrix element, the Fermi function, nuclear recoil,
neutrino mass and forbidden transitions. Added by Claude Opus 5.5 medium (built and verified as
`NuclearPhysics.NP04BetaPhaseSpaceShape`, merged into this module on 2026-12-25).
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open MeasureTheory Filter
open scoped Topology Real

/-- Phase-space volume of momenta `|k| < Q` in three dimensions. -/
noncomputable def betaMomentumBallVolume (Q : ℝ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) Q)).toReal

/-- Momentum states per unit `|k|` at radius `Q`: the derivative of the ball volume. -/
noncomputable def betaShellDensity (Q : ℝ) : ℝ :=
  deriv betaMomentumBallVolume Q

/-- The three-dimensional ball volume `4π Q³ / 3`. -/
theorem betaMomentumBallVolume_eq {Q : ℝ} (hQ : 0 ≤ Q) :
    betaMomentumBallVolume Q = 4 * π / 3 * Q ^ 3 := by
  sorry

/-- The shell density `4π Q²` for `Q > 0`. -/
theorem betaShellDensity_eq {Q : ℝ} (hQ : 0 < Q) :
    betaShellDensity Q = 4 * π * Q ^ 2 := by
  sorry

/-- The allowed momentum density is the golden-rule product of the electron and neutrino shell
densities, with the massless-neutrino energy fixed by recoil-free energy conservation. -/
theorem allowed_beta_density_from_phase_space (K endpoint mass momentum : ℝ)
    (hMomentum : 0 < momentum)
    (hBelow : Real.sqrt (momentum ^ 2 + mass ^ 2) < endpoint) :
    allowedBetaMomentumDensity K endpoint mass momentum =
      K / (16 * π ^ 2) * betaShellDensity momentum *
        betaShellDensity (endpoint - Real.sqrt (momentum ^ 2 + mass ^ 2)) := by
  sorry

end Coelestis.NuclearPhysics
