import CoelestisStatements.Plasma.VlasovCoulombFarField
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# PL-107 · Whole-space Coulomb charge and field energy by cutoff exhaustion

The actual unnormalized Coulomb potential and field of a signed compactly
supported integrable charge in three dimensions are assumed to be C¹, to
satisfy the negative gradient relation, and to obey Gauss's law with factor
(4π). Smooth dilates give a compactly supported integration by parts.
The PL-97 bounds control the cutoff error and the exterior field energy.
Dominated convergence gives the full-space identity with no neutrality
condition or whole-space integrability hypothesis on the potential–field product.

This fixed-time result assumes the differential Coulomb identities and
does not prove existence of classical fields or time-dependent energy conservation.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Metric
open scoped Topology

namespace Coelestis.Plasma

/-- For the actual Coulomb fields with classical differential relations,
both energy densities are integrable and their whole-space integrals agree
in the normalization `div E = 4πρ`. -/
theorem vlasov_compact_charge_coulomb_energy
    (ρ : VlasovVelocity3 → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hρ : Integrable ρ) (hSupp : ∀ᵐ y ∂volume, S < ‖y‖ → ρ y = 0)
    (hPotential : ContDiff ℝ 1 (vlasovCoulombPotentialOfDensity ρ))
    (hField : ContDiff ℝ 1 (vlasovCoulombFieldOfDensity ρ))
    (hGradient : ∀ x i, fderiv ℝ (vlasovCoulombPotentialOfDensity ρ) x
      (EuclideanSpace.single i 1) = -vlasovCoulombFieldOfDensity ρ x i)
    (hGauss : ∀ᵐ x ∂volume, (∑ i : Fin 3, fderiv ℝ
      (fun y => vlasovCoulombFieldOfDensity ρ y i) x (EuclideanSpace.single i 1)) =
        (4 * Real.pi) * ρ x) :
    Integrable (fun x => vlasovCoulombPotentialOfDensity ρ x * ρ x) ∧
    Integrable (fun x => ‖vlasovCoulombFieldOfDensity ρ x‖ ^ 2) ∧
    (∫ x, ‖vlasovCoulombFieldOfDensity ρ x‖ ^ 2) =
      (4 * Real.pi) * ∫ x, vlasovCoulombPotentialOfDensity ρ x * ρ x := by
  sorry

end Coelestis.Plasma
