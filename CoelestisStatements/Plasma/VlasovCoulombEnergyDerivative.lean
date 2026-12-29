import CoelestisStatements.Plasma.VlasovChargedEnergyExhaustion
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# PL-109 · Time derivative of the three-dimensional Coulomb self-energy

The double integral uses the actual kernel `1 / ‖x-y‖` and unrestricted
Lebesgue volume. A uniform density bound on one common compact ball
allows the singularity to be dominated by a locally integrable kernel.
The mixed double integrals are then absolutely convergent and symmetric.

For a local time family with uniformly bounded density and time derivative,
differentiation under the integral and exchange of the two spatial arguments
give the potential paired with the time derivative of density. The model
allows signed densities and nonzero net charge. It uses the PL-97 Coulomb
normalization. The field-energy consequence additionally uses the classical
spatial differential hypotheses of PL-107. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Coelestis.Plasma

/-- The unregularized mixed Coulomb integrand for two signed densities. -/
noncomputable def vlasovCoulombPairIntegrand (ρ σ : VlasovVelocity3 → ℝ)
    (p : VlasovVelocity3 × VlasovVelocity3) : ℝ :=
  ρ p.1 * σ p.2 * ‖p.1 - p.2‖⁻¹

/-- Half the actual three-dimensional Coulomb double integral. -/
noncomputable def vlasovCoulombSelfEnergy (ρ : VlasovVelocity3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ p, vlasovCoulombPairIntegrand ρ ρ p ∂(volume.prod volume)

/-- Bounded signed densities on a common compact ball have absolutely
convergent Coulomb pairings and satisfy the product-to-potential identity. -/
theorem vlasov_bounded_charge_coulomb_pairing (ρ σ : VlasovVelocity3 → ℝ) (S M : ℝ)
    (hS : 0 ≤ S) (hρ : Measurable ρ) (hσ : Measurable σ)
    (hBound : ∀ x, |ρ x| ≤ M ∧ |σ x| ≤ M)
    (hSupp : ∀ x, S < ‖x‖ → ρ x = 0 ∧ σ x = 0) :
    Integrable (vlasovCoulombPairIntegrand ρ σ) (volume.prod volume) ∧
      Integrable (fun x => ρ x * vlasovCoulombPotentialOfDensity σ x) ∧
      (∫ p, vlasovCoulombPairIntegrand ρ σ p ∂(volume.prod volume)) =
        ∫ x, ρ x * vlasovCoulombPotentialOfDensity σ x := by
  sorry

/-- At a time with uniformly controlled local density and time derivative,
differentiate the actual Coulomb self-energy and exchange the two mixed terms. -/
theorem vlasov_compact_charge_coulomb_selfEnergy_hasDerivAt
    (ρ ρt : ℝ → VlasovVelocity3 → ℝ) (t δ S M : ℝ)
    (hδ : 0 < δ) (hS : 0 ≤ S)
    (hMeas : ∀ s ∈ ball t δ, Measurable (ρ s))
    (hMeasDeriv : Measurable (ρt t))
    (hBound : ∀ s ∈ ball t δ, ∀ x, |ρ s x| ≤ M ∧ |ρt s x| ≤ M)
    (hSupp : ∀ s ∈ ball t δ, ∀ x, S < ‖x‖ → ρ s x = 0)
    (hDeriv : ∀ s ∈ ball t δ, ∀ x, HasDerivAt (fun u => ρ u x) (ρt s x) s) :
    HasDerivAt (fun s => vlasovCoulombSelfEnergy (ρ s))
      (∫ x, vlasovCoulombPotentialOfDensity (ρ t) x * ρt t x) t := by
  sorry

/-- The same derivative holds for the actual squared field energy when the
classical spatial hypotheses of cutoff exhaustion hold near the time. -/
theorem vlasov_compact_charge_coulomb_fieldEnergy_hasDerivAt
    (ρ : ℝ → VlasovVelocity3 → ℝ) (t S D : ℝ) (hS : 0 ≤ S)
    (hTime : HasDerivAt (fun s => vlasovCoulombSelfEnergy (ρ s)) D t)
    (hSpatial : ∀ᶠ s in 𝓝 t,
      Integrable (vlasovCoulombPairIntegrand (ρ s) (ρ s)) (volume.prod volume) ∧
      Integrable (ρ s) ∧ (∀ᵐ x ∂volume, S < ‖x‖ → ρ s x = 0) ∧
      ContDiff ℝ 1 (vlasovCoulombPotentialOfDensity (ρ s)) ∧
      ContDiff ℝ 1 (vlasovCoulombFieldOfDensity (ρ s)) ∧
      (∀ x i, fderiv ℝ (vlasovCoulombPotentialOfDensity (ρ s)) x
        (EuclideanSpace.single i 1) = -vlasovCoulombFieldOfDensity (ρ s) x i) ∧
      (∀ᵐ x ∂volume, (∑ i : Fin 3, fderiv ℝ
        (fun y => vlasovCoulombFieldOfDensity (ρ s) y i) x (EuclideanSpace.single i 1)) =
        (4 * Real.pi) * ρ s x)) :
    HasDerivAt (fun s =>
      (8 * Real.pi)⁻¹ * ∫ x, ‖vlasovCoulombFieldOfDensity (ρ s) x‖ ^ 2) D t := by
  sorry

end Coelestis.Plasma
