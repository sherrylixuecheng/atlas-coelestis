import Coelestis.DFT.LevyPerdewVariationalMinima
import CoelestisTest.DFT.LevyPerdewVirialFunctional

/-! A strict trial upper bound away from its contact gives nonzero scalar
virials. The constrained-search result is instantiated by the existing
one-particle point state in dimension zero. -/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace CoelestisTest.DFT

open Coelestis.DFT
open QM.ManyBody.CoordinateScaling _root_.DFT.Continuum.General.Scaling

example : 2 * (2 : ℝ) + 3 = 7 ∧ 2 * (1 : ℝ) = 2 := by
  have hI : IsLocalMin (fun γ : ℝ => (2 * γ ^ 2 + 3 * γ - (γ - 1) ^ 2) + (-7) * γ) 1 := by
    exact Eventually.of_forall fun γ => by nlinarith [sq_nonneg (γ - 1)]
  have hS : IsLocalMin (fun γ : ℝ => γ ^ 2 + (-2) * γ) 1 := by
    exact Eventually.of_forall fun γ => by nlinarith [sq_nonneg (γ - 1)]
  have hExt : HasDerivAt (fun γ : ℝ => (-7) * γ) (-7) 1 := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (1 : ℝ)).const_mul (-7 : ℝ))
  have hKS : HasDerivAt (fun γ : ℝ => (-2) * γ) (-2) 1 := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (1 : ℝ)).const_mul (-2 : ℝ))
  exact levyPerdew_virials_of_trial_contact
    (fun γ => 2 * γ ^ 2 + 3 * γ - (γ - 1) ^ 2) (fun γ => γ ^ 2)
    (fun γ => (-7) * γ) (fun γ => (-2) * γ) 2 3 1 7 2
    (Eventually.of_forall fun γ => by nlinarith [sq_nonneg (γ - 1)])
    (by norm_num) (Eventually.of_forall fun γ => by simp) hExt hKS hI hS

private theorem pointCost_zero (ρ : Site 0 → ℝ) (coupling : ℝ)
    (s : Trial 0 (zeroKernel 0) ρ) : cost 0 (zeroKernel 0) ρ coupling s = 0 := by
  simp [cost, FormState.kinetic, FormState.interaction, FormState.interactionIntegrand,
    PairKernel.potential, zeroKernel]

private theorem pointFunctional_zero (ρ : Site 0 → ℝ) (coupling : ℝ) :
    functional 0 (zeroKernel 0) ρ coupling = 0 := by
  simp [functional, pointCost_zero]

private theorem zeroRegularity (ρ : Site 0 → ℝ) : SiteVirialRegularity ρ (fun _ => 0) := by
  constructor
  · exact Eventually.of_forall fun _ => differentiableAt_const 0
  · simp [aestronglyMeasurable_const]
  · simp
  · simp [aestronglyMeasurable_const]
  · refine ⟨Set.univ, univ_mem, fun _ => 0, integrable_zero _ _ _, ?_⟩
    exact Eventually.of_forall fun _ => by simp

example :
    xcEnergy 0 (zeroKernel 0) pointState.density +
      (pointTrial.val.kinetic - kineticEnergy 0 (zeroKernel 0) pointState.density) = 0 := by
  have hBounded : ∀ᶠ γ : ℝ in 𝓝 1,
      BoundedSearch 0 (zeroKernel 0) (scaleDensity γ pointState.density) 1 :=
    Eventually.of_forall fun _ => ⟨0, by
      rintro _ ⟨s, rfl⟩
      rw [pointCost_zero]⟩
  have hI : IsLocalMin (fun γ : ℝ => functional 0 (zeroKernel 0) (scaleDensity γ pointState.density) 1 +
      scaledDensityPairing pointState.density (fun _ => 0) γ) 1 := by
    exact Eventually.of_forall fun γ => by simp [pointFunctional_zero, scaledDensityPairing]
  have hS : IsLocalMin (fun γ : ℝ => kineticEnergy 0 (zeroKernel 0) (scaleDensity γ pointState.density) +
      scaledDensityPairing pointState.density (fun _ => 0) γ) 1 := by
    exact Eventually.of_forall fun γ => by simp [kineticEnergy, pointFunctional_zero, scaledDensityPairing]
  have h := levyPerdew_xc_virial_of_local_density_minima 0 (zeroKernel 0) pointState.density
    (fun _ => 0) (fun _ => 0) (zeroRegularity _) (zeroRegularity _) pointTrial
    (by simp [pointCost_zero, pointFunctional_zero]) hBounded hI hS
  simpa [siteVirial, hartree, hartreeIntegrand, zeroKernel] using h

end CoelestisTest.DFT
