import Coelestis.DFT.LevyPerdewHartreePotential

/-! The empty density has zero Coulomb Hartree potential and meets both the
mixed-integrability and potential-regularity assumptions of the virial theorem. -/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT Filter MeasureTheory
open QM.ManyBody.CoordinateScaling DFT.Continuum.General.Scaling
open scoped Topology

private theorem empty_hartree_potential :
    hartreeSitePotential (PairKernel.coulomb 3) (0 : Site 3 → ℝ) = 0 := by
  funext x
  simp [hartreeSitePotential]

private theorem empty_mixed_integrable (t : ℝ) :
    Integrable (hartreeMixedIntegrand (PairKernel.coulomb 3) (0 : Site 3 → ℝ) t) := by
  change Integrable (fun p : Site 3 × Site 3 =>
    hartreeMixedIntegrand (PairKernel.coulomb 3) (0 : Site 3 → ℝ) t p)
  simp [hartreeMixedIntegrand]

private theorem empty_potential_regular :
    SiteVirialRegularity (0 : Site 3 → ℝ)
      (hartreeSitePotential (PairKernel.coulomb 3) 0) := by
  rw [empty_hartree_potential]
  change SiteVirialRegularity (fun _ : Site 3 => 0) (fun _ => 0)
  constructor
  · exact Eventually.of_forall fun _ => differentiableAt_const 0
  · simp [aestronglyMeasurable_const]
  · simp
  · simp [aestronglyMeasurable_const]
  · refine ⟨Set.univ, Filter.univ_mem, fun _ => 0, integrable_zero _ _ _, ?_⟩
    exact Eventually.of_forall fun _ => by simp

example (x : Site 3) : hartreeSitePotential (PairKernel.coulomb 3) 0 x = 0 := by
  simp [hartreeSitePotential]

example : hartreePotentialDilation (PairKernel.coulomb 3) 0 2 =
    2 * hartreePotentialDilation (PairKernel.coulomb 3) 0 (2 : ℝ)⁻¹ :=
  hartreePotentialDilation_reciprocal _ _ (by norm_num)
    (empty_mixed_integrable _) (empty_mixed_integrable _)

example : siteVirial 0 (hartreeSitePotential (PairKernel.coulomb 3) 0) =
    -hartree (PairKernel.coulomb 3) 0 :=
  hartree_siteVirial_eq_neg_energy _ _ (Eventually.of_forall empty_mixed_integrable)
    empty_potential_regular

end CoelestisTest.DFT
