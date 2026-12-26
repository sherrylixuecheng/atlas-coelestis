import Coelestis.Thermodynamics.MassActionOnsager

/-! TH-16 tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

open Matrix ComparatorChallenges.OnsagerReciprocity

/-- Non-vacuity: the vendored isomerisation witness meets the hypotheses. -/
example : (responseMatrix isomerisation unitRates unitRates unitComposition)ᵀ =
    responseMatrix isomerisation unitRates unitRates unitComposition :=
  massAction_onsager_reciprocity 2 1 isomerisation unitRates unitRates unitComposition
    reciprocity_modelAssumptions

/-- Known answer: its diagonal entry is the unit one-way flux. -/
example : responseMatrix isomerisation unitRates unitRates unitComposition 0 0 = 1 := by
  rw [responseMatrix_apply_detailedBalance reciprocity_modelAssumptions]
  norm_num [mono, isomerisation, unitRates, unitComposition]

/-- Known answer: the cycle has `L_AB = -5/12`. -/
example : responseMatrix monomolecularCycle ![2, 1, 1] (fun _ => 1)
    ![1 / 4, 5 / 12, 1 / 3] 0 1 = -(5 / 12) := by
  rw [responseMatrix_apply_fluxes]
  norm_num [mono, monomolecularCycle, Fin.sum_univ_three, Fin.prod_univ_three]

end Coelestis.Thermodynamics
