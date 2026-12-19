import Coelestis.Thermodynamics.ThirdLawCooling

/-!
TH-23 known answer and non-vacuity check. A single bath state at energy zero
and the identity operation preserve the input Gibbs populations.
-/

namespace CoelestisTest.Thermodynamics

open Coelestis.Thermodynamics

private noncomputable def identityTransition : Matrix (Bool × Fin 1) (Bool × Fin 1) ℝ := 1

private theorem identityTransition_valid : IsCoolingTransition identityTransition := by
  have hUnitary : (1 : Matrix (Bool × Fin 1) (Bool × Fin 1) ℂ) ∈
      Matrix.unitaryGroup (Bool × Fin 1) ℂ := Submonoid.one_mem _
  have hWeights : (Matrix.of fun y x => Complex.normSq
      ((1 : Matrix (Bool × Fin 1) (Bool × Fin 1) ℂ) y x)) = identityTransition := by
    apply Matrix.ext
    intro y x
    simp only [identityTransition, Matrix.of_apply, Matrix.one_apply, apply_ite Complex.normSq,
      Complex.normSq_zero, Complex.normSq_one]
  rw [← hWeights]
  exact coolingTransition_of_unitary 1 hUnitary

private theorem identityPopulation :
    coolingExcitedPopulation 1 1 (fun _ : Fin 1 => 0) identityTransition =
      Real.exp (-1) / (1 + Real.exp (-1)) := by
  norm_num [coolingExcitedPopulation, coolingPartition, coolingGibbsWeight,
    identityTransition, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.sum_univ_one, add_comm]

/-- The one-state bath attains the population floor for the identity operation. -/
example :
    coolingExcitedPopulation 1 1 (fun _ : Fin 1 => 0) identityTransition =
      coolingPopulationFloor 1 1 0 (fun _ : Fin 1 => 0) := by
  rw [identityPopulation]
  norm_num [coolingPopulationFloor, coolingPartition, coolingGibbsWeight,
    Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.sum_univ_one, add_comm]

/-- A positive input and output temperature and a valid transition satisfy all hypotheses. -/
example :
    1 / (-Real.log (coolingPopulationFloor 1 1 0 (fun _ : Fin 1 => 0))) ≤ 1 := by
  apply coolingTemperature_ge_of_gibbs (E := fun _ : Fin 1 => 0)
    (P := identityTransition) (T := 1) <;>
    first | exact identityTransition_valid | intro; norm_num | norm_num [identityPopulation]

end CoelestisTest.Thermodynamics
