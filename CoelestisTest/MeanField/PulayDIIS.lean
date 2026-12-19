import Coelestis.MeanField.PulayDIIS
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # DIIS with opposite and repeated residuals -/

open scoped BigOperators

namespace CoelestisTest.MeanField

open Coelestis.MeanField

set_option autoImplicit false

private noncomputable def oppositeResiduals : Fin 2 → ℝ := ![1, -1]
private noncomputable def midpointCoeffs : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private theorem opposite_affineIndependent : AffineIndependent ℝ oppositeResiduals := by
  apply (affineIndependent_iff_of_fintype ℝ oppositeResiduals).mpr
  intro coeff hSum hMix i
  rw [Finset.weightedVSub_eq_linear_combination _ hSum] at hMix
  simp [Fin.sum_univ_two] at hSum
  simp [oppositeResiduals, Fin.sum_univ_two, smul_eq_mul] at hMix
  fin_cases i
  · change coeff 0 = 0
    linarith
  · change coeff 1 = 0
    linarith

private theorem midpoint_solves :
    IsDIISSolution oppositeResiduals (midpointCoeffs, 0) := by
  constructor
  · funext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, diisGram, Real.inner_apply, Fin.sum_univ_two,
        oppositeResiduals, midpointCoeffs]
  · norm_num [Fin.sum_univ_two, midpointCoeffs]

example : ∃! solution, IsDIISSolution oppositeResiduals solution :=
  diis_existsUnique_solution oppositeResiduals opposite_affineIndependent

example (solution : (Fin 2 → ℝ) × ℝ) (hSolution : IsDIISSolution oppositeResiduals solution) :
    solution = (midpointCoeffs, 0) := by
  obtain ⟨uniqueSol, _, hUnique⟩ :=
    diis_existsUnique_solution oppositeResiduals opposite_affineIndependent
  exact (hUnique solution hSolution).trans (hUnique _ midpoint_solves).symm

example : diisMix oppositeResiduals midpointCoeffs = 0 := by
  norm_num [diisMix, Fin.sum_univ_two, smul_eq_mul, oppositeResiduals, midpointCoeffs]

-- Repeated unit residuals admit two distinct solutions with multiplier one.
example : ¬ ∃! solution, IsDIISSolution (fun _ : Fin 2 => (1 : ℝ)) solution := by
  intro h
  obtain ⟨uniqueSol, _, hUnique⟩ := h
  let left : (Fin 2 → ℝ) × ℝ := (![1, 0], 1)
  let right : (Fin 2 → ℝ) × ℝ := (![0, 1], 1)
  have hLeft : IsDIISSolution (fun _ : Fin 2 => (1 : ℝ)) left := by
    constructor
    · funext i
      norm_num [left, Matrix.mulVec, dotProduct, diisGram, Real.inner_apply, Fin.sum_univ_two]
    · norm_num [left, Fin.sum_univ_two]
  have hRight : IsDIISSolution (fun _ : Fin 2 => (1 : ℝ)) right := by
    constructor
    · funext i
      norm_num [right, Matrix.mulVec, dotProduct, diisGram, Real.inner_apply, Fin.sum_univ_two]
    · norm_num [right, Fin.sum_univ_two]
  have hCoeffs := congrArg (fun p : (Fin 2 → ℝ) × ℝ => p.1 0)
    ((hUnique left hLeft).trans (hUnique right hRight).symm)
  norm_num [left, right] at hCoeffs

end CoelestisTest.MeanField
