import ComparatorChallenges.OnsagerReciprocity
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Onsager reciprocity of detailed-balanced mass-action networks (TH-16)

Theory: at a detailed-balanced composition `c` of a reversible mass-action network the response
matrix `L = -J diag c` equals the sum over reactions of the one-way flux times the outer square
of the reaction vector. It is therefore symmetric and positive semidefinite.
Assumptions: positive rate constants and composition, reactionwise detailed balance
(`ModelAssumptions`), as in the vendored FormalChem statement `Reciprocity`.
Results: the proof of `Reciprocity`, positive semidefiniteness, a counterexample on the
three-state cycle when only stationarity is kept, and a parallel-reaction example showing that
detailed balance is not necessary for symmetry.
Proof sketch: multiplying the monomial derivative by the coordinate gives exponent times monomial.
Not covered: macroscopic fluxes, magnetic fields and odd variables, the regression hypothesis.
Catalogue id: TH-16. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

open Matrix ComparatorChallenges.OnsagerReciprocity

/-- Euler's identity for one coordinate of a monomial. -/
theorem dmono_mul_coordinate {d : ℕ} (e : Fin d → ℕ) (c : Fin d → ℝ) (j : Fin d) :
    dmono e c j * c j = (e j : ℝ) * mono e c := by
  classical
  unfold dmono mono
  by_cases h : e j = 0
  · simp [h]
  · have hExp : (e j - 1) + 1 = e j := by omega
    rw [← Finset.mul_prod_erase Finset.univ (fun i => c i ^ e i) (Finset.mem_univ j)]
    calc
      ((e j : ℝ) * c j ^ (e j - 1)) * (∏ i ∈ Finset.univ.erase j, c i ^ e i) * c j =
          (e j : ℝ) * ((c j ^ (e j - 1) * c j) *
            (∏ i ∈ Finset.univ.erase j, c i ^ e i)) := by ring
      _ = _ := by rw [← pow_succ, hExp]

/-- The response matrix in terms of one-way fluxes, at any composition. -/
theorem responseMatrix_apply_fluxes {d n : ℕ} (N : ReversibleNetwork d n) (kf kb : Fin n → ℝ)
    (c : Fin d → ℝ) (i j : Fin d) :
    responseMatrix N kf kb c i j = ∑ r, ((N.target r i : ℝ) - N.source r i) *
      (kb r * mono (N.target r) c * N.target r j - kf r * mono (N.source r) c * N.source r j) := by
  simp only [responseMatrix, Matrix.neg_apply, Matrix.mul_diagonal, jacobian]
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show -(((N.target r i : ℝ) - N.source r i) *
      (kf r * dmono (N.source r) c j - kb r * dmono (N.target r) c j) * c j) =
      ((N.target r i : ℝ) - N.source r i) *
        (kb r * (dmono (N.target r) c j * c j) - kf r * (dmono (N.source r) c j * c j)) by ring]
  rw [dmono_mul_coordinate, dmono_mul_coordinate]
  ring

/-- At detailed balance the response matrix is a flux-weighted sum of outer squares. -/
theorem responseMatrix_apply_detailedBalance {d n : ℕ} {N : ReversibleNetwork d n}
    {kf kb : Fin n → ℝ} {c : Fin d → ℝ} (hModel : ModelAssumptions N kf kb c) (i j : Fin d) :
    responseMatrix N kf kb c i j = ∑ r, kf r * mono (N.source r) c *
      (((N.target r i : ℝ) - N.source r i) * ((N.target r j : ℝ) - N.source r j)) := by
  rw [responseMatrix_apply_fluxes]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← hModel.detailedBalance r]
  ring

/-- The vendored statement `Reciprocity` holds. -/
theorem massAction_onsager_reciprocity : Reciprocity := by
  intro d n N kf kb c hModel
  ext i j
  rw [Matrix.transpose_apply, responseMatrix_apply_detailedBalance hModel,
    responseMatrix_apply_detailedBalance hModel]
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-- The response matrix is positive semidefinite at detailed balance. -/
theorem massAction_response_nonneg {d n : ℕ} {N : ReversibleNetwork d n}
    {kf kb : Fin n → ℝ} {c : Fin d → ℝ} (hModel : ModelAssumptions N kf kb c) (v : Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * responseMatrix N kf kb c i j * v j := by
  let a (r : Fin n) (i : Fin d) : ℝ := v i * ((N.target r i : ℝ) - N.source r i)
  let w (r : Fin n) : ℝ := kf r * mono (N.source r) c
  simp_rw [responseMatrix_apply_detailedBalance hModel, Finset.mul_sum, Finset.sum_mul]
  have hRearrange : (∑ i : Fin d, ∑ j : Fin d, ∑ r : Fin n,
      v i * (kf r * mono (N.source r) c *
        (((N.target r i : ℝ) - N.source r i) * ((N.target r j : ℝ) - N.source r j))) * v j) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ r : Fin n, w r * (a r i * a r j) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro r hr
    dsimp [a, w]
    ring
  rw [hRearrange, Finset.sum_comm]
  -- Commute the reaction index to the outside and factor each outer square.
  rw [show (∑ j : Fin d, ∑ i : Fin d, ∑ r : Fin n, w r * (a r i * a r j)) =
      ∑ r : Fin n, ∑ j : Fin d, ∑ i : Fin d, w r * (a r i * a r j) by
    calc
      _ = (∑ j : Fin d, ∑ r : Fin n, ∑ i : Fin d, w r * (a r i * a r j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm]
  apply Finset.sum_nonneg
  intro r hr
  have hw : 0 ≤ w r := mul_nonneg (hModel.forwardRate_pos r).le
    (Finset.prod_nonneg fun i _ => pow_nonneg (hModel.equilibrium_pos i).le _)
  have hFactor :
      (∑ j : Fin d, ∑ i : Fin d, w r * (a r i * a r j)) =
        w r * (∑ i : Fin d, a r i)^2 := by
    calc
      _ = ∑ j : Fin d, (w r * ∑ i : Fin d, a r i) * a r j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [← Finset.mul_sum, mul_assoc, pow_two]
  rw [hFactor]
  exact mul_nonneg hw (sq_nonneg _)

/-- The monomolecular cycle `A ⇌ B ⇌ C ⇌ A`. -/
def monomolecularCycle : ReversibleNetwork 3 3 where
  source := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  target := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

/-- Counterexample: with forward constants `(2, 1, 1)` and backward constants `1`, the positive
composition `(1/4, 5/12, 1/3)` is stationary, and the response matrix is not symmetric. -/
theorem onsager_fails_without_detailedBalance :
    (∀ r, 0 < (![2, 1, 1] : Fin 3 → ℝ) r) ∧ Positive (![1 / 4, 5 / 12, 1 / 3] : Fin 3 → ℝ) ∧
      (∀ i, ∑ r, ((monomolecularCycle.target r i : ℝ) - monomolecularCycle.source r i) *
        ((![2, 1, 1] : Fin 3 → ℝ) r *
            mono (monomolecularCycle.source r) ![1 / 4, 5 / 12, 1 / 3] -
          1 * mono (monomolecularCycle.target r) ![1 / 4, 5 / 12, 1 / 3]) = 0) ∧
      (responseMatrix monomolecularCycle ![2, 1, 1] (fun _ => 1) ![1 / 4, 5 / 12, 1 / 3])ᵀ ≠
        responseMatrix monomolecularCycle ![2, 1, 1] (fun _ => 1) ![1 / 4, 5 / 12, 1 / 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    fin_cases r <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, mono, monomolecularCycle,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
  · intro hSym
    have hEntry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) hSym
    simp only [Matrix.transpose_apply, responseMatrix_apply_fluxes] at hEntry
    norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, mono, monomolecularCycle,
      Matrix.cons_val_zero, Matrix.cons_val_succ] at hEntry

/-- Two parallel isomerisations `A ⇌ B`. -/
def parallelIsomerisation : ReversibleNetwork 2 2 where
  source := fun _ => ![1, 0]
  target := fun _ => ![0, 1]

/-- Symmetry does not imply reactionwise detailed balance: parallel channels with constants
`(2, 1)` and `(1, 2)` at `c = (1, 1)`. -/
theorem symmetric_response_without_detailedBalance :
    (responseMatrix parallelIsomerisation ![2, 1] ![1, 2] (fun _ => 1))ᵀ =
        responseMatrix parallelIsomerisation ![2, 1] ![1, 2] (fun _ => 1) ∧
      ¬ ModelAssumptions parallelIsomerisation ![2, 1] ![1, 2] (fun _ => 1) := by
  constructor
  · ext i j
    simp only [Matrix.transpose_apply, responseMatrix_apply_fluxes]
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, mono, parallelIsomerisation,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
  · intro h
    have hb := h.detailedBalance 0
    norm_num [mono, Matrix.cons_val_zero] at hb

end Coelestis.Thermodynamics
