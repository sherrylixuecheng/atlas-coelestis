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
Catalogue id: TH-16. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

open Matrix ComparatorChallenges.OnsagerReciprocity

/-- Euler's identity for one coordinate of a monomial. -/
theorem dmono_mul_coordinate {d : ℕ} (e : Fin d → ℕ) (c : Fin d → ℝ) (j : Fin d) :
    dmono e c j * c j = (e j : ℝ) * mono e c := by
  sorry

/-- The response matrix in terms of one-way fluxes, at any composition. -/
theorem responseMatrix_apply_fluxes {d n : ℕ} (N : ReversibleNetwork d n) (kf kb : Fin n → ℝ)
    (c : Fin d → ℝ) (i j : Fin d) :
    responseMatrix N kf kb c i j = ∑ r, ((N.target r i : ℝ) - N.source r i) *
      (kb r * mono (N.target r) c * N.target r j - kf r * mono (N.source r) c * N.source r j) := by
  sorry

/-- At detailed balance the response matrix is a flux-weighted sum of outer squares. -/
theorem responseMatrix_apply_detailedBalance {d n : ℕ} {N : ReversibleNetwork d n}
    {kf kb : Fin n → ℝ} {c : Fin d → ℝ} (hModel : ModelAssumptions N kf kb c) (i j : Fin d) :
    responseMatrix N kf kb c i j = ∑ r, kf r * mono (N.source r) c *
      (((N.target r i : ℝ) - N.source r i) * ((N.target r j : ℝ) - N.source r j)) := by
  sorry

/-- The vendored statement `Reciprocity` holds. -/
theorem massAction_onsager_reciprocity : Reciprocity := by
  sorry

/-- The response matrix is positive semidefinite at detailed balance. -/
theorem massAction_response_nonneg {d n : ℕ} {N : ReversibleNetwork d n}
    {kf kb : Fin n → ℝ} {c : Fin d → ℝ} (hModel : ModelAssumptions N kf kb c) (v : Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * responseMatrix N kf kb c i j * v j := by
  sorry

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
  sorry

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
  sorry

end Coelestis.Thermodynamics
