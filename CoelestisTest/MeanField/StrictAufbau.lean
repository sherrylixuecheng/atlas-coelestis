import Mathlib.Data.Fin.VecNotation
import Coelestis.MeanField.StrictAufbau
import Mathlib.Tactic.NormNum

/-!
# Tests for MF-09 · strict Aufbau gap

Two orbitals, one electron, `h = diag(0, 1)`, and the identity interaction
`V = 1` on the pair space (positive definite on every pair amplitude).

1. **Known answer**: `pairWedge e₁ e₀ = (0, 1, -1, 0)` on the pairs
   `(0,0), (0,1), (1,0), (1,1)`, with `⟨ψ, ψ⟩ = 2`.
2. **Non-vacuity**: `P = diag(1, 0)` minimizes `E_HF` over rank-one projections
   (for a rank-one projection `pairForm 1 Q Q = det Q = 0`), so every
   hypothesis of `hf_strict_aufbau` holds.
-/

namespace CoelestisTest.MeanField.StrictAufbauTest

open Coelestis.MeanField QM.ManyBody Matrix
open scoped ComplexOrder

private def P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
private def hSplit : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]
private def x : Fin 2 → ℂ := ![1, 0]
private def y : Fin 2 → ℂ := ![0, 1]

/-- Test 1: the antisymmetrized pair of the swap. -/
example : pairWedge y x (0, 1) = -1 ∧ pairWedge y x (1, 0) = 1 ∧
    pairWedge y x (0, 0) = 0 ∧ pairWedge y x (1, 1) = 0 := by
  simp [pairWedge, x, y]

/-- The identity interaction is positive definite on pair amplitudes. -/
private theorem identity_pair_pos (ψ : Fin 2 × Fin 2 → ℂ) (hψ : ψ ≠ 0) :
    0 < (star ψ ⬝ᵥ ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) *ᵥ ψ)).re := by
  rw [one_mulVec]
  obtain ⟨hRe, hIm⟩ := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg ψ)
  refine hRe.lt_of_ne fun hZero => hψ (dotProduct_star_self_eq_zero.mp ?_)
  exact Complex.ext hZero.symm hIm.symm

/-- For a rank-one projection of `ℂ²`, `pairForm 1 Q Q = det Q = 0`. -/
private theorem pairForm_one_rankOne (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQQ : Q * Q = Q)
    (hQtr : Q.trace = (1 : ℕ)) :
    pairForm 1 Q Q = 0 := by
  have h00 : Q 0 0 * Q 0 0 + Q 0 1 * Q 1 0 = Q 0 0 := by
    have := congrFun (congrFun hQQ 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hTr : Q 0 0 + Q 1 1 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using hQtr
  have hDet : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 0 := by
    linear_combination Q 0 0 * hTr - h00
  have hForm : pairForm 1 Q Q = Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 := by
    simp [pairForm, Matrix.one_apply, Fin.sum_univ_two]
    ring
  rw [hForm, hDet]

private theorem split_minimum (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hQh : Qᴴ = Q) (hQQ : Q * Q = Q) (hQtr : Q.trace = (1 : ℕ)) :
    hfEnergy hSplit 1 P ≤ hfEnergy hSplit 1 Q := by
  have hPP : P * P = P := by
    rw [P, diagonal_mul_diagonal]
    congr
    funext i
    fin_cases i <;> simp
  have hPtr : P.trace = (1 : ℕ) := by simp [P, Matrix.trace, Fin.sum_univ_two]
  have hp := Matrix.posSemidef_conjTranspose_mul_self Q
  rw [hQh, hQQ] at hp
  have hq : 0 ≤ (Q 1 1).re := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := 1))).1
  unfold hfEnergy
  rw [pairForm_one_rankOne Q hQQ hQtr, pairForm_one_rankOne P hPP hPtr]
  simpa [hSplit, P, Matrix.diagonal, Fin.sum_univ_two] using hq

/-- Test 2: all hypotheses hold, so the occupied level `0` lies strictly below
the virtual level. -/
example : (star x ⬝ᵥ (fockMat hSplit 1 P *ᵥ x)).re <
    (star y ⬝ᵥ (fockMat hSplit 1 P *ᵥ y)).re := by
  have hPh : Pᴴ = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, conjTranspose_apply]
  have hIdem : P * P = P := by
    rw [P, diagonal_mul_diagonal]
    congr
    funext i
    fin_cases i <;> simp
  have hTr : P.trace = (1 : ℕ) := by simp [P, Matrix.trace, Fin.sum_univ_two]
  have hx : Pᵀ *ᵥ x = x := by ext i; fin_cases i <;> simp [P, x, mulVec_diagonal]
  have hy : Pᵀ *ᵥ y = 0 := by ext i; fin_cases i <;> simp [P, y, mulVec_diagonal]
  have hx1 : star x ⬝ᵥ x = 1 := by simp [x, dotProduct, Pi.star_apply, Fin.sum_univ_two]
  have hy1 : star y ⬝ᵥ y = 1 := by simp [y, dotProduct, Pi.star_apply, Fin.sum_univ_two]
  exact hf_strict_aufbau (N := 1) (h := hSplit) (V := 1)
    (fun ψ _ hψ => identity_pair_pos ψ hψ) hPh hIdem hTr
    (fun Q hQh hQQ hQtr => split_minimum Q hQh hQQ hQtr) hx hy hx1 hy1

end CoelestisTest.MeanField.StrictAufbauTest
