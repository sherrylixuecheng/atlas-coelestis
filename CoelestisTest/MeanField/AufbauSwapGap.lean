import Mathlib.Data.Fin.VecNotation
import Coelestis.MeanField.AufbauSwapGap
import Mathlib.Tactic.NormNum

/-! # A two-orbital Hamiltonian with unit occupied–virtual splitting. -/
namespace CoelestisTest.MeanField

open Coelestis.MeanField QM.ManyBody Matrix
open scoped ComplexOrder

private def P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]

private def hSplit : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]

private def x : Fin 2 → ℂ := ![1, 0]
private def y : Fin 2 → ℂ := ![0, 1]

private theorem split_minimum (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hQh : Qᴴ = Q) (hQQ : Q * Q = Q) :
    hfEnergy hSplit 0 P ≤ hfEnergy hSplit 0 Q := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self Q
  rw [hQh, hQQ] at hp
  have hq : 0 ≤ (Q 1 1).re := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := 1))).1
  simpa [hfEnergy, pairForm, hSplit, P, Matrix.diagonal, Fin.sum_univ_two] using hq

example :
    0 - (pairForm 0 (rankOne y - rankOne x) (rankOne y - rankOne x)).re ≤
    (star y ⬝ᵥ (fockMat hSplit 0 P *ᵥ y)).re - (star x ⬝ᵥ (fockMat hSplit 0 P *ᵥ x)).re := by
  have h : Pᴴ = P := by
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
  exact hf_swap_gap (N := 1) (h := hSplit) (V := 0) h hIdem hTr
    (fun Q hQh hQQ _ ↦ split_minimum Q hQh hQQ) hx hy hx1 hy1

example : (star y ⬝ᵥ (fockMat hSplit 0 P *ᵥ y)).re -
    (star x ⬝ᵥ (fockMat hSplit 0 P *ᵥ x)).re = 1 := by
  norm_num [hSplit, P, x, y, fockMat, Matrix.diagonal, Matrix.mulVec, dotProduct,
    Pi.star_apply, Fin.sum_univ_two]

end CoelestisTest.MeanField
