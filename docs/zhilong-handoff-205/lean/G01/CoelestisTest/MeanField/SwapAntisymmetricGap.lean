import Coelestis.MeanField.SwapAntisymmetricGap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # MF-09: two orbitals; the identity interaction gives pair value one. -/

set_option autoImplicit false

namespace CoelestisTest.MeanField

open Coelestis.MeanField QM.ManyBody Matrix

private def x : Fin 2 → ℂ := ![1, 0]
private def y : Fin 2 → ℂ := ![0, 1]

private theorem hx1 : star x ⬝ᵥ x = 1 := by
  simp [x, dotProduct, Pi.star_apply, Fin.sum_univ_two]

private theorem hy1 : star y ⬝ᵥ y = 1 := by
  simp [y, dotProduct, Pi.star_apply, Fin.sum_univ_two]

private theorem pair_norm :
    star (antisymmetricPair x y) ⬝ᵥ antisymmetricPair x y = 2 :=
  antisymmetricPair_norm hx1 hy1
    (by simp [x, y, dotProduct, Pi.star_apply, Fin.sum_univ_two])
    (by simp [x, y, dotProduct, Pi.star_apply, Fin.sum_univ_two])

/-- For `V = 1` the swap interaction is `-1`. -/
example : pairForm 1 (rankOne y - rankOne x) (rankOne y - rankOne x) = -1 := by
  rw [pairForm_swap_eq 1 hx1 hy1, one_mulVec, pair_norm]
  norm_num

private def P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]

private theorem energy_zero (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQQ : Q * Q = Q)
    (hTr : Q.trace = (1 : ℕ)) : hfEnergy 0 1 Q = 0 := by
  have h00 : Q 0 0 * Q 0 0 + Q 0 1 * Q 1 0 = Q 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQQ 0) 0
  have ht : Q 0 0 + Q 1 1 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using hTr
  have hpair : pairForm 1 Q Q = Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 := by
    simp [pairForm, Matrix.one_apply, Fin.sum_univ_two, Prod.mk.injEq]
    ring
  have hdet : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 0 := by
    linear_combination Q 0 0 * ht - h00
  simp [hfEnergy, hpair, hdet]

/-- All hypotheses of the gap theorem hold for `h = 0`, `V = 1`, one electron, with bound `1`. -/
example : 1 ≤ (star y ⬝ᵥ (fockMat 0 1 P *ᵥ y)).re - (star x ⬝ᵥ (fockMat 0 1 P *ᵥ x)).re := by
  have hPh : Pᴴ = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, conjTranspose_apply]
  have hIdem : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hTr : P.trace = (1 : ℕ) := by simp [P, Matrix.trace, Fin.sum_univ_two]
  have hx : Pᵀ *ᵥ x = x := by ext i; fin_cases i <;> simp [P, x, mulVec_diagonal]
  have hy : Pᵀ *ᵥ y = 0 := by ext i; fin_cases i <;> simp [P, y, mulVec_diagonal]
  refine hf_gap_of_antisymmetric_bound (N := 1) hPh hIdem hTr (fun Q _ hQQ hQt => ?_) hx hy
    hx1 hy1 (fun z _ => ?_)
  · rw [energy_zero P hIdem hTr, energy_zero Q hQQ hQt]
  · rw [one_mulVec, one_mul]

example : antisymmetricPair x y (0, 1) = 1 ∧ antisymmetricPair x y (1, 0) = -1 := by
  constructor <;> simp [antisymmetricPair, x, y]

end CoelestisTest.MeanField
