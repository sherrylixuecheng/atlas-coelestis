import Coelestis.CondensedMatter.LiebMattisUnequalTrimer

/-! # CD-22 · Unequal trimer with bonds `a = 3`, `b = 8`

Witness (W): `unequal_trimer_ground_spin_half` at the unequal positive bonds `a = 3`, `b = 8`.

Known answers (K): `√(a² - ab + b²) = √49 = 7`, so the top Laplacian eigenvalue is `18` and the
ground energy is `(a + b)/4 - 18/2 = -25/4`; the polarized basis vector `e₀` has energy
`(a + b)/4 = 11/4`, and the minority-spin vector `e₃` (middle site flipped) has energy
`11/4 - (a + b)/2 = -11/4`, which lies above the ground energy as the theorem requires.
-/

open Coelestis.CondensedMatter

private theorem laplaceTop_3_8 : unequalTrimerLaplaceTop 3 8 = 18 := by
  unfold unequalTrimerLaplaceTop
  have hs : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hs]

-- Known answer: the top eigenvalue of the weighted path Laplacian.
example : unequalTrimerLaplaceTop 3 8 = 18 := laplaceTop_3_8

-- Known answer: the polarized vector `e₀` has energy `(a + b)/4`.
example : unequalTrimerEnergy 3 8 (Pi.single 0 1) = 11 / 4 := by
  simp [unequalTrimerEnergy, trimerNormSq, Pi.single_apply]
  norm_num

-- Known answer: flipping the middle spin (`e₃`) gives `-11/4`.
example : unequalTrimerEnergy 3 8 (Pi.single 3 1) = -11 / 4 := by
  simp [unequalTrimerEnergy, trimerNormSq, Pi.single_apply]
  norm_num

-- Witness: the theorem at `a = 3`, `b = 8`, with the ground energy `-25/4` read off.
example :
    (∀ v, (-25 / 4 : ℝ) * trimerNormSq v ≤ unequalTrimerEnergy 3 8 v) ∧
      (∃ v : Fin 8 → ℝ, v ≠ 0 ∧ unequalTrimerEnergy 3 8 v = -25 / 4 * trimerNormSq v) ∧
      (∀ v, unequalTrimerEnergy 3 8 v = -25 / 4 * trimerNormSq v →
        trimerTotalSpinSq v = fun i => 3 / 4 * v i) := by
  have h := unequal_trimer_ground_spin_half 3 8 (by norm_num) (by norm_num)
  have he : ((3 : ℝ) + 8) / 4 - unequalTrimerLaplaceTop 3 8 / 2 = -25 / 4 := by
    rw [laplaceTop_3_8]; norm_num
  simp only [he] at h
  exact h

-- The ground energy bounds the concrete vector `e₃`.
example : (-25 / 4 : ℝ) * trimerNormSq (Pi.single 3 1) ≤
    unequalTrimerEnergy 3 8 (Pi.single 3 1) := by
  have h := (unequal_trimer_ground_spin_half 3 8 (by norm_num) (by norm_num)).1 (Pi.single 3 1)
  have he : ((3 : ℝ) + 8) / 4 - unequalTrimerLaplaceTop 3 8 / 2 = -25 / 4 := by
    rw [laplaceTop_3_8]; norm_num
  simpa only [he] using h
