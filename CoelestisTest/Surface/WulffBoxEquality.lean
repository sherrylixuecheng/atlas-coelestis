import Coelestis.Surface.WulffBoxEquality

/-! # SF-13 · Box Wulff equality case: known answers and non-vacuity

Wulff box `W = [0, 1]³` (unit cube, `|W| = 1`).
Known answers: the cube `[1, 3]³` has `|K| = 8 = 2³ |W|` and `P_W(K) = 12 = 3 · 2² · |W|`, so by
`box_wulff_eq_iff` it is a translate of `2 • W`; the box `[0,1] × [0,2] × [0,1/2]` has volume
`1` and perimeter `7/2 ≠ 3`, so it is not a translate of `W`.
Non-vacuity: the translate `[1, 2]³` satisfies every hypothesis of `box_wulff_unique`.
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped Pointwise

namespace Coelestis.Surface

private lemma unitCube_le' : (0 : Fin 3 → ℝ) ≤ 1 := fun _ => zero_le_one

private lemma unitCube_volume' : (volume (Icc (0 : Fin 3 → ℝ) 1)).toReal = 1 := by
  rw [Real.volume_Icc_pi_toReal unitCube_le', Fin.prod_univ_three]
  simp

private lemma bigCube_lt : ∀ i, (1 : Fin 3 → ℝ) i < (3 : Fin 3 → ℝ) i := by
  intro i; norm_num

private lemma bigCube_volume :
    (volume (Icc (1 : Fin 3 → ℝ) 3)).toReal = (2 : ℝ) ^ 3 * (volume (Icc (0 : Fin 3 → ℝ) 1)).toReal := by
  rw [Real.volume_Icc_pi_toReal fun i => (bigCube_lt i).le, Fin.prod_univ_three, unitCube_volume']
  norm_num

-- Known answer: `P_W([1, 3]³) = 12`.
example : boxWulffPerimeter (Icc (0 : Fin 3 → ℝ) 1) 1 3 = 12 := by
  rw [boxWulffPerimeter_Icc unitCube_le']
  norm_num

-- Known answer: equality holds, so `[1, 3]³` is a translate of `2 • [0, 1]³`.
example : ∃ c : Fin 3 → ℝ, Icc (1 : Fin 3 → ℝ) 3 = {c} + (2 : ℝ) • Icc (0 : Fin 3 → ℝ) 1 :=
  (box_wulff_eq_iff bigCube_lt unitCube_le' two_pos bigCube_volume).mp (by
    rw [boxWulffPerimeter_Icc unitCube_le', unitCube_volume']
    norm_num)

private noncomputable def flatBox' : Fin 3 → ℝ := ![1, 2, 1 / 2]

private lemma flatBox'_pos : ∀ i, (0 : Fin 3 → ℝ) i < flatBox' i := by
  intro i; fin_cases i <;> simp [flatBox']

private lemma flatBox'_volume :
    (volume (Icc (0 : Fin 3 → ℝ) flatBox')).toReal =
      (1 : ℝ) ^ 3 * (volume (Icc (0 : Fin 3 → ℝ) 1)).toReal := by
  rw [Real.volume_Icc_pi_toReal fun i => (flatBox'_pos i).le, Fin.prod_univ_three,
    unitCube_volume']
  simp [flatBox']

-- Known answer: the box `[0,1] × [0,2] × [0,1/2]` of volume `1` is not a translate of `W`.
example : ¬ ∃ c : Fin 3 → ℝ, Icc (0 : Fin 3 → ℝ) flatBox' = {c} + (1 : ℝ) • Icc (0 : Fin 3 → ℝ) 1 := by
  rw [← box_wulff_eq_iff flatBox'_pos unitCube_le' one_pos flatBox'_volume,
    boxWulffPerimeter_Icc unitCube_le', unitCube_volume']
  simp [flatBox']
  norm_num

private lemma shiftCube_lt : ∀ i, (1 : Fin 3 → ℝ) i < (2 : Fin 3 → ℝ) i := by
  intro i; norm_num

-- Non-vacuity: the translate `[1, 2]³` satisfies every hypothesis of `box_wulff_unique`.
example : ∃ c : Fin 3 → ℝ, Icc (1 : Fin 3 → ℝ) 2 = {c} + Icc (0 : Fin 3 → ℝ) 1 :=
  box_wulff_unique shiftCube_lt unitCube_le'
    (by
      rw [Real.volume_Icc_pi_toReal fun i => (shiftCube_lt i).le, Fin.prod_univ_three,
        unitCube_volume']
      norm_num)
    (by
      rw [boxWulffPerimeter_Icc unitCube_le', boxWulffPerimeter_Icc unitCube_le']
      norm_num)

end Coelestis.Surface
