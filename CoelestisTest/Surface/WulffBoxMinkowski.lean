import Coelestis.Surface.WulffBoxMinkowski

/-! # SF-13 · Box Minkowski variation: known answers and non-vacuity

Known answers: the support function of the unit cube in the direction `e₀` is `1` and in
`-e₀` is `0`; the anisotropic perimeter of the unit cube with respect to itself is
`3 = 3 |W|` (the equality case of the Wulff comparison); the parallel volume of the unit cube
expanded by itself is `(1 + t)³`. Non-vacuity: the competitor box `[0,1] × [0,2] × [0,1/2]`
has the same volume `1` as the unit cube, all hypotheses of `wulff_box_of_minkowski` hold,
and its perimeter is `7/2 ≥ 3`.
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped Pointwise

namespace Coelestis.Surface

private lemma unitCube_le : (0 : Fin 3 → ℝ) ≤ 1 := fun _ => zero_le_one

-- Known answer: support function of the unit cube in the directions `±e₀`.
example : wulffSupport (Icc (0 : Fin 3 → ℝ) 1) (Pi.single 0 1) = 1 :=
  wulffSupport_Icc_single unitCube_le 0

example : wulffSupport (Icc (0 : Fin 3 → ℝ) 1) (-Pi.single 0 1) = 0 := by
  rw [wulffSupport_Icc_neg_single unitCube_le 0]; simp

-- Known answer: `P_W(W) = 3 |W| = 3` for the unit cube.
example : boxWulffPerimeter (Icc (0 : Fin 3 → ℝ) 1) 0 1 = 3 := by
  simp only [boxWulffPerimeter, wulffSupport_Icc_single unitCube_le,
    wulffSupport_Icc_neg_single unitCube_le]
  norm_num

-- Known answer: the unit cube expanded by itself has parallel volume `(1 + t)³`.
example (t : ℝ) (ht : 0 ≤ t) :
    (volume (Icc (0 : Fin 3 → ℝ) 1 + t • Icc (0 : Fin 3 → ℝ) 1)).toReal = (1 + t) ^ 3 := by
  rw [box_parallelVolume ht unitCube_le unitCube_le, Fin.prod_univ_three]
  simp only [Pi.one_apply, Pi.zero_apply]
  ring

private noncomputable def flatBox : Fin 3 → ℝ := ![1, 2, 1 / 2]

private lemma flatBox_pos : ∀ i, (0 : Fin 3 → ℝ) i < flatBox i := by
  intro i; fin_cases i <;> simp [flatBox]

private lemma flatBox_volume : (volume (Icc (0 : Fin 3 → ℝ) flatBox)).toReal = 1 := by
  rw [Real.volume_Icc_pi_toReal fun i => (flatBox_pos i).le, Fin.prod_univ_three]
  simp [flatBox]

private lemma unitCube_volume : (volume (Icc (0 : Fin 3 → ℝ) 1)).toReal = 1 := by
  rw [Real.volume_Icc_pi_toReal unitCube_le, Fin.prod_univ_three]
  simp

-- Non-vacuity: a non-cubic competitor of the same volume satisfies every hypothesis.
example : 3 * (volume (Icc (0 : Fin 3 → ℝ) flatBox)).toReal ≤
    boxWulffPerimeter (Icc (0 : Fin 3 → ℝ) 1) 0 flatBox :=
  wulff_box_of_minkowski flatBox_pos unitCube_le (unitCube_volume.trans flatBox_volume.symm)

-- Known answer: its perimeter is `7/2`.
example : boxWulffPerimeter (Icc (0 : Fin 3 → ℝ) 1) 0 flatBox = 7 / 2 := by
  simp only [boxWulffPerimeter, wulffSupport_Icc_single unitCube_le,
    wulffSupport_Icc_neg_single unitCube_le]
  simp [flatBox]; norm_num

-- Brunn–Minkowski for this pair at `t = 1`: `(1 + 1)³ ≤ |K + W|`.
example : (1 + 1 * 1 : ℝ) ^ 3 ≤
    (volume (Icc (0 : Fin 3 → ℝ) flatBox + (1 : ℝ) • Icc (0 : Fin 3 → ℝ) 1)).toReal :=
  box_brunnMinkowski (α := 1) (β := 1) zero_le_one (fun i => (flatBox_pos i).le) unitCube_le
    (by rw [flatBox_volume]; norm_num) (by rw [unitCube_volume]; norm_num)

end Coelestis.Surface
