import Coelestis.Microstructure.CahnHilliardCellInterpolation

open Coelestis.Microstructure

example : chQuarticWell (-1) = 0 ∧ chQuarticWell 1 = 0 ∧ chQuarticWell 0 = 1 := by
  norm_num [chQuarticWell]

example : (1 : ℝ) ≤ (1/81) * 81 :=
  ch_cell_interpolation_arithmetic (D := 27) (M := 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (∫ x in (0 : ℝ)..1, (∫ _ in (0 : ℝ)..x, (1 : ℝ)) ^ 2) ≤
    (1 : ℝ) ^ 2 * ∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ 2 :=
  ch_cell_primitive_mass zero_lt_one (fun _ => 1) continuous_const
