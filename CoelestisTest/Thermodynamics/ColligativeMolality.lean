import Coelestis.Thermodynamics.ColligativeMolality

open Coelestis.Thermodynamics

open Stoodfast.Chemistry

example : solventFractionMolality 2 1 = 1 / 3 := by norm_num [solventFractionMolality]

example : HasDerivAt (fun m => 2 - freezingPoint 3 4 2 (solventFractionMolality 5 m))
    15 0 := by
  convert freezing_depression_molality_slope
    (R := 3) (H := 4) (T := 2) (M := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) using 1 <;> norm_num

example : HasDerivAt (fun m => boilingPoint 3 4 2 (solventFractionMolality 5 m) - 2)
    15 0 := by
  convert boiling_elevation_molality_slope
    (R := 3) (H := 4) (T := 2) (M := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) using 1 <;> norm_num
