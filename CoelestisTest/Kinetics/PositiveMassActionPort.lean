import Coelestis.Kinetics.PositiveMassActionPort

/-! # Unit parameters realize a positive unit catalytic flux. -/
namespace CoelestisTest.Kinetics

open Coelestis.Kinetics

example : (1 : ℝ) / 1 * (1 * 1) = 1 :=
  (positive_occupancy_local_port (u := 1) (B := 1) (t := 1) (E := 1) (J := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.2.1

example : (1 : ℝ) / 1 > 0 := by norm_num

end CoelestisTest.Kinetics
