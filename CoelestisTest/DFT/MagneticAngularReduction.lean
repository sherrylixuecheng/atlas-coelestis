import Coelestis.DFT.MagneticAngularReduction
import Mathlib.Tactic.NormNum

/-! # Constant angular mode at nonzero magnetic angular potential. -/
namespace CoelestisTest.DFT

open Coelestis.DFT

example : magneticAngular 2 1 (magneticAngular 2 1 (magneticAngularWave 0)) 0 = 4 := by
  have h := congrFun (magnetic_angular_sector_sq 0 2 1 (by norm_num)) 0
  norm_num [magneticAngularWave] at h
  exact h

end CoelestisTest.DFT
