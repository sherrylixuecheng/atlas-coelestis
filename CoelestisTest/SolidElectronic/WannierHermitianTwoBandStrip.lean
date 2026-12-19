import Coelestis.SolidElectronic.WannierHermitianTwoBandStrip

/-! # BS-10 · Purely imaginary off-diagonal coupling opens a gap -/

open Coelestis.SolidElectronic Complex

example : (((fun _ : ℂ => 0) (0 : ℝ)) ^ 2 + I *
    wannierHermitianReflection (fun _ => I) (0 : ℝ)).re = 1 := by
  norm_num [wannierHermitianReflection, Complex.mul_re]
