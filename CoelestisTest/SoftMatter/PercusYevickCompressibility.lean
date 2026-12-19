import Coelestis.SoftMatter.PercusYevickCompressibility

/-! Concrete checks for the hard-sphere compressibility route model. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

example : HasDerivAt (fun x : ℝ => x * (1 + x + x ^ 2) / (1 - x) ^ 3) 1 0 := by
  convert percusYevick_reduced_pressure 0 (by norm_num) using 1
  norm_num

example : (0 : ℝ) * (1 + 0 + 0 ^ 2) / (1 - 0) ^ 3 = 0 := by norm_num

end Coelestis.SoftMatter
