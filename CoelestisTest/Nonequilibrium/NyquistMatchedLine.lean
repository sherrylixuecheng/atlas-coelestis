import Coelestis.Nonequilibrium.NyquistMatchedLine

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

example :
    ((3 : ℝ) / (3 + 3)) ^ 2 * 24 / 3 = (2 * (5 : ℝ) / 7) * (2 * 7 / (2 * 5)) := by
  norm_num

example (spectrum : ℝ)
    (h : ((3 : ℝ) / (3 + 3)) ^ 2 * spectrum / 3 =
      (2 * (5 : ℝ) / 7) * (2 * 7 / (2 * 5))) : spectrum = 24 := by
  have hs := nyquist_matched_open_circuit_spectrum 3 5 7 2 spectrum
    (by norm_num) (by norm_num) (by norm_num) h
  norm_num at hs
  exact hs

end Coelestis.Nonequilibrium
