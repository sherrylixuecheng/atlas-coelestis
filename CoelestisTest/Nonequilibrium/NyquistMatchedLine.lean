import Coelestis.Nonequilibrium.NyquistMatchedLine

/-! Tests for NE-30 (Nyquist noise from matched transmission-line power), with resistance
`R = 3`, line length 5, propagation speed 7 and thermal energy per mode 2. -/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

/-- Known answer: the balance equation is satisfied by the open-circuit spectrum `24`. -/
example :
    ((3 : ℝ) / (3 + 3)) ^ 2 * 24 / 3 = (2 * (5 : ℝ) / 7) * (2 * 7 / (2 * 5)) := by
  norm_num

/-- `nyquist_line_power` on the concrete line: mode density times one-way flux is `ε = 2`. -/
example : (2 * (5 : ℝ) / 7) * (2 * 7 / (2 * 5)) = 2 :=
  nyquist_line_power 5 7 2 (by norm_num) (by norm_num)

/-- `nyquist_matched_open_circuit_spectrum` with all hypotheses discharged, including the
power balance at the spectrum `24 = 4 R ε`. -/
example : (24 : ℝ) = 4 * 3 * 2 :=
  nyquist_matched_open_circuit_spectrum 3 5 7 2 24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The balance equation determines the spectrum. -/
example (spectrum : ℝ)
    (h : ((3 : ℝ) / (3 + 3)) ^ 2 * spectrum / 3 =
      (2 * (5 : ℝ) / 7) * (2 * 7 / (2 * 5))) : spectrum = 24 := by
  have hs := nyquist_matched_open_circuit_spectrum 3 5 7 2 spectrum
    (by norm_num) (by norm_num) (by norm_num) h
  norm_num at hs
  exact hs

end Coelestis.Nonequilibrium
