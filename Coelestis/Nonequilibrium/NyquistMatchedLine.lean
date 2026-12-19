import Mathlib.Tactic

/-!
# Nyquist noise from matched transmission-line power (NE-30)

In an ideal lossless single-mode line, the standing modes have density 2ℓ/u per unit
frequency and each directional component carries half of the energy at propagation speed u.
At thermal equilibrium, power per unit bandwidth absorbed by a matched resistor is the
one-way line power. The Thévenin voltage divides equally between source and matched load.
The result treats thermal energy per mode as input and uses a one-sided frequency spectrum.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

/-- Standing-mode density and one-way flux give the thermal power per unit bandwidth. -/
theorem nyquist_line_power (length speed energy : ℝ)
    (hLength : 0 < length) (hSpeed : 0 < speed) :
    (2 * length / speed) * (energy * speed / (2 * length)) = energy := by
  field_simp

/-- With resistance matching and thermal power balance, the open-circuit spectrum is 4Rε. -/
theorem nyquist_matched_open_circuit_spectrum
    (R length speed energy spectrum : ℝ)
    (hR : 0 < R) (hLength : 0 < length) (hSpeed : 0 < speed)
    (hBalance : (R / (R + R)) ^ 2 * spectrum / R =
      (2 * length / speed) * (energy * speed / (2 * length))) :
    spectrum = 4 * R * energy := by
  rw [nyquist_line_power length speed energy hLength hSpeed] at hBalance
  have hDivider : R / (R + R) = 1 / 2 := by field_simp; ring
  rw [hDivider] at hBalance
  have h := (div_eq_iff hR.ne').mp hBalance
  linarith

end Coelestis.Nonequilibrium
