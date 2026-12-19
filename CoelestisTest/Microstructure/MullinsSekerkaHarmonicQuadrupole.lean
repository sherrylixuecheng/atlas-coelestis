import Coelestis.Microstructure.MullinsSekerkaHarmonicQuadrupole

/-! MK-12 · Nontrivial equatorial trace and the harmonic equation outside the sphere. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example : mullinsSekerkaQuadrupole 1 1 0 = -1 / 2 := by
  rw [(mullinsSekerka_quadrupole_trace 1 0 (by norm_num)).1]
  norm_num

example : mullinsSekerkaAxisLaplace (mullinsSekerkaQuadrupole 1) 2 0 = 0 :=
  mullinsSekerka_quadrupole_harmonic 1 2 0 (by norm_num)

end Coelestis.Microstructure
