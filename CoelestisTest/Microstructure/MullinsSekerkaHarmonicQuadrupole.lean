import Coelestis.Microstructure.MullinsSekerkaHarmonicQuadrupole

/-! MK-12 · Nontrivial equatorial trace and the harmonic equation outside the sphere. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example : mullinsSekerkaQuadrupole 1 1 0 = -1 / 2 := by
  rw [(mullinsSekerka_quadrupole_trace 1 0 (by norm_num)).1]
  norm_num

example : mullinsSekerkaAxisLaplace (mullinsSekerkaQuadrupole 1) 2 0 = 0 :=
  mullinsSekerka_quadrupole_harmonic 1 2 0 (by norm_num)

/-- Known answer off the sphere and off the equator: `R = 2`, `r = 4`, `u = 1/2` gives
`(1/2)³ · (3/4 − 1)/2 = −1/64`. -/
example : mullinsSekerkaQuadrupole 2 4 (1 / 2) = -1 / 64 := by
  norm_num [mullinsSekerkaQuadrupole]

/-- Harmonicity at a generic point `R = 3`, `r = 5`, `u = 1/3`. -/
example : mullinsSekerkaAxisLaplace (mullinsSekerkaQuadrupole 3) 5 (1 / 3) = 0 :=
  mullinsSekerka_quadrupole_harmonic 3 5 (1 / 3) (by norm_num)

/-- Polar trace on a sphere of radius `2`: value `(3 − 1)/2 = 1` and radial slope `−3/2`. -/
example : mullinsSekerkaQuadrupole 2 2 1 = 1 ∧
    HasDerivAt (fun r => mullinsSekerkaQuadrupole 2 r 1) (-(3 / 2)) 2 := by
  obtain ⟨h1, h2⟩ := mullinsSekerka_quadrupole_trace 2 1 (by norm_num)
  refine ⟨by rw [h1]; norm_num, ?_⟩
  convert h2 using 1
  norm_num

end Coelestis.Microstructure
