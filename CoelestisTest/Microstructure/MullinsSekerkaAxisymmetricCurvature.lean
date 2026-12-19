import Coelestis.Microstructure.MullinsSekerkaAxisymmetricCurvature

/-! # Unit sphere and quadrupole shape derivative. -/
set_option autoImplicit false
namespace Coelestis.Microstructure

example : axisymmetricRadialCurvature 1 0 0 0 = 2 := by
  norm_num [axisymmetricRadialCurvature]

example : HasDerivAt (fun t => axisymmetricRadialCurvature (1 + t) 0 (-6 * t) 0) 4 0 := by
  convert mullinsSekerka_axisymmetric_mode_curvature 1 1 0 (-6) 0 6
    (by norm_num) (by norm_num) using 1 <;>
    first | (norm_num; done) | (funext t; congr 1 <;> ring)

end Coelestis.Microstructure
