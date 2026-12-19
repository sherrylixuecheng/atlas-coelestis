import Coelestis.Microstructure.MullinsSekerkaSectoralModes

/-! MK-12 · A non-axisymmetric degree-three mode with unit value and angular eigenvalue −12. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example : mullinsSekerkaSectoral 2 0 0 = 1 :=
  (mullinsSekerka_sectoral_periodic_normalized 2).2

example : mullinsSekerkaAngularLaplace (mullinsSekerkaSectoral 2) 0 0 = -12 := by
  rw [mullinsSekerka_sectoral_eigenvalue 2 (by norm_num) 0 0 (by norm_num),
    (mullinsSekerka_sectoral_periodic_normalized 2).2]
  norm_num

example : mullinsSekerkaSeparatedMode 2 1 (mullinsSekerkaSectoral 2) 2 0 0 = 1 / 16 := by
  rw [mullinsSekerkaSeparatedMode, (mullinsSekerka_sectoral_periodic_normalized 2).2]
  norm_num

end Coelestis.Microstructure
