import Coelestis.Microstructure.MullinsSekerkaSeparatedHarmonics

/-! MK-12 · Radius-one exterior mode values and degree-three normal trace. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example : mullinsSekerkaSeparatedMode 2 1 (fun u _ => (5 * u ^ 3 - 3 * u) / 2) 2 1 0 =
    1 / 16 := by
  norm_num [mullinsSekerkaSeparatedMode]

example : HasDerivAt
    (fun r => mullinsSekerkaSeparatedMode 2 1 (fun u _ => (5 * u ^ 3 - 3 * u) / 2) r 1 0)
    (-4) 1 := by
  have h := (mullinsSekerka_separated_trace 2 1 1 0
    (fun u _ => (5 * u ^ 3 - 3 * u) / 2) one_pos).2.2
  norm_num at h ⊢
  exact h

end Coelestis.Microstructure
