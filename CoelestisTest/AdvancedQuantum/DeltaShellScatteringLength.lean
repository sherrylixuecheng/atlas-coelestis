import Coelestis.AdvancedQuantum.DeltaShellScatteringLength

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

example : (-1 : ℝ) * 2 + 2 = 0 := by
  have h := delta_shell_scattering_length 1 2 (-1) 2 (by norm_num) (by norm_num)
  simpa using h.2.2.2.2 (by norm_num)

end Coelestis.AdvancedQuantum

open Coelestis.AdvancedQuantum

-- a = 2, g = 3/4: c = 1 - g a = -1/2, d = g a² = 3; the scattering length is
-- -g a²/(1 - g a) = 6 (hand-computed), and it is the unique zero of c r + d.
example : ∃! r : ℝ, (-1 / 2 : ℝ) * r + 3 = 0 := by
  have h := delta_shell_scattering_length 2 (3 / 4) (-1 / 2) 3 (by norm_num) (by norm_num)
  exact h.2.2.2.1 (by norm_num)
