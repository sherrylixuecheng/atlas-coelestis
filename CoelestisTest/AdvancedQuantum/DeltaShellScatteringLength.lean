import Coelestis.AdvancedQuantum.DeltaShellScatteringLength

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

example : (-1 : ℝ) * 2 + 2 = 0 := by
  have h := delta_shell_scattering_length 1 2 (-1) 2 (by norm_num) (by norm_num)
  simpa using h.2.2.2.2 (by norm_num)

end Coelestis.AdvancedQuantum
