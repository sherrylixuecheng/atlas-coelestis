import Coelestis.QuantumFieldTheory.CasimirTransverseSpectrum

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example :
    Tendsto (plateTransverseRelativeEnergy 1 1 1 1) (𝓝[>] (0 : ℝ))
      (𝓝 (-Real.pi^2 / 720)) := by
  simpa using plate_transverse_regulator_limit 1 1 1 1 (by norm_num)

end Coelestis.QuantumFieldTheory
