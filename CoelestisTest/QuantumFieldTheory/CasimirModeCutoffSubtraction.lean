import Coelestis.QuantumFieldTheory.CasimirModeCutoffSubtraction

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example : (∫ s in Ioi 0, plateCutoffWeight 2 s) = 3 := by
  norm_num [plate_cutoff_bulk 2 (by norm_num)]

example : Tendsto (plateRegulatedEnergy 1 1 1 1) (𝓝[>] (0 : ℝ))
    (𝓝 (-Real.pi^2 / 720)) := by
  simpa using plate_electromagnetic_cutoff_limit 1 1 1 1 (by norm_num)

end Coelestis.QuantumFieldTheory
