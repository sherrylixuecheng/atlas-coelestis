import Coelestis.AdvancedQuantum.RobinLevinson

/-! QA-39 checks: an attractive boundary supports a decaying mode, the positive-energy phase at
a = k = 1 is π/4, and the zero-energy phase distinguishes all three boundary cases. -/

open Filter
open scoped Topology

namespace Coelestis.AdvancedQuantum.RobinLevinsonTest

example : deriv (robinDecayMode 1) 0 = -(1 : ℝ) * robinDecayMode 1 0 := by
  apply (robin_decayMode_characterization 1 1 one_pos).2.2.mpr
  norm_num [robinDecayRates]

example : robinPhase 1 1 = Real.pi / 4 := by
  simp [robinPhase, Real.arctan_one]

example : Tendsto (robinPhase 1) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  convert (robin_levinson_phase_count 1).2.1 using 1
  norm_num [robinDecayRates, Finset.filter_singleton]
  ring

example : Tendsto (robinPhase (-1)) (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) := by
  convert (robin_levinson_phase_count (-1)).2.1 using 1
  norm_num [robinDecayRates, Finset.filter_singleton]
  ring

example : Tendsto (robinPhase 0) (𝓝[>] 0) (𝓝 0) := by
  simpa [robinDecayRates, Finset.filter_singleton] using (robin_levinson_phase_count 0).2.1

end Coelestis.AdvancedQuantum.RobinLevinsonTest
