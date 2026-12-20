import Mathlib
/-! CP-11 conditional bridge from a uniform infrared magnetization limit to
vanishing order parameter. Reference: Mermin--Wagner (1966), Hohenberg (1967). -/
set_option autoImplicit false
open Filter Topology
namespace Coelestis.CriticalPhenomena
 theorem mermin_wagner_order_parameter_zero_of_abs_limit
    (m : ℕ → ℝ) (M : ℝ) (hm : Tendsto m atTop (𝓝 M))
    (habs : Tendsto (fun N => |m N|) atTop (𝓝 0)) : M = 0 := by
  have hM : Tendsto (fun N => |m N|) atTop (𝓝 |M|) := by simpa using hm.abs
  have : |M| = 0 := tendsto_nhds_unique hM habs
  exact abs_eq_zero.mp this
end Coelestis.CriticalPhenomena
