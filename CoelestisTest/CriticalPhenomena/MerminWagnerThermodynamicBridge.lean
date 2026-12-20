import Coelestis.CriticalPhenomena.MerminWagnerThermodynamicBridge
namespace Coelestis.CriticalPhenomena
example (m : ℕ → ℝ) (M : ℝ) (hm : Tendsto m atTop (𝓝 M))
    (habs : Tendsto (fun N => |m N|) atTop (𝓝 0)) : M = 0 :=
  mermin_wagner_order_parameter_zero_of_abs_limit m M hm habs
end Coelestis.CriticalPhenomena
