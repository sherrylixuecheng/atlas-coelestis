import Coelestis.Environmental.StreeterPhelpsEqualRates

set_option autoImplicit false

namespace Coelestis.Environmental

example :
    (fun t : ℝ => (2 + t) * Real.exp (-t)) 0 = 2 ∧
      ∀ t, HasDerivAt (fun s : ℝ => (2 + s) * Real.exp (-s))
        (Real.exp (-t) - (2 + t) * Real.exp (-t)) t := by
  simpa using streeter_phelps_equal_rates 1 1 2

example : (fun t : ℝ => (2 + t) * Real.exp (-t)) 1 = 3 * Real.exp (-1) := by
  norm_num

end Coelestis.Environmental
