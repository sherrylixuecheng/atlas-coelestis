import CoelestisStatements.CriticalPhenomena.MerminWagnerThermodynamicBridge
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena
/-! Conditional thermodynamic-limit bridge from the stated absolute-limit bound. -/
theorem mermin_wagner_parent_order_parameter_zero : _ := by
  exact mermin_wagner_order_parameter_zero_of_abs_limit
end Coelestis.CriticalPhenomena
