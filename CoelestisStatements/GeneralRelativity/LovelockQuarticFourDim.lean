/-! Four-dimensional quartic Lovelock components vanish by the dimension cutoff. -/
import Coelestis.GeneralRelativity.LovelockDimensionCutoff
set_option autoImplicit false
namespace Coelestis.GeneralRelativity
theorem quartic_lovelock_component_eq_zero_statement
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) :
    lovelockTensorComponent 4 R a b = 0 := by sorry
end Coelestis.GeneralRelativity
