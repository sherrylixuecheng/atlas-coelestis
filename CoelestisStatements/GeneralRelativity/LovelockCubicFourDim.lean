import Coelestis.GeneralRelativity.LovelockDimensionCutoff
set_option autoImplicit false
namespace Coelestis.GeneralRelativity
/-- In four coordinates the cubic Lovelock mixed component vanishes. -/
theorem cubic_lovelock_component_eq_zero
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) :
    lovelockTensorComponent 3 R a b = 0 := by sorry
end Coelestis.GeneralRelativity
