import CoelestisStatements.GeneralRelativity.LovelockQuarticFourDim
import Coelestis.GeneralRelativity.LovelockDimensionCutoff

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

theorem quartic_lovelock_component_eq_zero
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) :
    lovelockTensorComponent 4 R a b = 0 := by
  exact lovelockTensorComponent_eq_zero_of_lt (by decide) R a b

end Coelestis.GeneralRelativity
