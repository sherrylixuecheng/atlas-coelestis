import Coelestis.GeneralRelativity.LovelockCubicFourDim
namespace Coelestis.GeneralRelativity
example (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) :
    lovelockTensorComponent 3 R a b = 0 := cubic_lovelock_component_eq_zero R a b
end Coelestis.GeneralRelativity
