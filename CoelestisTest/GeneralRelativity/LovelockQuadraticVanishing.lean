import Coelestis.GeneralRelativity.LovelockQuadraticVanishing

set_option autoImplicit false
namespace Coelestis.GeneralRelativity
open scoped BigOperators
example (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) :
    quadraticLovelockComponent R a b = 0 :=
  quadratic_lovelock_component_eq_zero R a b
example : quadraticLovelockComponent (fun _ _ _ _ => (1 : ℝ)) 0 0 = 0 := by
  apply quadratic_lovelock_component_eq_zero
end Coelestis.GeneralRelativity
