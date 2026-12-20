import Coelestis.GeneralRelativity.LovelockHigherOrderFourDim
set_option autoImplicit false
namespace CoelestisTest.GeneralRelativity
open Coelestis.GeneralRelativity
example (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) :
    lovelockTensorComponent 2 R a b = 0 := by
  exact lovelock_higher_order_four_dim 2 (by norm_num) R a b
end CoelestisTest.GeneralRelativity
