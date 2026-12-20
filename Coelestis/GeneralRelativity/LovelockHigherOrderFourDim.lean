import CoelestisStatements.GeneralRelativity.LovelockHigherOrderFourDim
import Coelestis.GeneralRelativity.LovelockDimensionCutoff
set_option autoImplicit false
namespace Coelestis.GeneralRelativity
 theorem lovelock_higher_order_four_dim
    (k : ℕ) (hk : 2 ≤ k) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a b : Fin 4) : lovelockTensorComponent k R a b = 0 := by
  apply lovelockTensorComponent_eq_zero_of_lt
  omega
end Coelestis.GeneralRelativity
