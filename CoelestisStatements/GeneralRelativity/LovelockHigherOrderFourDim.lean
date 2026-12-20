import Coelestis.GeneralRelativity.LovelockDimensionCutoff
set_option autoImplicit false
namespace Coelestis.GeneralRelativity
/-- Every Lovelock order at least two vanishes in four coordinate dimensions. -/
theorem lovelock_higher_order_four_dim_statement
    (k : ℕ) (hk : 2 ≤ k) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a b : Fin 4) : lovelockTensorComponent k R a b = 0 := by sorry
end Coelestis.GeneralRelativity
