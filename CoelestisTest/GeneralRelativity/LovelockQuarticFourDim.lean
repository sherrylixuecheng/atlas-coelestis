import Coelestis.GeneralRelativity.LovelockQuarticFourDim
example (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) :
    lovelockTensorComponent 4 R a b = 0 := quartic_lovelock_component_eq_zero R a b
