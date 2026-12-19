import Coelestis.GeneralRelativity.LovelockEinsteinContraction

open Coelestis.GeneralRelativity


example (a b : Fin 4) :
    (∑ d : Fin 4, (0 : ℝ)) - (if a = b then (1 : ℝ) else 0) *
      (∑ c : Fin 4, ∑ d : Fin 4, (0 : ℝ)) / 2 = 0 := by simp
