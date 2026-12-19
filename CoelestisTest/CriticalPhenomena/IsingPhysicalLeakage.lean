import Coelestis.CriticalPhenomena.IsingPhysicalLeakage

open Coelestis.CriticalPhenomena

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

example : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ 2 ≤
    Real.exp (∑ j : Fin 2, ((∑ i : Fin 2, ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ^ 2) - 1)) :=
  ising_gram_det_bound _

example : ‖(isingPhysicalSection (1/2) {0,1}).det‖ ^ 2 ≤
    Real.exp (-(‖AddCircle.fourierCoeff (isingPhysicalSymbol (1/2)) 1‖ ^ 2)) :=
  ising_physical_leakage (by norm_num) {0,1} ⟨1, by simp⟩ 1 (by norm_num)
