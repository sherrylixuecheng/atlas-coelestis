import Coelestis.Thermodynamics.CoolingWorkLadder

open Coelestis.Thermodynamics

private def swapLevels : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]

example : coolingLadder (fun i : Fin 2 => i.val) swapLevels 0 4 1 3 = 1 := by
  norm_num [coolingLadder,swapLevels]

example : coolingLadder (fun i : Fin 2 => i.val) swapLevels 0 3 1 3 = 0 := by
  norm_num [coolingLadder,swapLevels]

example : (∑' m : ℤ, Complex.normSq
    (coolingLadder (fun i : Fin 2 => i.val) swapLevels 0 m 1 3)) = 1 := by
  rw [cooling_ladder_marginal]
  simp [swapLevels]
