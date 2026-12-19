import Coelestis.CriticalPhenomena.MerminWagnerSpinBonds

open Coelestis.CriticalPhenomena Matrix
open scoped Matrix

example : MWSpinSites (fun _ : Unit => (0 : Matrix (Fin 2) (Fin 2) ℂ))
    (fun _ => 0) (fun _ => 0) := by
  constructor <;> intros <;> simp [Ring.lie_def]

example : ⁅(!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℂ),
    (!![0,-Complex.I;Complex.I,0] : Matrix (Fin 2) (Fin 2) ℂ)⁆ =
    (2 * Complex.I) • (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
