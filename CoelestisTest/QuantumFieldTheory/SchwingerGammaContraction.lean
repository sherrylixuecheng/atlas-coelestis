import Coelestis.QuantumFieldTheory.SchwingerGammaContraction
import Mathlib.Algebra.BigOperators.Fin

open Coelestis.QuantumFieldTheory


open scoped BigOperators

example : qedGammaSandwich (fun _ => 1) (fun _ => (1 : ℝ)) 2 = 8 := by
  norm_num [qedGammaSandwich, Fin.sum_univ_succ]
