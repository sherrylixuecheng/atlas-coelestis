import Coelestis.QuantumFieldTheory.GellMannLowSwitching

open Coelestis.QuantumFieldTheory

example :
    ∃ d : ℂ, HasDerivAt (fun _ : ℝ => (1 : ℂ)) d 1 ∧ Complex.I • d = 0 := by
  simpa using
    (gellMannLow_switching_identity (V := ℂ) 0 0 0 1 (by norm_num)
      (fun _ => 1) (fun _ => 0) 1 (by norm_num)
      (hasDerivAt_const _ _) (by simp))
