import Coelestis.QuantumFieldTheory.CutkoskyTwoBodyShell

open Coelestis.QuantumFieldTheory

example : cutkoskyTwoBodyShell 3 3 10 4 5 5 := by
  norm_num [cutkoskyTwoBodyShell]

example : ¬ ∃ k e₁ e₂ : ℝ, cutkoskyTwoBodyShell 3 1 2 k e₁ e₂ := by
  rw [cutkosky_two_body_threshold 3 1 2 (by norm_num) (by norm_num)]
  norm_num
