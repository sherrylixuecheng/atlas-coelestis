import Coelestis.Microstructure.GrooveExistence

open Coelestis.Microstructure

example : ∃ h : ℝ → ℝ → ℝ, GrooveSolution 1 1 h :=
  groove_solution_exists zero_lt_one 1

-- A nonzero negative root slope is attained with vanishing third derivative.
example : ∃ h : ℝ → ℝ → ℝ, GrooveSolution 2 (-1) h ∧
    deriv (h 1) 0 = -1 ∧ iteratedDeriv 3 (h 1) 0 = 0 := by
  obtain ⟨h, hh⟩ := groove_solution_exists (B := 2) (by norm_num) (-1)
  exact ⟨h, hh, hh.2.2.2.1 1 zero_lt_one⟩
