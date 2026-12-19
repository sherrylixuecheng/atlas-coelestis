import Coelestis.CriticalPhenomena.MerminWagnerLineFixedField

open Coelestis.CriticalPhenomena

-- A four-mode cutoff reaches past √b while the grid already resolves it.
example : (4 : ℝ)⁻¹ ≤ merminWagnerLineResolvent 4 (1 / 3) 1 := by
  simpa using merminWagner_line_fixed_field_lower 4 (1 / 3) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (q b : ℝ) : merminWagnerLineResolvent 0 q b = 0 := by
  simp [merminWagnerLineResolvent, Finset.Icc_eq_empty_of_lt]
