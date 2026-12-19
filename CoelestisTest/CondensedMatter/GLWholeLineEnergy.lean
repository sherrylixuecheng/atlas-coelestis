import Coelestis.CondensedMatter.GLWholeLineEnergy

open Coelestis.CondensedMatter

example : (0:ℝ) ∈ glInterfaceEnergies (1 / Real.sqrt 2) := by
  obtain ⟨L,_,h⟩ := gl_exact_whole_line_trial
  have h2 : ((1 : ℝ) / Real.sqrt 2)^2 = 1/2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have H := h (1 / Real.sqrt 2)
  rw [h2] at H
  norm_num at H
  rwa [one_div]

example : ∃ E ∈ glInterfaceEnergies 1, E < 0 := by
  obtain ⟨L,hL,h⟩ := gl_exact_whole_line_trial
  exact ⟨_,h 1, mul_neg_of_neg_of_pos (by norm_num) hL⟩
