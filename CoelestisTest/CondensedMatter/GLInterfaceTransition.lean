import Coelestis.CondensedMatter.GLInterfaceTransition

open Coelestis.CondensedMatter

example : IsLeast (glInterfaceEnergies (1 / Real.sqrt 2)) 0 :=
  (gl_interface_transition (1 / Real.sqrt 2) (by positivity)).2.1 rfl

example : ∃ E ∈ glInterfaceEnergies 1, E < 0 := by
  apply (gl_interface_transition 1 zero_lt_one).2.2
  rw [div_lt_iff₀ (by positivity : 0 < Real.sqrt 2), one_mul]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
