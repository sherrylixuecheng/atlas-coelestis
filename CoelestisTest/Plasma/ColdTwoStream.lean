import Coelestis.Plasma.ColdTwoStream

set_option autoImplicit false

open Coelestis.Plasma

example : ∃ u v : ℂ, (2 - 0)^2 * u = 2 ∧ (2 + 0)^2 * v = 2 ∧ u + v = 1 := by
  refine ⟨1 / 2, 1 / 2, ?_, ?_, ?_⟩ <;> norm_num

example : ∃ ω : ℂ, 0 < ω.im ∧ ω - 1 ≠ 0 ∧ ω + 1 ≠ 0 ∧
    (ω^2 - 1^2)^2 = 2 * 1 * (ω^2 + 1^2) := by
  exact_mod_cast (coldTwoStream_growing_iff 1 1 (by norm_num)).2 (by norm_num)
