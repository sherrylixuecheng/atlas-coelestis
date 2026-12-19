import Coelestis.CondensedMatter.HaldaneGapClosing

open Coelestis.CondensedMatter

example :
    ∃ x₁ y₁ x₂ y₂ : ℝ, x₁ ^ 2 + y₁ ^ 2 = 1 ∧ x₂ ^ 2 + y₂ ^ 2 = 1 ∧
      1 + x₁ + x₂ = 0 ∧ y₁ + y₂ = 0 ∧
      haldaneMass (Real.sqrt 27) 1 x₁ y₁ x₂ y₂ = 0 := by
  apply (haldane_gap_closes_iff _ _).mpr
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]
  norm_num

example : haldaneMass 0 1 (-(1 / 2)) (Real.sqrt 3 / 2) (-(1 / 2))
    (-(Real.sqrt 3 / 2)) = 3 * Real.sqrt 3 := by
  unfold haldaneMass
  ring
