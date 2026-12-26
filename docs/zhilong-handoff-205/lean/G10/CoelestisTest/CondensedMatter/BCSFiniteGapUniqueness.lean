import Coelestis.CondensedMatter.BCSFiniteGapUniqueness

/-!
# Tests for the finite BCS gap criterion (CD-06)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter.Test

/-- Known answer: the zero-gap sum of one level at unit energy. -/
example : bcsGapSum (fun _ : Fin 1 => (1 : ℝ)) 2 0 = Real.sinh 1 / Real.cosh 1 := by
  norm_num [bcsGapSum, bcsLevelEnergy]

/-- Non-vacuity: at large coupling the threshold is passed and a positive gap exists. -/
example : ∃ Δ : ℝ, 0 < Δ ∧
    2 / (4 * Real.cosh 1 / Real.sinh 1) = bcsGapSum (fun _ : Fin 1 => (1 : ℝ)) 2 Δ := by
  have hSinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hCosh := Real.cosh_pos 1
  refine (bcs_finite_gap_exists_iff _ (by positivity) two_pos fun _ => one_ne_zero).mpr ?_
  have hValue : bcsGapSum (fun _ : Fin 1 => (1 : ℝ)) 2 0 = Real.sinh 1 / Real.cosh 1 := by
    norm_num [bcsGapSum, bcsLevelEnergy]
  have hHalf : 2 / (4 * Real.cosh 1 / Real.sinh 1) = Real.sinh 1 / Real.cosh 1 / 2 := by
    field_simp
    norm_num
  rw [hValue, hHalf]
  exact half_lt_self (div_pos hSinh hCosh)

end Coelestis.CondensedMatter.Test
