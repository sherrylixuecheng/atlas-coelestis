import Coelestis.AdvancedQuantum.LandauLevelLadderEquiv

/-!
# Tests for the ladder isomorphisms between smooth Landau eigenspaces (toward QA-19)

1. **The hypotheses can hold together**: `m = e = B = 1` satisfies `0 < m`, `0 < e`, `0 < B`;
   the Gaussian `ψ₀ = e^{−(x² + y²)/(4ħ)}` is a nonzero element of the lowest smooth eigenspace
   in the symmetric gauge, and its image `(a†)³ ψ₀` is a nonzero element of level 3.
2. **Known answers**: `a a† ψ₀ = ψ₀` and `a† a ψ₀ = 0` on the lowest level (`n + 1 = 1`, `n = 0`);
   the constant function `0` lies in every level; the constant function `1` is smooth.
3. **The theorems applied**: levels 0 and 5 have equal dimension, and level 2 is
   infinite-dimensional, for `m = e = B = 1` in the symmetric gauge.
-/

open Complex Constants
open scoped ContDiff

namespace Coelestis.AdvancedQuantum.Test

open Coelestis.AdvancedQuantum

/-- The Gaussian `ψ₀` lies in the lowest smooth eigenspace (symmetric gauge, `m = e = B = 1`). -/
example : lowestLevelState 1 1 0 ∈ landauLevelSpace (1 / 2) 1 1 1 0 :=
  lowestLevelState_mem_landauLevelSpace one_pos one_pos 0

/-- `ψ₀(0, 0) = 1`, so `ψ₀ ≠ 0`. -/
private lemma lowestLevelState_zero_ne_zero : lowestLevelState 1 1 0 ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [lowestLevelState] at this

/-- Non-vacuity at an excited level: `(a†)³ ψ₀` is a nonzero element of level 3. -/
example : ∃ ψ ∈ landauLevelSpace (1 / 2) 1 1 1 3, ψ ≠ 0 := by
  obtain ⟨T, hT⟩ := landauLevelSpace_equiv_lowest (α := 1 / 2) one_pos one_pos one_pos 3
  let ψ₀ : landauLevelSpace (1 / 2) 1 1 1 0 :=
    ⟨lowestLevelState 1 1 0, lowestLevelState_mem_landauLevelSpace one_pos one_pos 0⟩
  refine ⟨(T ψ₀ : ℝ → ℝ → ℂ), (T ψ₀).2, ?_⟩
  intro h
  have hT0 : T ψ₀ = 0 := Subtype.ext h
  have : ψ₀ = 0 := by simpa using hT0
  exact lowestLevelState_zero_ne_zero (congrArg Subtype.val this)

/-- Known answer: `a a† ψ₀ = ψ₀` on the lowest level. -/
example : ladderLower (1 / 2) 1 1 (ladderRaise (1 / 2) 1 1 (lowestLevelState 1 1 0)) =
    lowestLevelState 1 1 0 := by
  have h := ladderLower_ladderRaise_of_mem one_pos one_pos one_pos
    (lowestLevelState_mem_landauLevelSpace (m := 1) one_pos one_pos 0)
  simpa using h

/-- Known answer: `a† a ψ₀ = 0` on the lowest level. -/
example : ladderRaise (1 / 2) 1 1 (ladderLower (1 / 2) 1 1 (lowestLevelState 1 1 0)) = 0 := by
  have h := ladderRaise_ladderLower_of_mem one_pos one_pos one_pos
    (lowestLevelState_mem_landauLevelSpace (m := 1) one_pos one_pos 0)
  simpa using h

/-- The zero function lies in every level, in every gauge. -/
example (α : ℝ) (n : ℕ) : (0 : ℝ → ℝ → ℂ) ∈ landauLevelSpace α 1 1 1 n :=
  Submodule.zero_mem _

/-- The constant function `1` is a smooth wave function. -/
example : (fun _ _ => (1 : ℂ)) ∈ (smoothWave : Submodule ℂ (ℝ → ℝ → ℂ)) :=
  show ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (1 : ℂ)) from contDiff_const

/-- Levels 0 and 5 have equal dimension. -/
example : Module.rank ℂ (landauLevelSpace (1 / 2) 1 1 1 5) =
    Module.rank ℂ (landauLevelSpace (1 / 2) 1 1 1 0) :=
  rank_landauLevelSpace one_pos one_pos one_pos 5

/-- Level 2 is infinite-dimensional. -/
example : Cardinal.aleph0 ≤ Module.rank ℂ (landauLevelSpace (1 / 2) 1 1 1 2) :=
  aleph0_le_rank_landauLevelSpace one_pos one_pos one_pos 2

end Coelestis.AdvancedQuantum.Test
