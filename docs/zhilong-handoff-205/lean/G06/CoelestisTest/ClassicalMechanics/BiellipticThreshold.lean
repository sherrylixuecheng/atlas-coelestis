import Coelestis.ClassicalMechanics.BiellipticThreshold

/-!
Tests for `Coelestis.ClassicalMechanics.BiellipticThreshold` (catalogue id CM-19).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.Test

open Coelestis.ClassicalMechanics

/-- The cubic is positive at `x = 4` (`R = 16`), so a cheaper bielliptic transfer exists. -/
example : ∃ P : _root_.ClassicalMechanics.HohmannOptimality.Bielliptic.Parameters, P.R = 4 ^ 2 ∧
    _root_.ClassicalMechanics.HohmannOptimality.Bielliptic.cost P <
      _root_.ClassicalMechanics.HohmannOptimality.Bielliptic.hohmannCost (4 ^ 2) := by
  apply exists_bielliptic_beats_hohmann (by norm_num)
  have hs : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- The cubic is negative at `x = 3` (`R = 9`): there the biparabolic limit is not cheaper. -/
example : ¬ biparabolicCost (3 ^ 2) <
    _root_.ClassicalMechanics.HohmannOptimality.Bielliptic.hohmannCost (3 ^ 2) := by
  rw [biparabolic_beats_hohmann_iff (by norm_num)]
  have hs : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  intro h
  linarith

end Coelestis.ClassicalMechanics.Test
