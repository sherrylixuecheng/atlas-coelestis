import Coelestis.Surface.IsostericHeat

/-!
# Tests for the isosteric heat of the Langmuir isotherm

1. **Known answers**: `θ(K = 1, P = 1) = 1/2`; with `q = 0` and `K₀ = 1` the Langmuir constant is
   `1`, and the half-coverage isostere passes through `P = 1`.
2. **Non-vacuity**: `K₀ = 1`, `q = 5`, `R = 1`, `θ = 1/2`, `T = 1` satisfy every hypothesis; the
   isosteric pressure gives coverage `1/2`, and the isosteric heat is `5`.
3. **Coverage independence**: the isosteric heat at `θ = 1/4` and `θ = 3/4` is the same `q`.
-/

namespace Coelestis.Surface.IsostericHeatTest

open Coelestis.Surface

/-- Test 1. -/
example : langmuirCoverage 1 1 = 1 / 2 ∧ langmuirConstant 1 0 1 1 = 1 ∧
    isostericPressure 1 0 1 (1 / 2) 1 = 1 := by
  refine ⟨by norm_num [langmuirCoverage], by simp [langmuirConstant], ?_⟩
  simp [isostericPressure, langmuirConstant]
  norm_num

/-- Test 2. -/
example : langmuirCoverage (langmuirConstant 1 5 1 1) (isostericPressure 1 5 1 (1 / 2) 1) = 1 / 2 ∧
    1 * (1 : ℝ) ^ 2 * deriv (fun T => Real.log (isostericPressure 1 5 1 (1 / 2) T)) 1 = 5 := by
  refine ⟨?_, isosteric_heat_langmuir (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)⟩
  have hP : 0 ≤ isostericPressure 1 5 1 (1 / 2) 1 := by
    unfold isostericPressure langmuirConstant
    positivity
  exact (langmuir_isostere_iff (by norm_num) (by norm_num) (by norm_num) hP).2 rfl

/-- Test 3. -/
example (T : ℝ) (hT : 0 < T) :
    8 * T ^ 2 * deriv (fun T => Real.log (isostericPressure 2 3 8 (1 / 4) T)) T =
      8 * T ^ 2 * deriv (fun T => Real.log (isostericPressure 2 3 8 (3 / 4) T)) T := by
  rw [isosteric_heat_langmuir (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT,
    isosteric_heat_langmuir (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT]

end Coelestis.Surface.IsostericHeatTest
