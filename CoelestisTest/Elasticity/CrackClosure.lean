import Coelestis.Elasticity.CrackClosure

/-!
# Tests for EA-15 · Irwin: `G = K² / E'` by crack closure

1. **The hypotheses can hold together**: `Δa = 1 > 0` satisfies the only hypothesis.
2. **Known answer (fields)**: at `r = 1 / (2π)` the stress is `σ_yy = K / √1 = K`; at `r = 2π` the
   opening with `K = 1`, `E' = 8` is `Δu_y = (8 / 8) √1 = 1`.
3. **Known answer (modulus)**: `E = 200`, `ν = 1/2` gives `E' = 200` in plane stress and
   `E' = 200 / (3/4) = 800/3` in plane strain.
4. **Known answer (integral)**: `∫₀² √((2 − x)/x) dx = π`.
5. **Known answer (closure)**: `K = 2`, `E' = 4` gives `G = 1` for `Δa = 1`; plane strain with
   `K = 1`, `E = 3`, `ν = 1/2` gives `G = (3/4)/3 = 1/4`.
-/

namespace Coelestis.Elasticity.Test

open Real Coelestis.Elasticity

/-- Test 1: the hypothesis `0 < Δa` of `crackClosureRate_eq` holds for `Δa = 1`. -/
example : (0 : ℝ) < 1 := one_pos

/-- Test 2: the near-tip stress at `r = 1/(2π)` equals `K`. -/
example (K : ℝ) : modeIStress K (1 / (2 * π)) = K := by
  have hπ : (2 * π) ≠ 0 := by positivity
  rw [modeIStress, mul_one_div_cancel hπ, sqrt_one, div_one]

/-- Test 2: the crack opening at `r = 2π` with `K = 1`, `E' = 8` equals `1`. -/
example : modeIOpening 1 8 (2 * π) = 1 := by
  simp [modeIOpening]

/-- Test 3: effective moduli for `E = 200`, `ν = 1/2`. -/
example : irwinModulus 200 (1 / 2) .planeStress = 200 ∧
    irwinModulus 200 (1 / 2) .planeStrain = 800 / 3 := by
  constructor <;> norm_num [irwinModulus]

/-- Test 4: `∫₀² √((2 − x)/x) dx = π`. -/
example : ∫ x in (0 : ℝ)..2, √((2 - x) / x) = π := by
  rw [integral_sqrt_sub_div_self two_pos]; ring

/-- Test 5: `K = 2`, `E' = 4`, `Δa = 1` gives `G = 1`. -/
example : crackClosureRate 2 4 1 = 1 := by
  rw [crackClosureRate_eq one_pos]; norm_num

/-- Test 5: plane strain `K = 1`, `E = 3`, `ν = 1/2`, `Δa = 1/10` gives `G = 1/4`. -/
example : crackClosureRate 1 (irwinModulus 3 (1 / 2) .planeStrain) (1 / 10) = 1 / 4 := by
  rw [crackClosureRate_planeStrain (by norm_num)]; norm_num

end Coelestis.Elasticity.Test
