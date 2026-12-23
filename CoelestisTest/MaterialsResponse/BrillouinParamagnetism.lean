import Coelestis.MaterialsResponse.BrillouinParamagnetism

/-!
# Tests for MR-21 · Brillouin-function paramagnetism

1. **The hypotheses can hold together** (the statements are not vacuous): the Brillouin law
   applies to `J = ½` (`d = 1`) and `J = 1` (`d = 2`) with `g = 2`, `μ_B = k_B = T = 1`, `B = 1`.
2. **Known answers**:
   * `J = ½`, `g = 2`, `n = μ_B = k_B = T = 1`: `M(B) = tanh B`;
   * `J = 1` (`m ∈ {−1, 0, 1}`), `n = g = μ_B = k_B = T = 1`, `B = log 2`: direct Boltzmann
     average `⟨m⟩ = (−½ + 0 + 2)/(½ + 1 + 2) = 3/7`;
   * `B_1(x) = (3/2) coth(3x/2) − ½ coth(x/2)`, `B_{1/2}(1) = tanh 1`, `B_J(0) = 0`;
   * Curie constants `J (J + 1)/3`: `2/3` for `J = 1`, `1` for `J = ½` with `g = 2`, which is
     MR-04's `C = n μ² / k_B` with `μ = 1`; zero-field susceptibility `C / T = 2/3` for `J = 1`;
   * zero-field magnetization `0`.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse

/-- Test 1a: the Brillouin law applies for `J = ½`, `g = 2`, `μ_B = k_B = T = B = 1`. -/
example : magnetization 1 1 2 1 1 1 1 =
    1 * 2 * 1 * (((1 : ℕ) : ℝ) / 2) *
      brillouin (((1 : ℕ) : ℝ) / 2) (2 * 1 * (((1 : ℕ) : ℝ) / 2) * 1 / (1 * 1)) :=
  magnetization_eq_brillouin Nat.zero_lt_one two_pos one_pos one_pos one_pos one_ne_zero

/-- Test 1b: the Brillouin law applies for `J = 1`. -/
example : magnetization 1 2 2 1 1 1 1 =
    1 * 2 * 1 * (((2 : ℕ) : ℝ) / 2) *
      brillouin (((2 : ℕ) : ℝ) / 2) (2 * 1 * (((2 : ℕ) : ℝ) / 2) * 1 / (1 * 1)) :=
  magnetization_eq_brillouin (by norm_num) two_pos one_pos one_pos one_pos one_ne_zero

/-- Known answer: for `J = ½`, `g = 2`, `n = μ_B = k_B = T = 1`, `M(B) = tanh B`. -/
example (B : ℝ) : magnetization 1 1 2 1 1 1 B = Real.tanh B := by
  rw [magnetization_spin_half two_pos one_pos one_pos one_pos]
  norm_num

/-- Known answer: direct Boltzmann average for `J = 1` at `B = log 2` (`n = g = μ_B = k_B = T = 1`):
weights `½, 1, 2` for `m = −1, 0, 1`, so `M = (−½ + 2)/(½ + 1 + 2) = 3/7`. -/
example : magnetization 1 2 1 1 1 1 (Real.log 2) = 3 / 7 := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hm : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h2]; norm_num
  norm_num [magnetization, meanMoment, partitionFunction, zeemanEnergy, mLevel,
    Finset.sum_range_succ, h2, hm]

/-- Known answer: `B_1(x) = (3/2) coth(3x/2) − ½ coth(x/2)`. -/
example (x : ℝ) :
    brillouin 1 x = 3 / 2 * Real.coth (3 * x / 2) - 1 / 2 * Real.coth (x / 2) := by
  unfold brillouin
  norm_num

/-- Known answer: `B_{1/2}(1) = tanh 1`. -/
example : brillouin (1 / 2) 1 = Real.tanh 1 := brillouin_half 1

/-- Known answer: `B_J(0) = 0`. -/
example : brillouin 1 0 = 0 := brillouin_zero 1

/-- Known answer: no field, no magnetization (`J = 5/2`). -/
example : magnetization 3 5 2 1 1 1 0 = 0 := magnetization_zero_field 3 5 2 1 1 1

/-- Known answer: Curie constant for `J = 1`, `n = g = μ_B = k_B = 1`: `J (J + 1)/3 = 2/3`. -/
example : brillouinCurieConstant 1 2 1 1 1 = 2 / 3 := by
  norm_num [brillouinCurieConstant]

/-- Known answer: for `J = ½`, `g = 2`: `C = g² J (J + 1)/3 = 1`. -/
example : brillouinCurieConstant 1 1 2 1 1 = 1 := by
  norm_num [brillouinCurieConstant]

/-- Known answer: the `J = ½`, `g = 2` Curie constant is MR-04's `C = n μ² / k_B` with `μ = 1`. -/
example : brillouinCurieConstant 1 1 2 1 1 = curieConstant 1 1 1 := by
  rw [brillouinCurieConstant_half]
  norm_num

/-- Known answer: zero-field susceptibility `C / T = 2/3` for `J = 1`, `T = 1`. -/
example : HasDerivAt (fun B => magnetization 1 2 1 1 1 1 B) (2 / 3) 0 := by
  convert magnetization_hasDerivAt_zero 1 1 1 1 1 2 using 1
  norm_num [brillouinCurieConstant]

end Coelestis.MaterialsResponse.Test
