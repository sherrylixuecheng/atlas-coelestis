import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# QD-08 · Suzuki composition coefficients and the necessity of a backward substep

Composing a product formula of odd leading error degree `m` as `S(pt)² S(qt) S(pt)²` keeps the
generator when `4p + q = 1` and cancels the leading error term when `4 p^m + q^m = 0`.
`suzuki_coefficients` gives a real solution for every odd `m ≥ 3`, with `p > 0` and `q < 0`.
`odd_power_sum_zero_has_negative` shows that a negative substep is unavoidable for any
composition with weights summing to one and vanishing `m`-th power sum. For a semigroup that is
defined only for nonnegative times (an unbounded dissipative generator) such a composition is
therefore not available.

Only the coefficient equations are proved here. The order increase for exponentials is a
separate Taylor argument. Catalogue id: QD-08.
Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

/-- Real coefficients of the five-stage composition, for odd degree at least three. -/
theorem suzuki_coefficients (m : ℕ) (hOdd : Odd m) (hm : 3 ≤ m) :
    ∃ p q : ℝ, 0 < p ∧ q < 0 ∧ 4 * p + q = 1 ∧ 4 * p ^ m + q ^ m = 0 := by
  let r : ℝ := (4 : ℝ) ^ ((m : ℝ)⁻¹)
  have hmReal : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmNonzero : (m : ℝ) ≠ 0 := by linarith
  have hrPos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hrLt : r < 4 := by
    have hExponent : (m : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith)
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4) hExponent
  have hrPow : r ^ m = 4 := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast (by norm_num), inv_mul_cancel₀ hmNonzero, Real.rpow_one]
  let p : ℝ := (4 - r)⁻¹
  have hp : 0 < p := inv_pos.mpr (sub_pos.mpr hrLt)
  refine ⟨p, -(r * p), hp, neg_neg_of_pos (mul_pos hrPos hp), ?_, ?_⟩
  · calc
      4 * p + -(r * p) = (4 - r) * p := by ring
      _ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hrLt.ne')
  · rw [hOdd.neg_pow, mul_pow, hrPow, add_neg_cancel]

/-- Weights summing to one with vanishing odd power sum contain a negative weight. -/
theorem odd_power_sum_zero_has_negative {ι : Type*} [Fintype ι] (p : ι → ℝ) (m : ℕ)
    (hSum : ∑ j, p j = 1) (hPower : ∑ j, p j ^ m = 0) : ∃ j, p j < 0 := by
  by_contra! hNonneg
  have hAll : ∀ j, p j = 0 := by
    intro j
    by_contra hNonzero
    have hPos : 0 < p j := lt_of_le_of_ne (hNonneg j) (Ne.symm hNonzero)
    have hLe : p j ^ m ≤ ∑ i, p i ^ m :=
      Finset.single_le_sum (fun i _ => pow_nonneg (hNonneg i) _) (Finset.mem_univ j)
    rw [hPower] at hLe
    exact (not_lt_of_ge hLe) (pow_pos hPos m)
  simp [hAll] at hSum

end Coelestis.QuantumDynamics
