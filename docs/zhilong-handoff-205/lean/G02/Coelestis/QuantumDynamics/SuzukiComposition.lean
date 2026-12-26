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
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

/-- Real coefficients of the five-stage composition, for odd degree at least three. -/
theorem suzuki_coefficients (m : ℕ) (hOdd : Odd m) (hm : 3 ≤ m) :
    ∃ p q : ℝ, 0 < p ∧ q < 0 ∧ 4 * p + q = 1 ∧ 4 * p ^ m + q ^ m = 0 := by
  have hm0 : m ≠ 0 := by omega
  let c : ℝ := (4 : ℝ) ^ ((m : ℝ)⁻¹)
  have hcPos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hcPow : c ^ m = 4 := Real.rpow_inv_natCast_pow (by norm_num) hm0
  have hcLt : c < 4 := by
    by_contra hNot
    have hGe : (4 : ℝ) ≤ c := not_lt.mp hNot
    have h1 : (4 : ℝ) ^ m ≤ c ^ m := pow_le_pow_left₀ (by norm_num) hGe m
    have h2 : (4 : ℝ) ^ 3 ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    rw [hcPow] at h1
    norm_num at h2
    linarith
  have hDen : 0 < 4 - c := by linarith
  have hpPos : 0 < 1 / (4 - c) := one_div_pos.mpr hDen
  refine ⟨1 / (4 - c), -(c * (1 / (4 - c))), hpPos, ?_, ?_, ?_⟩
  · exact neg_lt_zero.mpr (mul_pos hcPos hpPos)
  · have hCancel : (4 - c) * (1 / (4 - c)) = 1 := mul_one_div_cancel hDen.ne'
    linear_combination hCancel
  · rw [hOdd.neg_pow, mul_pow, hcPow]
    ring

/-- Weights summing to one with vanishing odd power sum contain a negative weight. -/
theorem odd_power_sum_zero_has_negative {ι : Type*} [Fintype ι] (p : ι → ℝ) (m : ℕ)
    (hSum : ∑ j, p j = 1) (hPower : ∑ j, p j ^ m = 0) : ∃ j, p j < 0 := by
  by_contra hNone
  have hNonneg : ∀ j, 0 ≤ p j := fun j => not_lt.mp fun h => hNone ⟨j, h⟩
  have hZero : ∀ j ∈ (Finset.univ : Finset ι), p j ^ m = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => pow_nonneg (hNonneg j) m).mp hPower
  have hAll : ∑ j, p j = 0 :=
    Finset.sum_eq_zero fun j hj => eq_zero_of_pow_eq_zero (hZero j hj)
  rw [hAll] at hSum
  norm_num at hSum

end Coelestis.QuantumDynamics
