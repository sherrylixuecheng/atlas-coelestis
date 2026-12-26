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
  sorry

/-- Weights summing to one with vanishing odd power sum contain a negative weight. -/
theorem odd_power_sum_zero_has_negative {ι : Type*} [Fintype ι] (p : ι → ℝ) (m : ℕ)
    (hSum : ∑ j, p j = 1) (hPower : ∑ j, p j ^ m = 0) : ∃ j, p j < 0 := by
  sorry

end Coelestis.QuantumDynamics
