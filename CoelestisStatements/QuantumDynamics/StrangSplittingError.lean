import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# QD-29 supplement · Strang splitting is third-order locally and second-order globally

**Theory.** For bounded generators `A`, `B`, the symmetric (Strang) split step
`S = e^{A/2} e^{B} e^{A/2}` approximates `e^{A+B}` to third order: with `r = ‖A‖ + ‖B‖`,
`‖S − e^{A+B}‖ ≤ 2 (e^r − 1 − r − r²/2) ≤ r³ e^r / 3`. Taking `n` steps of size `1/n`,
`‖(e^{A/2n} e^{B/n} e^{A/2n})ⁿ − e^{A+B}‖ ≤ r³ e^r / (3 n²)`, and for evolution time `t`,
`‖(e^{tA/2n} e^{tB/n} e^{tA/2n})ⁿ − e^{t(A+B)}‖ ≤ (|t| r)³ e^{|t| r} / (3 n²)`: the global error is
`O(t³/n²)`.

**Setting.** As in QD-29: a complete normed real algebra `R` with `‖1‖ = 1` (for instance
complex matrices with an operator norm), `NormedSpace.exp` its exponential. The generators are
arbitrary elements: for Schrödinger evolution take `A = −iH₁/ħ`, `B = −iH₂/ħ`.

**Assumptions.** None beyond the setting; the bounds hold for every `A`, `B`, every `t` and every
`n ≥ 1` (no smallness of the step and no contractivity of the steps are assumed, unlike QD-29.2).

**Version.** Explicit constant in terms of `‖A‖ + ‖B‖`. The sharper commutator form of the
constant (`‖[A,[A,B]]‖/24 + ‖[B,[B,A]]‖/12`) is **not** proved here.

**Proof sketch.** Write `e^y = T(y) + R(y)` with `T(y) = 1 + y + y²/2`. The degree `≤ 2` parts of
`e^{a} e^{b} e^{a}` and `e^{2a+b}` agree, so the difference is a sum of terms of degree `≥ 3` and
of remainder terms, each bounded by its commutative majorant; the majorants add up exactly to
`2 (e^{2α+β} − T(2α+β))`. Series tails give `‖R(y)‖ ≤ e^{‖y‖} − T(‖y‖) ≤ ‖y‖³ e^{‖y‖}/6`.
Telescoping `Xⁿ − Yⁿ` with `‖X‖, ‖Y‖ ≤ e^{r/n}` gives the `n`-step bound.

**Not covered.** The commutator-form constant, higher-order (Suzuki–Yoshida) formulas, unbounded
generators, and lower bounds showing that the order is sharp.

Catalogue parent QD-29 (the parent note lists Strang splitting as outside its result).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open NormedSpace Finset

variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Remainder of the exponential series after its quadratic Taylor polynomial,
`e^s − 1 − s − s²/2`, the commutative majorant of the local Strang error. -/
noncomputable def expCubicRemainder (s : ℝ) : ℝ := Real.exp s - 1 - s - s ^ 2 / 2

/-- **Local Strang error with the exact majorant.** For all `a`, `b`,
`‖e^{a} e^{b} e^{a} − e^{a+b+a}‖ ≤ 2 (e^{s} − 1 − s − s²/2)` with `s = 2‖a‖ + ‖b‖`. -/
theorem strang_local_error_exact (a b : R) :
    ‖exp a * exp b * exp a - exp (a + b + a)‖ ≤
      2 * expCubicRemainder (2 * ‖a‖ + ‖b‖) := by
  sorry

/-- **Local Strang error.** With `r = ‖A‖ + ‖B‖`,
`‖e^{A/2} e^{B} e^{A/2} − e^{A+B}‖ ≤ 2 (e^r − 1 − r − r²/2) ≤ r³ e^r / 3`. -/
theorem strang_local_error (A B : R) :
    ‖exp ((2⁻¹ : ℝ) • A) * exp B * exp ((2⁻¹ : ℝ) • A) - exp (A + B)‖ ≤
        2 * expCubicRemainder (‖A‖ + ‖B‖) ∧
      2 * expCubicRemainder (‖A‖ + ‖B‖) ≤ (‖A‖ + ‖B‖) ^ 3 * Real.exp (‖A‖ + ‖B‖) / 3 := by
  sorry

/-- **Global Strang error.** With `r = ‖A‖ + ‖B‖` and `n ≥ 1` steps,
`‖(e^{A/2n} e^{B/n} e^{A/2n})ⁿ − e^{A+B}‖ ≤ r³ e^r / (3 n²)`. -/
theorem strang_global_error (A B : R) {n : ℕ} (hn : 0 < n) :
    ‖(exp ((2 * n : ℝ)⁻¹ • A) * exp ((n : ℝ)⁻¹ • B) * exp ((2 * n : ℝ)⁻¹ • A)) ^ n -
        exp (A + B)‖ ≤ (‖A‖ + ‖B‖) ^ 3 * Real.exp (‖A‖ + ‖B‖) / (3 * n ^ 2) := by
  sorry

/-- **Strang splitting over time `t`.** With `r = ‖A‖ + ‖B‖` and `n ≥ 1` steps,
`‖(e^{tA/2n} e^{tB/n} e^{tA/2n})ⁿ − e^{t(A+B)}‖ ≤ (|t| r)³ e^{|t| r} / (3 n²)`, i.e. `O(t³/n²)`. -/
theorem strang_global_error_time (A B : R) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(exp ((t / (2 * n)) • A) * exp ((t / n) • B) * exp ((t / (2 * n)) • A)) ^ n -
        exp (t • (A + B))‖ ≤
      (|t| * (‖A‖ + ‖B‖)) ^ 3 * Real.exp (|t| * (‖A‖ + ‖B‖)) / (3 * n ^ 2) := by
  sorry

end Coelestis.QuantumDynamics
