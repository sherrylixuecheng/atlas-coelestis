import Coelestis.QuantumDynamics.StrangSplittingError
import Mathlib.Analysis.Matrix.Normed

/-!
# Tests for the QD-29 supplement · Strang splitting error

1. **The hypotheses can hold together**, with noncommuting generators: real `2 × 2` matrices with
   the `L∞` operator norm (a complete normed algebra with `‖1‖ = 1`), `A = E₁₂`, `B = E₂₁`
   (`AB ≠ BA`), any `n ≥ 1`: `strang_global_error` and `strang_global_error_time` apply.
2. **Known answers**: `expCubicRemainder 0 = 0`; in the commutative algebra `ℝ` the Strang step is
   exact, `e^{1/2} e^{1} e^{1/2} = e^{2}`, so the error is `0`; the explicit majorant at
   `r = 1`, `n = 2` is `e/12`.
-/

namespace Coelestis.QuantumDynamics.StrangTest

open Coelestis.QuantumDynamics NormedSpace
open scoped Matrix.Norms.Operator

/-- Known answer: the cubic remainder vanishes at `0`. -/
example : expCubicRemainder 0 = 0 := by simp [expCubicRemainder]

/-- Known answer: in `ℝ` the Strang step is exact. -/
example : Real.exp 2⁻¹ * Real.exp 1 * Real.exp 2⁻¹ - Real.exp (1 + 1) = 0 := by
  rw [← Real.exp_add, ← Real.exp_add]; norm_num

/-- Known answer: the global bound at `r = 1`, `n = 2` is `e/12`. -/
example : ((1 : ℝ) + 0) ^ 3 * Real.exp (1 + 0) / (3 * (2 : ℕ) ^ 2) = Real.exp 1 / 12 := by
  norm_num

/-- `E₁₂`. -/
private def A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
/-- `E₂₁`. -/
private def B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- The generators do not commute. -/
example : A * B ≠ B * A := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply] at this

/-- Non-vacuity of the global bound with noncommuting matrix generators. -/
example (n : ℕ) (hn : 0 < n) :
    ‖(exp ((2 * n : ℝ)⁻¹ • A) * exp ((n : ℝ)⁻¹ • B) * exp ((2 * n : ℝ)⁻¹ • A)) ^ n -
        exp (A + B)‖ ≤ (‖A‖ + ‖B‖) ^ 3 * Real.exp (‖A‖ + ‖B‖) / (3 * n ^ 2) :=
  strang_global_error A B hn

/-- Non-vacuity of the time-dependent form. -/
example (t : ℝ) :
    ‖(exp ((t / (2 * (3 : ℕ))) • A) * exp ((t / (3 : ℕ)) • B) *
        exp ((t / (2 * (3 : ℕ))) • A)) ^ 3 - exp (t • (A + B))‖ ≤
      (|t| * (‖A‖ + ‖B‖)) ^ 3 * Real.exp (|t| * (‖A‖ + ‖B‖)) / (3 * (3 : ℕ) ^ 2) :=
  strang_global_error_time A B t (by norm_num)

end Coelestis.QuantumDynamics.StrangTest
