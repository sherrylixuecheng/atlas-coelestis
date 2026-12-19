import FQChem.Dynamics.DigitalAlgorithms.LieTrotter
import Mathlib.Analysis.Calculus.MeanValue

/-!
# QD-29 · Lie–Trotter commutator defect and first-order error

For two bounded generators in a real Banach algebra, the defect between
the split and exact one-step exponentials has first derivative zero and
second derivative [A,B] at time zero. The derivative estimate yields a local
quadratic norm bound with constant ‖[A,B]‖+ε for any ε>0. Combining this with
the imported telescoping bound gives first-order total error at contractive
steps. The estimate is for sufficiently small substeps. No unbounded generator
or Strang formula is used.
-/

namespace Coelestis.QuantumDynamics

open NormedSpace Filter Topology Set

variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Difference between the split and exact one-step exponentials. -/
noncomputable def trotterDefect (A B : R) (h : ℝ) : R :=
  exp (h • A) * exp (h • B) - exp (h • (A + B))

private theorem trotter_defect_hasDerivAt (A B : R) (h : ℝ) :
    HasDerivAt (trotterDefect A B)
      (exp (h • A) * A * exp (h • B) + exp (h • A) * (exp (h • B) * B) -
        exp (h • (A + B)) * (A + B)) h :=
  ((hasDerivAt_exp_smul_const A h).fun_mul (hasDerivAt_exp_smul_const B h)).fun_sub
    (hasDerivAt_exp_smul_const (A + B) h)

/-- The second derivative of the one-step defect at zero is the commutator. -/
theorem trotter_defect_second_derivative (A B : R) :
    HasDerivAt (deriv (trotterDefect A B)) (A * B - B * A) 0 := by
  sorry

/-- For contractive split and exact steps, the error at time t is bounded by
(‖[A,B]‖+ε)t²/n once the positive substep t/n is sufficiently small. -/
theorem trotter_contractive_error (A B : R) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ δ > 0, ∀ (t : ℝ) (n : ℕ), 0 ≤ t → 0 < n → t / n < δ →
      ‖exp ((t / n) • A) * exp ((t / n) • B)‖ ≤ 1 →
      ‖exp ((t / n) • (A + B))‖ ≤ 1 →
      ‖(exp ((t / n) • A) * exp ((t / n) • B)) ^ n - exp (t • (A + B))‖
        ≤ (‖A * B - B * A‖ + ζ) * t ^ 2 / n := by
  sorry

end Coelestis.QuantumDynamics
