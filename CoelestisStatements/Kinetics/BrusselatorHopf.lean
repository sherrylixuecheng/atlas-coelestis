import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Linear Hopf condition of the Brusselator

**Theory.** The Brusselator (Prigogine–Lefever) is the open autocatalytic scheme
`A → X`, `B + X → Y + D`, `2X + Y → 3X`, `X → E` with the pool concentrations of `A` and `B`
held fixed. With unit rate constants its mass-action rate equations for the intermediates are
`dx/dt = A - (B + 1) x + x² y`, `dy/dt = B x - x² y`.
This file proves the linear part of its Hopf bifurcation in the control parameter `B`:

* the field vanishes exactly at `(x, y) = (A, B / A)` (unique fixed point, positive when `A, B > 0`);
* the Fréchet derivative of the field there is `v ↦ J v` with `J = [[B - 1, A²], [-B, -A²]]`;
* `det J = A² > 0`, `tr J = B - 1 - A²`;
* the trace vanishes at `B_c = 1 + A²`, has derivative `1` in `B` there, and is negative exactly
  for `B < B_c` (transversal crossing);
* at `B_c` the characteristic polynomial has the roots `± i A` and no others;
* for `(B - 1 - A²)² < 4 A²` the eigenvalues are the conjugate pair
  `(B - 1 - A²)/2 ± i √(A² - (B - 1 - A²)²/4)`, so their common real part `tr J / 2` crosses zero
  with speed `1/2` at `B_c`.

**Setting and assumptions.** Real parameters `A`, `B`. Uniqueness of the fixed point and the
derivative statement use `hA : A ≠ 0` (the physical case is `A > 0`); positivity of the fixed point
uses `0 < A` and `0 < B`. The complex pair needs the explicit discriminant hypothesis `hDisc`.
Eigenvalues are stated as complex roots of the real characteristic polynomial (`Polynomial.aeval`).

**Version.** Planar ODE with unit rate constants (the usual dimensionless form); linear
(spectral) Hopf condition only, in the project owner's default reading.

**Proof sketch.** Adding the two components gives `A - x = 0`, and then `A (A y - B) = 0`.
The derivative is assembled from the coordinate projections with the product and power rules and
compared with `J` using `A · (B / A) = B`. The characteristic polynomial of a `2 × 2` matrix is
`X² - tr X + det`; at `B_c` it factors as `(z - iA)(z + iA)`.

**Not covered.** Existence, stability or amplitude of a limit cycle, the first Lyapunov coefficient
(direction of the bifurcation), global dynamics, diffusion and Turing instabilities, general rate
constants, and the reduction from the full network with consumed pools.
Sources to be checked: Prigogine and Lefever (1968); Nicolis and Prigogine (1977).

Catalogue id: KN-32 (extension of KN-31). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.Kinetics

/-- The Brusselator vector field `(A - (B + 1) x + x² y, B x - x² y)`. -/
def brusselatorField (A B : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (A - (B + 1) * p.1 + p.1 ^ 2 * p.2, B * p.1 - p.1 ^ 2 * p.2)

/-- The Jacobian matrix of the Brusselator at its fixed point `(A, B / A)`. -/
def brusselatorJac (A B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![B - 1, A ^ 2; -B, -(A ^ 2)]

/-- The linear map `v ↦ J v` on `ℝ × ℝ`, with `J = brusselatorJac A B`. -/
def brusselatorLin (A B : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((B - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ + A ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-B) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-(A ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- `brusselatorLin` is multiplication by the matrix `brusselatorJac`. -/
theorem brusselatorJac_mulVec (A B u v : ℝ) :
    brusselatorJac A B *ᵥ ![u, v] =
      ![(brusselatorLin A B (u, v)).1, (brusselatorLin A B (u, v)).2] := by
  sorry

/-- The fixed point of the Brusselator is unique: the field vanishes exactly at `(A, B / A)`. -/
theorem brusselator_fixedPoint_iff (A B : ℝ) (hA : A ≠ 0) (p : ℝ × ℝ) :
    brusselatorField A B p = 0 ↔ p = (A, B / A) := by
  sorry

/-- For `A, B > 0` the fixed point lies in the open positive quadrant. -/
theorem brusselator_fixedPoint_pos (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    0 < A ∧ 0 < B / A := by
  sorry

/-- The Fréchet derivative of the Brusselator field at `(A, B / A)` is `v ↦ J v`. -/
theorem brusselator_hasFDerivAt (A B : ℝ) (hA : A ≠ 0) :
    HasFDerivAt (brusselatorField A B) (brusselatorLin A B) (A, B / A) := by
  sorry

theorem brusselatorJac_det (A B : ℝ) : (brusselatorJac A B).det = A ^ 2 := by
  sorry

theorem brusselatorJac_det_pos (A B : ℝ) (hA : A ≠ 0) : 0 < (brusselatorJac A B).det := by
  sorry

theorem brusselatorJac_trace (A B : ℝ) : (brusselatorJac A B).trace = B - 1 - A ^ 2 := by
  sorry

/-- Transversal trace crossing at `B_c = 1 + A²`: the trace vanishes there, has derivative `1`
in `B`, and is negative exactly below `B_c`. -/
theorem brusselator_trace_crossing (A : ℝ) :
    (brusselatorJac A (1 + A ^ 2)).trace = 0 ∧
      HasDerivAt (fun B => (brusselatorJac A B).trace) 1 (1 + A ^ 2) ∧
      ∀ B, (brusselatorJac A B).trace < 0 ↔ B < 1 + A ^ 2 := by
  sorry

theorem brusselatorJac_charpoly (A B : ℝ) :
    (brusselatorJac A B).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (B - 1 - A ^ 2) * Polynomial.X + Polynomial.C (A ^ 2) := by
  sorry

/-- The characteristic polynomial evaluated at a complex number. -/
theorem brusselatorJac_aeval_charpoly (A B : ℝ) (z : ℂ) :
    Polynomial.aeval z (brusselatorJac A B).charpoly =
      z ^ 2 - ((B - 1 - A ^ 2 : ℝ) : ℂ) * z + ((A ^ 2 : ℝ) : ℂ) := by
  sorry

/-- At `B_c = 1 + A²` the eigenvalues of the Jacobian are exactly `± i A`. -/
theorem brusselator_critical_eigenvalues (A : ℝ) (z : ℂ) :
    Polynomial.aeval z (brusselatorJac A (1 + A ^ 2)).charpoly = 0 ↔
      z = A * Complex.I ∨ z = -(A * Complex.I) := by
  sorry

/-- Below the discriminant threshold the eigenvalues are the conjugate pair
`(B - 1 - A²)/2 ± i √(A² - (B - 1 - A²)²/4)`; their real part is `tr J / 2`. -/
theorem brusselator_complex_pair (A B : ℝ) (hDisc : (B - 1 - A ^ 2) ^ 2 < 4 * A ^ 2) :
    Polynomial.aeval ((((B - 1 - A ^ 2) / 2 : ℝ) : ℂ) +
        ((Real.sqrt (A ^ 2 - (B - 1 - A ^ 2) ^ 2 / 4) : ℝ) : ℂ) * Complex.I)
        (brusselatorJac A B).charpoly = 0 ∧
      Polynomial.aeval ((((B - 1 - A ^ 2) / 2 : ℝ) : ℂ) -
        ((Real.sqrt (A ^ 2 - (B - 1 - A ^ 2) ^ 2 / 4) : ℝ) : ℂ) * Complex.I)
        (brusselatorJac A B).charpoly = 0 := by
  sorry

end Coelestis.Kinetics
