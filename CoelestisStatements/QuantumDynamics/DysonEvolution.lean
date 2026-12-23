import CoelestisStatements.QuantumDynamics.DysonAbsoluteConvergence

/-!
# QD-11 · The sum of the time-ordered Dyson series solves the evolution equation

For a continuous generator on a bounded forward time interval, its ordered
coefficients define a propagator initialized at the identity. A factorial
majorant bounds the series of derivatives uniformly, so differentiation
recovers left multiplication by the generator in the interval interior.
The convergence radius of the Magnus logarithm is a further question.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped Nat

namespace Coelestis.QuantumDynamics

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- Sum the ordered coefficients at the requested time. -/
noncomputable def dysonEvolution (A : ℝ → B) (t : ℝ) : B :=
  ∑' n, dysonOrderedTerm A n t

/-- The Dyson evolution starts at the identity. -/
theorem dysonEvolution_zero (A : ℝ → B) : dysonEvolution A 0 = 1 := by
  sorry

/-- Differentiation of the convergent Dyson series gives the original ODE. -/
theorem dysonEvolution_hasDerivAt [NormOneClass B] (A : ℝ → B) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hBound : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (dysonEvolution A) (A t * dysonEvolution A t) t := by
  sorry

/-! A scope-closed assembly of the finite-interval Dyson result.  This is the
forward interior ODE statement supplied by the ordered-series construction.
It does not assert a logarithm, a Magnus expansion, or the sharp π criterion. -/
theorem dysonEvolution_initial_and_ode [NormOneClass B] (A : ℝ → B) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hBound : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    dysonEvolution A 0 = 1 ∧
      HasDerivAt (dysonEvolution A) (A t * dysonEvolution A t) t := by
  sorry

end Coelestis.QuantumDynamics
