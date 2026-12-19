import Mathlib

/-!
# PP-10 · Chiral heat expansion for a bounded operator

A bounded heat insertion in a real Banach algebra has a third-order
operator-norm remainder after the quadratic exponential expansion.
Applying any bounded linear chiral trace preserves that order. The
zeroth and first moment cancellations then give the regulated limit
without diagonalizing the insertion or requiring a commutative algebra.
This addresses bounded symbols. The interacting differential operator
and its local heat kernel are outside this Banach-algebra model.
-/

set_option autoImplicit false

open Filter Asymptotics NormedSpace Set
open scoped Topology

namespace Coelestis.ParticlePhysics

/-- The Banach-algebra exponential has a cubic norm remainder. -/
theorem chiral_bounded_exp_cubic_remainder
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    (fun X : A => exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2)) =O[𝓝 0]
      (fun X => ‖X‖ ^ 3) := by
  sorry

/-- Projecting the bounded heat operator onto chirality leaves only the quadratic term at order two. -/
theorem chiral_bounded_heat_trace_limit
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (L : A →L[ℝ] ℝ) (B : A) (hZero : L 1 = 0) (hLinear : L B = 0) :
    Tendsto (fun t : ℝ => L (exp (t • B)) / t ^ 2) (𝓝[>] 0) (𝓝 (L (B ^ 2) / 2)) := by
  sorry

end Coelestis.ParticlePhysics
