import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential decay from a Simon–Lieb finite-size bound (CP-45)

At each center, a finite boundary has nonnegative weights totaling at most q < 1.
The pair function is bounded above by 1 and, beyond distance R, is bounded by
the weighted sum over that boundary. Each boundary site is at distance at
most R from the center. Iterating the assumed bound gives a factor q for
each full block of length R, by the triangle inequality.

This is the iteration step of the Simon–Lieb finite-size criterion. The
construction of the Ising Gibbs correlations and proof of their cut
inequality are outside its scope.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

variable {V : Type*} (distance : V → V → ℕ) (corr : V → V → ℝ)
  (boundary : V → Finset V) (weight : V → V → ℝ) (R : ℕ) (q : ℝ)

/-- Each full block of distance supplies one factor of the boundary mass bound. -/
theorem simonLieb_le_pow
    (hTriangle : ∀ x z y, distance x y ≤ distance x z + distance z y)
    (hRange : ∀ x z, z ∈ boundary x → distance x z ≤ R)
    (hWeight : ∀ x z, z ∈ boundary x → 0 ≤ weight x z)
    (hMass : ∀ x, (∑ z ∈ boundary x, weight x z) ≤ q)
    (hUpper : ∀ x y, corr x y ≤ 1)
    (hCut : ∀ x y, R ≤ distance x y →
      corr x y ≤ ∑ z ∈ boundary x, weight x z * corr z y)
    (n : ℕ) (x y : V) (hDistance : n * R ≤ distance x y) :
    corr x y ≤ q ^ n := by
  sorry

/-- A positive boundary mass bound below one gives rate `-log q / R`
and prefactor `1 / q`. -/
theorem simonLieb_le_exp
    (hR : 0 < R) (hq : 0 < q) (hqOne : q < 1)
    (hTriangle : ∀ x z y, distance x y ≤ distance x z + distance z y)
    (hRange : ∀ x z, z ∈ boundary x → distance x z ≤ R)
    (hWeight : ∀ x z, z ∈ boundary x → 0 ≤ weight x z)
    (hMass : ∀ x, (∑ z ∈ boundary x, weight x z) ≤ q)
    (hUpper : ∀ x y, corr x y ≤ 1)
    (hCut : ∀ x y, R ≤ distance x y →
      corr x y ≤ ∑ z ∈ boundary x, weight x z * corr z y)
    (x y : V) :
    corr x y ≤ Real.exp (((distance x y : ℝ) / (R : ℝ) - 1) * Real.log q) := by
  sorry

end Coelestis.CriticalPhenomena
