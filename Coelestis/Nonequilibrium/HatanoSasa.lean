import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# NE-20 · Hatano–Sasa equality for a finite switched Markov chain

At each step the protocol first changes its stationary law and then applies the
Markov kernel preserving the new law. The initial state has the first stationary
law. All stationary weights are positive. The recursion sums the tilted path
weight by destination, so no explicit path enumeration is needed. The same
statement applies to finite-state jump processes run at fixed controls between
switches when their transition matrices satisfy the given stationarity condition.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.Nonequilibrium

/-- Endpoint weight after tilting each path by the exponential of minus the
sum of changes in minus log stationary mass at its pre-transition states. -/
noncomputable def hatanoSasaEndpoint {S : Type*} [Fintype S] (p : ℕ → S → ℝ)
    (K : ℕ → S → S → ℝ) : ℕ → S → ℝ
  | 0, j => p 0 j
  | n + 1, j => ∑ i, hatanoSasaEndpoint p K n i *
      Real.exp (Real.log (p (n + 1) i) - Real.log (p n i)) * K n i j

/-- The tilted ensemble has the current stationary endpoint law. -/
theorem hatanoSasa_endpoint_eq_stationary {S : Type*} [Fintype S] (p : ℕ → S → ℝ)
    (K : ℕ → S → S → ℝ) (hPositive : ∀ n i, 0 < p n i)
    (hStationary : ∀ n j, ∑ i, p (n + 1) i * K n i j = p (n + 1) j) :
    ∀ n j, hatanoSasaEndpoint p K n j = p n j := by
  intro n
  induction n with
  | zero => intro j; rfl
  | succ n ih =>
      intro j
      rw [hatanoSasaEndpoint, ← hStationary n j]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih, Real.exp_sub, Real.exp_log (hPositive (n + 1) i),
        Real.exp_log (hPositive n i)]
      congr 1
      field_simp [(hPositive n i).ne']

/-- The expectation of the exponential Hatano–Sasa weight is one. Kernel
nonnegativity and row normalization make the recursion an expectation. -/
theorem hatanoSasa_exponential_average_eq_one {S : Type*} [Fintype S] (p : ℕ → S → ℝ)
    (K : ℕ → S → S → ℝ) (hPositive : ∀ n i, 0 < p n i)
    (hMass : ∀ n, ∑ i, p n i = 1)
    (_hKernelNonnegative : ∀ n i j, 0 ≤ K n i j)
    (_hKernelMass : ∀ n i, ∑ j, K n i j = 1)
    (hStationary : ∀ n j, ∑ i, p (n + 1) i * K n i j = p (n + 1) j)
    (n : ℕ) : ∑ j, hatanoSasaEndpoint p K n j = 1 := by
  simpa only [hatanoSasa_endpoint_eq_stationary p K hPositive hStationary] using hMass n

end Coelestis.Nonequilibrium
