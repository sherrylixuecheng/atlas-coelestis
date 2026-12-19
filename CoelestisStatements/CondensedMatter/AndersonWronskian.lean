import Mathlib

/-!
# CD-07 · Discrete Wronskian and simplicity for decaying half-line states

The nearest-neighbor Anderson recurrence preserves the two-solution
Wronskian for every potential, including each realization of a random
potential. Two solutions vanishing at infinity have zero Wronskian.
Uniqueness of the recurrence from its two initial values then gives
simplicity among decaying states. The probabilistic proof that the
spectrum consists of such states and that their decay is exponential
is separate.
-/

open Filter
open scoped Topology
set_option autoImplicit false
namespace Coelestis.CondensedMatter

/-- The Wronskian of two solutions of the same second-order recurrence. -/
def andersonWronskian (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  u n * v (n + 1) - u (n + 1) * v n

/-- Conservation uses only equality of the two local transfer equations. -/
theorem anderson_wronskian_constant (V : ℕ → ℝ) (E : ℝ) (u v : ℕ → ℝ)
    (hu : ∀ n, u (n + 2) = (E - V (n + 1)) * u (n + 1) - u n)
    (hv : ∀ n, v (n + 2) = (E - V (n + 1)) * v (n + 1) - v n) :
    ∀ n, andersonWronskian u v n = andersonWronskian u v 0 := by
  sorry

/-- Two decaying half-line solutions at the same energy are proportional
when one has a nonzero initial pair. -/
theorem anderson_decaying_solution_unique (V : ℕ → ℝ) (E : ℝ) (u v : ℕ → ℝ)
    (hu : ∀ n, u (n + 2) = (E - V (n + 1)) * u (n + 1) - u n)
    (hv : ∀ n, v (n + 2) = (E - V (n + 1)) * v (n + 1) - v n)
    (hu₀ : Tendsto u atTop (𝓝 0)) (hv₀ : Tendsto v atTop (𝓝 0))
    (hNonzero : u 0 ≠ 0 ∨ u 1 ≠ 0) :
    ∃ c : ℝ, ∀ n, v n = c * u n := by
  sorry

end Coelestis.CondensedMatter
