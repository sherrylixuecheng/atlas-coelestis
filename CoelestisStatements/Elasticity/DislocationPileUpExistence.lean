import CoelestisStatements.Elasticity.DislocationPileUpComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# EA-13 · Existence of every finite ordered dislocation pile-up

For n mobile like dislocations on a straight slip line, a pinned site p,
positive reciprocal interaction A and positive driving stress τ, there
exists a unique strictly ordered equilibrium of the discrete force law.
The case n = 0 has just the pinned site.

For n > 0, maximize the product of all positive pair distances on the
closed ordered simplex with total displacement from the pin equal to A/τ
times the number of pairs. A positive trial product excludes collisions at
a maximizer. A one-coordinate variation followed by rescaling preserves
the total displacement. Its logarithmic derivative gives the reciprocal
glide balance. The existing comparison theorem supplies uniqueness.
Selecting the count for a prescribed grain size and passing to the
continuum remain separate results.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- A pile-up with a prescribed finite mobile count and a fixed pin has
exactly one strictly ordered reciprocal-force equilibrium. -/
theorem discretePileUp_equilibrium_existsUnique (n : ℕ) (p A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) :
    ∃! x : Fin (n + 1) → ℝ,
      x 0 = p ∧ StrictMono x ∧
        ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0 := by
  sorry

end Coelestis.Elasticity
