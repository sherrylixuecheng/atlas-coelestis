import Mathlib
import CoelestisStatements.Elasticity.DiscreteBurgersClosure

/-!
# EA-08 · Frank balance and line transport from periodic displacement samples

A tetrahedral link is sampled in the displacement quotient E/L. Each
oriented bond admits a short representative. No antisymmetry or node
balance is assumed. The oriented face circulations lie in L, sum to
zero around each cell and propagate along any chain of two-port cells.
The cell complex is supplied, not reconstructed from atom positions.
-/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.Elasticity

/-- Short representatives determine compatible, lattice-valued face charges.
One incoming and one outgoing face carry the same directed charge if the
two remaining faces are clean. -/
theorem burgers_frank_from_samples {E V : Type*} [NormedAddCommGroup E]
    (L : AddSubgroup E) (r : ℝ)
    (hsep : ∀ a : E, a ∈ L → a ≠ 0 → 2 * r ≤ ‖a‖)
    (q : V → E ⧸ L) (e : V → V → E)
    (hs : ∀ i j, ‖e i j‖ < r)
    (hq : ∀ i j, QuotientAddGroup.mk' L (e i j) = q j - q i) :
    (∀ a b c, burgersTriangle e a b c ∈ L) ∧
    (∀ a b c d, burgersTriangle e b c d + burgersTriangle e a d c +
      burgersTriangle e a b d + burgersTriangle e a c b = 0) ∧
    (∀ a b c d, burgersTriangle e a b d = 0 → burgersTriangle e a c b = 0 →
      burgersTriangle e b c d = burgersTriangle e a c d) := by
  sorry

/-- Induction along adjacent links does not need a global choice of lifts. -/
theorem burgers_transport_sampled_line {E V : Type*} [NormedAddCommGroup E]
    (L : AddSubgroup E) (r : ℝ)
    (hsep : ∀ a : E, a ∈ L → a ≠ 0 → 2 * r ≤ ‖a‖)
    (q : V → E ⧸ L) (e : V → V → E)
    (hs : ∀ i j, ‖e i j‖ < r)
    (hq : ∀ i j, QuotientAddGroup.mk' L (e i j) = q j - q i)
    (B : ℕ → E) (n : ℕ)
    (hlink : ∀ k < n, ∃ a b c d, B k = burgersTriangle e a c d ∧
      B (k+1) = burgersTriangle e b c d ∧ burgersTriangle e a b d = 0 ∧
      burgersTriangle e a c b = 0) : B n = B 0 := by
  sorry

end Coelestis.Elasticity
