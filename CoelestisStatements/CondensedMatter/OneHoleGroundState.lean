import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Positive-vector ground-state comparison for one-hole hopping (CD-48, related to CD-11)

The sign convention is H = -W with symmetric, entrywise nonnegative W.
Assume a positive eigenvector p has been found. The shifted quadratic form
is a sum of weighted squares of differences of the ratios ψᵢ/pᵢ.
This is the ground-energy step for real hopping. The identification of p
with a saturated-spin vector from the Hubbard model requires separate work.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open scoped BigOperators

/-- Ground-state transform for symmetric, sign-definite finite hopping. -/
theorem oneHole_groundState_transform {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (p : ι → ℝ) (k : ℝ)
    (hsym : ∀ i j, W i j = W j i) (hW : ∀ i j, 0 ≤ W i j)
    (hp : ∀ i, 0 < p i) (heigen : ∀ i, ∑ j, W i j * p j = k * p i)
    (r : ι → ℝ) :
    2 * (k * (∑ i, (p i * r i) ^ 2) -
      ∑ i, ∑ j, W i j * (p i * r i) * (p j * r j)) =
      ∑ i, ∑ j, W i j * p i * p j * (r i - r j) ^ 2 ∧
    0 ≤ k * (∑ i, (p i * r i) ^ 2) -
      ∑ i, ∑ j, W i j * (p i * r i) * (p j * r j) := by
  sorry

end Coelestis.CondensedMatter
