import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Positive-vector ground-state comparison for one-hole hopping (CD-49, related to CD-11)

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
  have hleft : (∑ i, ∑ j, W i j * p i * p j * (r i) ^ 2) =
      k * (∑ i, (p i * r i) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (∑ j, W i j * p j) * (p i * r i ^ 2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by rw [heigen]; ring
  have hright : (∑ i, ∑ j, W i j * p i * p j * (r j) ^ 2) =
      k * (∑ i, (p i * r i) ^ 2) := by
    rw [Finset.sum_comm, ← hleft]
    exact Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by rw [hsym j i]; ring))
  have heq :
      (∑ i, ∑ j, W i j * p i * p j * (r i - r j) ^ 2) =
        (∑ i, ∑ j, W i j * p i * p j * (r i) ^ 2) +
        (∑ i, ∑ j, W i j * p i * p j * (r j) ^ 2) -
        2 * (∑ i, ∑ j, W i j * (p i * r i) * (p j * r j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by ring))
  rw [hleft, hright] at heq
  constructor
  · rw [heq]; ring
  · have hn : 0 ≤ ∑ i, ∑ j, W i j * p i * p j * (r i - r j) ^ 2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hW i j) (hp i).le) (hp j).le) (sq_nonneg _)))
    rw [heq] at hn
    linarith

end Coelestis.CondensedMatter
