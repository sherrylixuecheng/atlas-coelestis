import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-!
# SS-03 · Norm obstruction for cyclic affine lifts

For an additive translation lattice in an ambient additive group, fix the linear
action of a cyclic point generator and one shift representative. Iterating an
affine lift accumulates the sum of the images of its shift. If the linear part
has period dividing `n`, the lift can satisfy the cyclic relation precisely when
the negative shift sum belongs to the image of the lattice under this norm.
The affine identity applies to arbitrary additive subgroups. The space-group
interpretation uses a lattice invariant under the point action.
This treats one cyclic relation. Simultaneous relations for noncyclic point
groups, conjugacy of extensions and the 230-class enumeration remain open.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.SolidState

/-- The additive norm accumulated by `n` applications of the linear part. -/
def cyclicLiftNorm {V : Type*} [AddCommGroup V] (A : V →+ V) (n : ℕ) (t : V) : V :=
  ∑ j ∈ Finset.range n, (A : V → V)^[j] t

/-- Every iterate of the additive linear part preserves addition. -/
private theorem cyclic_linear_iterate_add {V : Type*} [AddCommGroup V] (A : V →+ V)
    (j : ℕ) (y z : V) :
    (A : V → V)^[j] (y + z) = (A : V → V)^[j] y + (A : V → V)^[j] z := by
  sorry

/-- The affine power decomposes into its linear power and a translation. -/
theorem cyclic_affine_lift_iterate {V : Type*} [AddCommGroup V] (A : V →+ V)
    (n : ℕ) (t x : V) :
    (fun y => A y + t)^[n] x = (A : V → V)^[n] x + cyclicLiftNorm A n t := by
  sorry

/-- The cyclic relation is solvable over the lattice exactly when the orbit sum
of the reference shift can be cancelled by an orbit sum of a lattice vector. -/
theorem cyclic_affine_lift_relator_iff {V : Type*} [AddCommGroup V] (A : V →+ V)
    (L : AddSubgroup V) (n : ℕ) (t : V) (hperiod : ∀ x, (A : V → V)^[n] x = x) :
    (∃ l : L, ∀ x, (fun y => A y + ((l : V) + t))^[n] x = x) ↔
      ∃ l : L, cyclicLiftNorm A n (l : V) = -cyclicLiftNorm A n t := by
  sorry

end Coelestis.SolidState
