import Mathlib

/-!
# SS-03 · Simultaneous affine relations for a Klein point group

For two commuting involutive point generators the affine lift relations
are two square conditions and a third commutator condition. Solving the
three conditions after lattice shifts is equivalent to choosing lifts
with a common fixed origin. The reverse implication uses the barycenter
of the four-point affine orbit. This gives a splitting criterion for
one noncyclic point group. It does not enumerate the crystallographic
lattices, classify the nonsplit extensions, or give the total count.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The square and commutator relations of a pair of point generators
reduce to explicit translation equations. -/
theorem klein_affine_relators (A B : V →ₗ[ℚ] V) (t u : V)
    (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = x)
    (hAB : ∀ x, A (B x) = B (A x)) :
    let f := fun x => A x + t
    let g := fun x => B x + u
    ((∀ x, f (f x) = x) ∧ (∀ x, g (g x) = x) ∧ (∀ x, f (g x) = g (f x))) ↔
      A t + t = 0 ∧ B u + u = 0 ∧ A u + t = B t + u := by
  sorry

/-- Lift relations for the two generators hold exactly when they
share a fixed origin. The assumptions on the linear parts are the
Klein-group relations. -/
theorem klein_affine_fixed_origin (A B : V →ₗ[ℚ] V) (t u : V)
    (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = x)
    (hAB : ∀ x, A (B x) = B (A x)) :
    (∃ p : V, A p + t = p ∧ B p + u = p) ↔
      A t + t = 0 ∧ B u + u = 0 ∧ A u + t = B t + u := by
  sorry

/-- For an invariant translation lattice, simultaneous cancellation of
the three affine relators gives the origin-shift criterion for a split
Klein lift. No lattice correction is allowed in the resulting origin. -/
theorem klein_lattice_lift_split (A B : V →ₗ[ℚ] V) (L : AddSubgroup V) (t u : V)
    (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = x)
    (hAB : ∀ x, A (B x) = B (A x)) :
    (∃ l m : L, ∃ p : V, A p + ((l : V) + t) = p ∧ B p + ((m : V) + u) = p) ↔
      ∃ l m : L,
        A ((l : V) + t) + ((l : V) + t) = 0 ∧
        B ((m : V) + u) + ((m : V) + u) = 0 ∧
        A ((m : V) + u) + ((l : V) + t) = B ((l : V) + t) + ((m : V) + u) := by
  sorry

end Coelestis.SolidState
