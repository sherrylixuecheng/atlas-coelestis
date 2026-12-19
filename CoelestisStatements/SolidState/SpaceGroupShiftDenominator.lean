import Mathlib

/-!
# SS-03 · Finite-denominator representatives of crystallographic shifts

For a finite point group with arbitrary chosen affine lift shifts, assume
their composition defects lie in the translation lattice. Changing origin
by the average shift makes each new shift a lattice vector divided by
the point-group order. In a primitive lattice basis, its coordinates
modulo lattice translations therefore have representatives with numerators
from 0 to |G|−1. This reduces the possible shifts for a fixed integral
action to a finite search. Conjugacy identification and enumeration are
separate.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped BigOperators

/-- A single origin change bounds the denominators of all affine shift representatives. -/
theorem space_group_shift_denominator {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℚ V] (A : G → V →ₗ[ℚ] V) (u : G → V) (L : AddSubgroup V)
    (hDefect : ∀ g h, u g + A g (u h) - u (g * h) ∈ L) :
    ∃ p : V, ∀ g, (Fintype.card G : ℚ) • (u g + A g p - p) ∈ L := by
  sorry

/-- A rational coordinate with denominator dividing n has a residue numerator in Fin n. -/
theorem space_group_shift_residue (n : ℕ) (hn : 0 < n) (q : ℚ) (k : ℤ)
    (hq : (n : ℚ) * q = (k : ℚ)) :
    ∃ j : Fin n, ∃ z : ℤ, q = (j.val : ℚ) / n + z := by
  sorry

end Coelestis.SolidState
