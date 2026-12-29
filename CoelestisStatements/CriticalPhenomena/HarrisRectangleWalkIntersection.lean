import CoelestisStatements.CriticalPhenomena.HarrisPlanarSeparation
import Mathlib.Tactic

/-!
# CP-43 · Intersection of perpendicular walks in one lattice rectangle

A left-to-right walk and a bottom-to-top walk of the square grid, both
confined to the same closed integer rectangle, share a vertex. Extend the
first walk one step to the right and the second walk one step down, so their
endpoints have the offsets needed for the primal–dual crossing identity.
The three exterior ray parities vanish, and the parity on the right is one.
A primal–dual crossing shares a vertex when the two steps are indexed in
the common integer grid. This vertex belongs to both original walks, since
the two added vertices lie outside the rectangle in different coordinates.

This is a deterministic ingredient for the corner geometry of the
Bollobás–Riordan annulus argument. See arXiv:math/0410359, Figure 5.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid

namespace Coelestis.CriticalPhenomena

/-- Any perpendicular lattice crossings of the same closed rectangle intersect at a vertex.
The first walk starts at the left side, and the second at the bottom side. -/
theorem harris_rectangle_walks_share_vertex (a b c d : ℤ)
    {u v z w : ℤ × ℤ} (P : gridGraphZ2.Walk u v) (Q : gridGraphZ2.Walk z w)
    (hu : u.1 = a) (hv : v.1 = b) (hz : z.2 = c) (hw : w.2 = d)
    (hP : ∀ x ∈ P.support, a ≤ x.1 ∧ x.1 ≤ b ∧ c ≤ x.2 ∧ x.2 ≤ d)
    (hQ : ∀ x ∈ Q.support, a ≤ x.1 ∧ x.1 ≤ b ∧ c ≤ x.2 ∧ x.2 ≤ d) :
    ∃ x, x ∈ P.support ∧ x ∈ Q.support := by
  sorry

end Coelestis.CriticalPhenomena
