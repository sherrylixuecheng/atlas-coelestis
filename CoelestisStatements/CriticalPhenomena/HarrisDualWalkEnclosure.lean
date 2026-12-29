import CoelestisStatements.CriticalPhenomena.HarrisPlanarSeparation
import Mathlib.Tactic

/-!
# CP-43 · An odd dual circuit closes a finite primal boundary

In the dual coordinates of the square lattice, a dual vertex `(a,b)` sits at
`(a+1/2,b+1/2)` and a dual-open bond crosses a closed primal bond.
A closed dual walk of odd left-ray index confines the distinguished primal
site to the finite set of sites with odd index. A primal edge leaving that
set must be closed, by the existing mod-two crossing identity.

Four already-joined dual-open side walks give such an index about the origin:
the left side contributes one as it goes from nonnegative to negative dual
height, and the bottom, right and top sides contribute zero. The existence of
the four rectangular crossings and their corner intersections are separate.
See Bollobás and Riordan, arXiv:math/0410359, Theorem 8 and Figure 5.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid

namespace Coelestis.CriticalPhenomena

/-- A dual-open closed walk of odd ray index at a primal vertex encloses that vertex
in a finite set whose entire primal edge boundary is closed. -/
theorem harris_finite_closed_boundary_of_odd_dual_walk {ω : HarrisConfig}
    {z x : ℤ × ℤ} (D : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk z z)
    (hx : leftRayIndex D x = 1) :
    ∃ S : Set (ℤ × ℤ), S.Finite ∧ x ∈ S ∧ ∀ e ∈ primalEdgeBoundary S, ω e = false := by
  sorry

/-- Four connected dual-open side walks around the origin enclose it in a finite set
with closed primal edge boundary. The walks are listed counterclockwise, starting
at the upper left dual vertex. -/
theorem harris_finite_closed_boundary_of_dual_side_walks {ω : HarrisConfig}
    {nw sw se ne : ℤ × ℤ}
    (left : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk nw sw)
    (bottom : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk sw se)
    (right : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk se ne)
    (top : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk ne nw)
    (hLeft : ∀ p ∈ left.support, p.1 < 0)
    (hBottom : ∀ p ∈ bottom.support, p.2 < 0)
    (hRight : ∀ p ∈ right.support, 0 ≤ p.1)
    (hTop : ∀ p ∈ top.support, 0 ≤ p.2) :
    ∃ S : Set (ℤ × ℤ), S.Finite ∧ (0, 0) ∈ S ∧ ∀ e ∈ primalEdgeBoundary S, ω e = false := by
  sorry

end Coelestis.CriticalPhenomena
