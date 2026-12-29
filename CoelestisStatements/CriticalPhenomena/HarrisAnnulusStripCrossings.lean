import CoelestisStatements.CriticalPhenomena.BurtonKeaneTrifurcation
import CoelestisStatements.CriticalPhenomena.HarrisRectangleWalkIntersection
import CoelestisStatements.CriticalPhenomena.HarrisDualWalkEnclosure
import Mathlib.Tactic

/-!
# CP-122 · Annular enclosure from four dual-open strip crossings

On the square lattice, four dual-open walks crossing the full length of their
respective strips in a square annulus force a finite closed primal boundary
around the origin. At each corner, trim the two walks to the common rectangle
and use the rectangle intersection theorem. Join the four shared vertices
along the original walks and apply the dual enclosure theorem.

The four crossings are hypotheses. Their probabilities and an RSW bound are
outside this deterministic statement. See Bollobás and Riordan,
arXiv:math/0410359, Theorem 8 and Figure 5.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid

namespace Coelestis.CriticalPhenomena


/-- Perpendicular walks crossing the overlap of two strips share a lattice vertex.
The walks may extend farther along their respective strips. -/
theorem harris_strip_walks_share_vertex (a b c d : ℤ)
    {G : SimpleGraph (ℤ × ℤ)} (hG : G ≤ gridGraphZ2)
    {u v z w : ℤ × ℤ} (P : G.Walk u v) (Q : G.Walk z w)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hu : u.1 ≤ a) (hv : b ≤ v.1) (hz : z.2 ≤ c) (hw : d ≤ w.2)
    (hP : ∀ x ∈ P.support, c ≤ x.2 ∧ x.2 ≤ d)
    (hQ : ∀ x ∈ Q.support, a ≤ x.1 ∧ x.1 ≤ b) :
    ∃ x, x ∈ P.support ∧ x ∈ Q.support := by
  sorry

/-- Four dual-open crossings of the square annulus strips force a finite set
containing the origin with closed primal edge boundary. -/
theorem harris_finite_closed_boundary_of_dual_strip_crossings {ω : HarrisConfig}
    (R r : ℤ) (hr : 0 < r) (hrR : r ≤ R)
    {l₀ l₁ b₀ b₁ e₀ e₁ t₀ t₁ : ℤ × ℤ}
    (left : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk l₀ l₁)
    (bottom : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk b₀ b₁)
    (right : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk e₀ e₁)
    (top : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk t₀ t₁)
    (hl₀ : l₀.2 = -R) (hl₁ : l₁.2 = R) (hb₀ : b₀.1 = -R) (hb₁ : b₁.1 = R)
    (he₀ : e₀.2 = -R) (he₁ : e₁.2 = R) (ht₀ : t₀.1 = -R) (ht₁ : t₁.1 = R)
    (hLeft : ∀ x ∈ left.support, -R ≤ x.1 ∧ x.1 ≤ -r)
    (hBottom : ∀ x ∈ bottom.support, -R ≤ x.2 ∧ x.2 ≤ -r)
    (hRight : ∀ x ∈ right.support, r ≤ x.1 ∧ x.1 ≤ R)
    (hTop : ∀ x ∈ top.support, r ≤ x.2 ∧ x.2 ≤ R) :
    ∃ S : Set (ℤ × ℤ), S.Finite ∧ (0, 0) ∈ S ∧ ∀ e ∈ primalEdgeBoundary S, ω e = false := by
  sorry

end Coelestis.CriticalPhenomena
