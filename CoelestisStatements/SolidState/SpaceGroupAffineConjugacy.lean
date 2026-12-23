import CoelestisStatements.SolidState.FiniteSpaceGroupSplitting

/-!
# SS-36 · Affine lift classes for a fixed rational point-group action

Fix a finite point group, its rational representation and a translation lattice.
Each lattice-valued two-cocycle is the defect of rational affine shifts, obtained
by averaging one cocycle argument. Two systems of lifts differ by an origin
translation and lattice representatives exactly when their defects differ by a
lattice coboundary. The action of linear lattice normalizers and the enumeration
of space groups are outside this result.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.SolidState

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]

/-- Translation defect of representatives of a rational point-group action. -/
def affineLiftDefect (A : G → V →ₗ[ℚ] V) (u : G → V) (g h : G) : V :=
  u g + A g (u h) - u (g * h)

/-- Every lattice-valued two-cocycle arises from a rational system of lifts. -/
theorem space_group_realize_lattice_cocycle [Fintype G]
    (A : G → V →ₗ[ℚ] V) (L : AddSubgroup V) (c : G → G → L)
    (hc : ∀ g h k, (c g h : V) + c (g * h) k = A g (c h k) + c g (h * k)) :
    ∃ u : G → V, ∀ g h, affineLiftDefect A u g h = c g h := by
  sorry

/-- Equality of defect classes detects origin conjugacy with lattice corrections. -/
theorem space_group_origin_conjugacy_iff [Fintype G]
    (A : G → V →ₗ[ℚ] V) (u v : G → V) (L : AddSubgroup V)
    (hAction : ∀ g h x, A (g * h) x = A g (A h x)) :
    (∃ b : G → L, ∀ g h,
      affineLiftDefect A v g h - affineLiftDefect A u g h =
        affineLiftDefect A (fun k => (b k : V)) g h) ↔
    ∃ (b : G → L) (p : V), ∀ g, v g = u g + (b g : V) + (p - A g p) := by
  sorry

end Coelestis.SolidState
