import Mathlib

/-!
# SS-03 · Lattice correction and a fixed origin for finite point groups

For a finite point group acting linearly on a rational vector space,
affine shifts define a group action exactly when they obey the
translation cocycle relations. Such an affine action fixes the
barycenter of the orbit of zero. Conversely, any choice of shifts
fixing an origin obeys all relations. Applying both directions to
lattice corrections gives a splitting criterion simultaneously for
all point-group relations. This does not enumerate extension classes
or crystallographic lattices.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

open scoped BigOperators

/-- Finite affine actions have a common fixed origin, obtained by averaging an orbit. -/
theorem finite_affine_shift_fixed_origin {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℚ V] (A : G → V →ₗ[ℚ] V) (u : G → V)
    (hAction : ∀ g h x, A (g * h) x = A g (A h x)) :
    (∀ g h, u (g * h) = A g (u h) + u g) ↔ ∃ p : V, ∀ g, A g p + u g = p := by
  sorry

/-- Lattice corrections solve all relations exactly when corrected lifts share an origin. -/
theorem finite_spaceGroup_lattice_splitting {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℚ V] (A : G → V →ₗ[ℚ] V) (t : G → V)
    (L : AddSubgroup V) (hAction : ∀ g h x, A (g * h) x = A g (A h x)) :
    (∃ l : G → L, ∀ g h, (l (g * h) : V) + t (g * h) =
      A g ((l h : V) + t h) + ((l g : V) + t g)) ↔
      ∃ (l : G → L) (p : V), ∀ g, A g p + ((l g : V) + t g) = p := by
  sorry

end Coelestis.SolidState
