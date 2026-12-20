import Coelestis.SolidState.SpaceGroupExtensionDefect
/-!
# SS-03 · Finite point-group defect assembly

The classical Fedorov/Schoenflies classification begins by encoding affine lifts by
translation defects. This assembly combines the cocycle identity with the finite-group
order annihilation lemma. It does not enumerate the 230 space groups.
Reference: Fedorov's crystallographic space-group classification.
-/
set_option autoImplicit false
namespace Coelestis.SolidState
open scoped BigOperators
 theorem space_group_defect_assembly
    {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [DistribMulAction G V]
    (u : G → V) (L : AddSubgroup V)
    (hL : ∀ g h, spaceGroupDefect u g h ∈ L) :
    (∀ g h k, spaceGroupDefect u g h + spaceGroupDefect u (g * h) k =
      g • spaceGroupDefect u h k + spaceGroupDefect u g (h * k)) ∧
    (∃ b : G → L, ∀ g h, Fintype.card G • spaceGroupDefect u g h =
      (b g : V) + g • (b h : V) - (b (g * h) : V)) := by
  exact ⟨fun g h k => space_group_defect_cocycle u g h k,
    space_group_defect_annihilated u L hL⟩
end Coelestis.SolidState
