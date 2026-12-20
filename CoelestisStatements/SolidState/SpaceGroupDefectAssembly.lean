import CoelestisStatements.SolidState.SpaceGroupExtensionDefect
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
      (b g : V) + g • (b h : V) - (b (g * h) : V)) := by sorry
end Coelestis.SolidState
