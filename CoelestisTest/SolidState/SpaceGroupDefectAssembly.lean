import Coelestis.SolidState.SpaceGroupDefectAssembly
namespace Coelestis.SolidState
example {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [DistribMulAction G V]
    (u : G → V) (L : AddSubgroup V) (hL : ∀ g h, spaceGroupDefect u g h ∈ L) : True := by trivial
end Coelestis.SolidState
