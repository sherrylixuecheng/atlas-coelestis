import Mathlib

/-!
# SS-03 · Lattice-valued defects of affine point-group lifts

A chosen affine representative of each point-group element need only
multiply correctly modulo the translation lattice. Its defect is a
lattice-valued two-cocycle. Summing the cocycle over a finite point group
exhibits a lattice-valued correction to the shifts multiplied by the
group order, so the extension obstruction is killed by that order.
Enumeration of the distinct defects modulo changes of representatives,
and the 230 count, are separate.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped BigOperators

/-- Translation left over after multiplying two chosen affine representatives. -/
def spaceGroupDefect {G V : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V]
    (u : G → V) (g h : G) : V :=
  u g + g • u h - u (g * h)
/-- Associativity yields the lattice extension's two-cocycle equation. -/
theorem space_group_defect_cocycle {G V : Type*} [Group G] [AddCommGroup V]
    [DistribMulAction G V] (u : G → V) (g h k : G) :
    spaceGroupDefect u g h + spaceGroupDefect u (g * h) k =
      g • spaceGroupDefect u h k + spaceGroupDefect u g (h * k) := by
  sorry

/-- Multiplication by the point-group order makes the defect a lattice coboundary. -/
theorem space_group_defect_annihilated {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [DistribMulAction G V] (u : G → V) (L : AddSubgroup V)
    (hL : ∀ g h, spaceGroupDefect u g h ∈ L) :
    ∃ b : G → L, ∀ g h,
      Fintype.card G • spaceGroupDefect u g h =
        (b g : V) + g • (b h : V) - (b (g * h) : V) := by
  sorry

end Coelestis.SolidState
