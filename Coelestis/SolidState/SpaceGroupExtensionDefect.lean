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
  simp only [spaceGroupDefect, smul_sub, smul_add, mul_smul, mul_assoc]
  abel

theorem space_group_defect_eq_zero_of_hom
    {G V : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V]
    (u : G → V) (hu : ∀ g h, u (g * h) = u g + g • u h) :
    ∀ g h, spaceGroupDefect u g h = 0 := by
  intro g h
  simp [spaceGroupDefect, hu]

/-- Multiplication by the point-group order makes the defect a lattice coboundary. -/
theorem space_group_defect_annihilated {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [DistribMulAction G V] (u : G → V) (L : AddSubgroup V)
    (hL : ∀ g h, spaceGroupDefect u g h ∈ L) :
    ∃ b : G → L, ∀ g h,
      Fintype.card G • spaceGroupDefect u g h =
        (b g : V) + g • (b h : V) - (b (g * h) : V) := by
  let B (g : G) := ∑ k, spaceGroupDefect u g k
  refine ⟨fun g => ⟨B g, L.sum_mem fun k _ => hL g k⟩, fun g h => ?_⟩
  change Fintype.card G • spaceGroupDefect u g h = B g + g • B h - B (g * h)
  have hsum :
      (∑ k : G, (spaceGroupDefect u g h + spaceGroupDefect u (g * h) k)) =
        ∑ k : G, (g • spaceGroupDefect u h k + spaceGroupDefect u g (h * k)) := by
    exact Finset.sum_congr rfl fun k _ => space_group_defect_cocycle u g h k
  have hShift : (∑ k : G, spaceGroupDefect u g (h * k)) = B g :=
    Equiv.sum_comp (Equiv.mulLeft h) (spaceGroupDefect u g)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.smul_sum, hShift] at hsum
  exact eq_sub_of_add_eq (by simpa [B, add_comm] using hsum)

end Coelestis.SolidState
