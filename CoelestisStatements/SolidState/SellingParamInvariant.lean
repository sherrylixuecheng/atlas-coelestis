import CoelestisStatements.SolidState.SellingDeloneClosure

/-!
# The Selling parameters of a lattice (SS-11)

**Theory.** The six Selling parameters `p_ij = -⟪vᵢ, vⱼ⟫` of an obtuse superbase `v` of a lattice
`L ⊆ ℝ³` (Conway and Sloane call them the conorms) depend on the choice of obtuse superbase only
up to rearrangement: any two obtuse superbases of the same lattice have the same multiset of
Selling parameters (`sellingParam_multiset_eq`). In particular the number of vanishing Selling
parameters is a lattice invariant, although the Selling graph itself is not (the cubic lattice
has a star and a path superbase).

**Setting.** `L = span ℤ (Set.range b)` for a real basis `b` of `EuclideanSpace ℝ (Fin 3)`, with
the notions of `SellingReduction`, `SellingObtuseUniqueness` and `SellingDeloneClosure`.

**Proof.** Every obtuse superbase lies in the Delone class of any other (SS-11 converse,
`obtuse_superbase_deloneReach`). The sum `Σ_{i ≠ j} g(-⟪vᵢ, vⱼ⟫)` over ordered pairs is unchanged
by permutations (reindexing) and by the sign change. Under a Delone move at `(i, j)` with
`⟪vᵢ, vⱼ⟫ = 0`, the new parameters are the old ones with `p_ip` and `p_iq` exchanged
(SS-11.22), so the sum is unchanged. Taking `g` an indicator gives equal multiplicities.

**Not covered.** Holohedries for the zero patterns, the 24 Delaunay sorts and the Bravais types.

Catalogue id: SS-11 (partial). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-- **The Selling parameters are a lattice invariant (as a multiset).** Any two obtuse superbases
of the same lattice in `ℝ³` have the same multiset of six Selling parameters. -/
theorem sellingParam_multiset_eq
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) :
    Finset.univ.val.map (sellingParam w) = Finset.univ.val.map (sellingParam v) := by
  sorry

/-- **The number of vanishing Selling parameters is a lattice invariant.** -/
theorem card_sellingParam_eq_zero_eq
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) :
    (Finset.univ.filter fun m => sellingParam w m = 0).card =
      (Finset.univ.filter fun m => sellingParam v m = 0).card := by
  sorry

end Coelestis.SolidState
