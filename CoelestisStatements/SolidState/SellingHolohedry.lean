import CoelestisStatements.SolidState.SellingDeloneClosure

/-!
# The lattice point group through obtuse superbases (SS-11)

**Theory.** The holohedry (lattice point group) of a lattice `L ⊆ ℝ³` is the group of linear
isometries of `ℝ³` mapping `L` onto itself. Fix an obtuse superbase `v` of `L`. Then:

* two superbases of `L` with the same off-diagonal inner products are related by a unique lattice
  isometry (`superbase_gram_linearIsometry`, generalising SS-11.14 from permutations of `v` to
  arbitrary second superbases);
* `f ↦ f ∘ v` is a bijection from the lattice isometries onto the superbases of `L` with the same
  off-diagonal inner products as `v` (`latticeIsometry_comp_superbase`,
  `existsUnique_latticeIsometry`, `card_latticeIsometry`);
* by the listing of obtuse superbases (SS-11), each such superbase is `±` a permutation of a listed
  family; so the holohedry is in bijection with the signed permutations of listed families that
  preserve the Selling parameters (`latticeIsometry_iff_table`).

**Setting.** `L = span ℤ (Set.range b)` for a real basis `b` of `EuclideanSpace ℝ (Fin 3)`.

**Not covered.** The count of the holohedry for each Selling graph and equality pattern of the
Selling parameters, the seven crystal systems and the Bravais types.

Catalogue id: SS-11 (partial). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-- The lattice isometries of `L`: linear isometries of `ℝ³` mapping `L` onto `L`. -/
def LatticeIsometry (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) : Type :=
  {f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) //
    (∀ x ∈ L, f x ∈ L) ∧ ∀ y ∈ L, ∃ x ∈ L, f x = y}

/-- **Superbases with equal Selling parameters are related by a lattice isometry.** If `v` and
`w` are superbases of `L` with `⟪wᵢ, wⱼ⟫ = ⟪vᵢ, vⱼ⟫` for `i ≠ j`, there is a linear isometry `f`
of `ℝ³` with `f vᵢ = wᵢ` that maps `L` onto `L`. -/
theorem superbase_gram_linearIsometry
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hw : IsSuperbase (span ℤ (Set.range b)) w)
    (hGramOff : ∀ i j, i ≠ j → ⟪w i, w j⟫ = ⟪v i, v j⟫) :
    ∃ f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ i, f (v i) = w i) ∧
        (∀ x ∈ span ℤ (Set.range b), f x ∈ span ℤ (Set.range b)) ∧
        (∀ y ∈ span ℤ (Set.range b), ∃ x ∈ span ℤ (Set.range b), f x = y) := by
  sorry

/-- The superbases of `L` with the same off-diagonal inner products as `v`. -/
def GramSuperbase (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Type :=
  {w : Fin 4 → EuclideanSpace ℝ (Fin 3) //
    IsSuperbase L w ∧ ∀ i j, i ≠ j → ⟪w i, w j⟫ = ⟪v i, v j⟫}

/-- **Lattice isometries move superbases to Gram-equal superbases.** -/
theorem latticeIsometry_comp_superbase
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (f : LatticeIsometry (span ℤ (Set.range b))) :
    IsSuperbase (span ℤ (Set.range b)) (f.1 ∘ v) ∧
      ∀ i j, i ≠ j → ⟪(f.1 ∘ v) i, (f.1 ∘ v) j⟫ = ⟪v i, v j⟫ := by
  sorry

/-- **The holohedry acts simply transitively on Gram-equal superbases.** For a superbase `v` of `L`
and every superbase `w` of `L` with the same off-diagonal inner products, exactly one lattice
isometry `f` satisfies `f ∘ v = w`. -/
theorem existsUnique_latticeIsometry
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hw : IsSuperbase (span ℤ (Set.range b)) w)
    (hGram : ∀ i j, i ≠ j → ⟪w i, w j⟫ = ⟪v i, v j⟫) :
    ∃! f : LatticeIsometry (span ℤ (Set.range b)), f.1 ∘ v = w := by
  sorry

/-- **Order of the holohedry.** The number of lattice isometries equals the number of superbases of
`L` with the same off-diagonal inner products as a fixed superbase `v`. -/
theorem card_latticeIsometry
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) :
    Nat.card (LatticeIsometry (span ℤ (Set.range b))) =
      Nat.card (GramSuperbase (span ℤ (Set.range b)) v) := by
  sorry

/-- **The holohedry through the table.** Let `v` be an obtuse superbase of `L` whose Selling graph
is the representative graph `r`. A family `w` is `f ∘ v` for a lattice isometry `f` if and only if
`w = ± (k ↦ Σᵢ x (σ k) i • vᵢ)` for an entry `x` of `superbaseTable r` and a permutation `σ`
such that `w` has the same off-diagonal inner products as `v`. -/
theorem latticeIsometry_iff_table
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) (r : Fin 6)
    (hr : sellingGraph v = sellingGraphRep r) :
    (∃ f : LatticeIsometry (span ℤ (Set.range b)), w = f.1 ∘ v) ↔
      (∃ x ∈ superbaseTable r, ∃ σ : Equiv.Perm (Fin 4),
        (w = (fun k => sellingComb v (x (σ k))) ∨ w = -(fun k => sellingComb v (x (σ k))))) ∧
        ∀ i j, i ≠ j → ⟪w i, w j⟫ = ⟪v i, v j⟫ := by
  sorry

end Coelestis.SolidState
