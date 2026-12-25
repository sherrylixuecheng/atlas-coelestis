import Coelestis.SolidState.SellingDeloneClosure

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

private theorem inner_self_eq_neg_sum_erase' {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hSum : ∑ i, v i = 0) (i : Fin 4) :
    ⟪v i, v i⟫ = -∑ j ∈ Finset.univ.erase i, ⟪v i, v j⟫ := by
  have hRow : ∑ j, ⟪v i, v j⟫ = 0 := by rw [← inner_sum, hSum, inner_zero_right]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hRow
  linarith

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
  set L := span ℤ (Set.range b) with hL
  have hGram : ∀ i j, ⟪w i, w j⟫ = ⟪v i, v j⟫ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [inner_self_eq_neg_sum_erase' hw.1 i, inner_self_eq_neg_sum_erase' hv.1 i]
      congr 1
      exact Finset.sum_congr rfl fun j hj => hGramOff i j (Finset.ne_of_mem_erase hj).symm
    · exact hGramOff i j hij
  have hLI := hv.linearIndependent_succAbove b 0
  let c : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hLI (by simp)
  have hc : ∀ m, c m = v ((0 : Fin 4).succAbove m) := fun m => by
    show (basisOfLinearIndependentOfCardEqFinrank hLI _) m = _
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  let g : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    c.constr ℝ fun m => w ((0 : Fin 4).succAbove m)
  have hgc : ∀ m, g (c m) = w ((0 : Fin 4).succAbove m) := fun m => c.constr_basis ℝ _ m
  have hgv : ∀ i, g (v i) = w i := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have hv0 : v 0 = -∑ m : Fin 3, v ((0 : Fin 4).succAbove m) := by
        have h := hv.1
        rw [Fin.sum_univ_succAbove _ 0] at h
        exact eq_neg_of_add_eq_zero_left h
      have hw0 : w 0 = -∑ m : Fin 3, w ((0 : Fin 4).succAbove m) := by
        have h := hw.1
        rw [Fin.sum_univ_succAbove _ 0] at h
        exact eq_neg_of_add_eq_zero_left h
      rw [hv0, hw0, map_neg, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun m _ => by rw [← hc, hgc]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [← hc, hgc]
  have hInner : ∀ x y, ⟪g x, g y⟫ = ⟪x, y⟫ := by
    have hB : (innerₗ (EuclideanSpace ℝ (Fin 3))).compl₁₂ g g =
        innerₗ (EuclideanSpace ℝ (Fin 3)) := by
      refine LinearMap.ext_basis c c fun i j => ?_
      simp only [LinearMap.compl₁₂_apply, innerₗ_apply_apply, hgc]
      rw [hc, hc]
      exact hGram _ _
    intro x y
    have := LinearMap.congr_fun₂ hB x y
    simp only [LinearMap.compl₁₂_apply, innerₗ_apply_apply] at this
    exact this
  let f := g.isometryOfInner hInner
  have hfv : ∀ i, f (v i) = w i := fun i => hgv i
  let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℤ] EuclideanSpace ℝ (Fin 3) :=
    f.toLinearMap.toAddMonoidHom.toIntLinearMap
  have hT : ∀ x, T x = f x := fun _ => rfl
  have hMap : Submodule.map T L = L := by
    conv_lhs => rw [← hv.2]
    rw [Submodule.map_span, ← Set.range_comp]
    have : (T ∘ v) = w := funext fun i => by simp [hT, hfv]
    rw [this, hw.2]
  refine ⟨f, hfv, ?_, ?_⟩
  · intro x hx
    rw [← hT, ← hMap]
    exact Submodule.mem_map_of_mem hx
  · intro y hy
    rw [← hMap] at hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨x, hx, (hT x).symm⟩

/-- Two linear maps that agree on a superbase are equal. -/
private theorem linearIsometry_ext_superbase
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v)
    {f g : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)} (h : ∀ i, f (v i) = g (v i)) :
    f = g := by
  have hLI := hv.linearIndependent_succAbove b 0
  let c : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hLI (by simp)
  have hc : ∀ m, c m = v ((0 : Fin 4).succAbove m) := fun m => by
    show (basisOfLinearIndependentOfCardEqFinrank hLI _) m = _
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hlin : f.toLinearMap = g.toLinearMap := c.ext fun m => by
    simp only [LinearIsometry.coe_toLinearMap, hc, h]
  exact LinearIsometry.toLinearMap_injective hlin

/-- The superbases of `L` with the same off-diagonal inner products as `v`. -/
def GramSuperbase (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Type :=
  {w : Fin 4 → EuclideanSpace ℝ (Fin 3) //
    IsSuperbase L w ∧ ∀ i j, i ≠ j → ⟪w i, w j⟫ = ⟪v i, v j⟫}

/-- `f ↦ f ∘ v` as a bijection from the lattice isometries onto the Gram-equal superbases. -/
private noncomputable def latticeIsometryEquiv
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) :
    LatticeIsometry (span ℤ (Set.range b)) ≃ GramSuperbase (span ℤ (Set.range b)) v :=
  Equiv.ofBijective
    (fun f => ⟨f.1 ∘ v, by
      refine ⟨⟨?_, ?_⟩, fun i j _ => f.1.inner_map_map (v i) (v j)⟩
      · simp only [Function.comp, ← map_sum, hv.1, map_zero]
      · let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℤ] EuclideanSpace ℝ (Fin 3) :=
          f.1.toLinearMap.toAddMonoidHom.toIntLinearMap
        have hT : T ∘ v = f.1 ∘ v := rfl
        rw [← hT, Set.range_comp, ← Submodule.map_span, hv.2]
        apply le_antisymm
        · rintro _ ⟨x, hx, rfl⟩
          exact f.2.1 x hx
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := f.2.2 y hy
          exact ⟨x, hx, rfl⟩⟩)
    ⟨fun f g hfg => by
      have h := congrArg Subtype.val hfg
      exact Subtype.ext (linearIsometry_ext_superbase b hv fun i => congrFun h i),
    fun w => by
      obtain ⟨f, hf, hInto, hOnto⟩ := superbase_gram_linearIsometry b hv w.2.1 w.2.2
      exact ⟨⟨f, hInto, hOnto⟩, Subtype.ext (funext hf)⟩⟩

/-- **Lattice isometries move superbases to Gram-equal superbases.** -/
theorem latticeIsometry_comp_superbase
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (f : LatticeIsometry (span ℤ (Set.range b))) :
    IsSuperbase (span ℤ (Set.range b)) (f.1 ∘ v) ∧
      ∀ i j, i ≠ j → ⟪(f.1 ∘ v) i, (f.1 ∘ v) j⟫ = ⟪v i, v j⟫ :=
  (latticeIsometryEquiv b hv f).2

/-- **The holohedry acts simply transitively on Gram-equal superbases.** For a superbase `v` of `L`
and every superbase `w` of `L` with the same off-diagonal inner products, exactly one lattice
isometry `f` satisfies `f ∘ v = w`. -/
theorem existsUnique_latticeIsometry
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hw : IsSuperbase (span ℤ (Set.range b)) w)
    (hGram : ∀ i j, i ≠ j → ⟪w i, w j⟫ = ⟪v i, v j⟫) :
    ∃! f : LatticeIsometry (span ℤ (Set.range b)), f.1 ∘ v = w := by
  let w' : GramSuperbase (span ℤ (Set.range b)) v := ⟨w, hw, hGram⟩
  refine ⟨(latticeIsometryEquiv b hv).symm w', ?_, ?_⟩
  · exact congrArg Subtype.val ((latticeIsometryEquiv b hv).apply_symm_apply w')
  · intro g hg
    apply (latticeIsometryEquiv b hv).injective
    rw [(latticeIsometryEquiv b hv).apply_symm_apply w']
    exact Subtype.ext hg

/-- **Order of the holohedry.** The number of lattice isometries equals the number of superbases of
`L` with the same off-diagonal inner products as a fixed superbase `v`. -/
theorem card_latticeIsometry
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) :
    Nat.card (LatticeIsometry (span ℤ (Set.range b))) =
      Nat.card (GramSuperbase (span ℤ (Set.range b)) v) :=
  Nat.card_congr (latticeIsometryEquiv b hv)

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
  constructor
  · rintro ⟨f, rfl⟩
    have hW := (latticeIsometryEquiv b hv f).2
    obtain ⟨hS, hO⟩ := hv.map_isometry hObt f.1 f.2.1 f.2.2
    exact ⟨obtuse_superbase_mem_superbaseTable b hv hObt hS hO r hr, hW.2⟩
  · rintro ⟨⟨x, hx, σ, hw⟩, hGram⟩
    have hT := (superbaseTable_isObtuse hv hObt r hr x hx).1
    have hS : IsSuperbase (span ℤ (Set.range b)) w := by
      have hσ := hT.comp_perm σ
      rcases hw with rfl | rfl
      · exact hσ
      · refine ⟨?_, ?_⟩
        · simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_eq_zero]
          exact hσ.1
        · rw [← hσ.2]
          apply le_antisymm <;> rw [span_le] <;> rintro _ ⟨k, rfl⟩
          · exact neg_mem (subset_span ⟨k, rfl⟩)
          · have : -(fun k => sellingComb v (x (σ k))) k ∈
                span ℤ (Set.range (-(fun k => sellingComb v (x (σ k))))) := subset_span ⟨k, rfl⟩
            simpa using neg_mem this
    let w' : GramSuperbase (span ℤ (Set.range b)) v := ⟨w, hS, hGram⟩
    refine ⟨(latticeIsometryEquiv b hv).symm w', ?_⟩
    have h := (latticeIsometryEquiv b hv).apply_symm_apply w'
    exact (congrArg Subtype.val h).symm

end Coelestis.SolidState
