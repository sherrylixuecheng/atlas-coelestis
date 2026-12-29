import Coelestis.SolidState.CubicHolohedryConventionalCell

/-!
# Primitive triclinic cell from an actual order-two lattice holohedry (SS-11)

Every lattice admits central inversion. If the full holohedry has order two,
this selects the crystallographic class `-1`, whose conjugacy representative
consists of the identity and inversion. The supplied lattice basis is already
primitive; membership is exactly integral combination of its three vectors.

Catalogue bibliography: `bravais1850systemes` and Hahn, *International
Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped BigOperators Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ

private lemma order2_triclinic_table_frame (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 2) :
    CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) (cpgRealSet 1) := by
  let o := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := Submodule.span ℤ (Set.range b)
  let matrixOf := fun f : LatticeIsometry L => LinearMap.toMatrix o o f.val.toLinearMap
  let G := latticeIsometryCartesianSet L
  have hMatrixInj : Function.Injective matrixOf := by
    intro f g h
    apply Subtype.ext
    apply LinearIsometry.ext
    intro x
    exact LinearMap.congr_fun ((LinearMap.toMatrix o o).injective h) x
  haveI : Finite (LatticeIsometry L) :=
    Nat.finite_of_card_ne_zero (by change Nat.card (LatticeIsometry L) = 2 at hCard; omega)
  have hOrder : G.ncard = 2 := by
    change (Set.range matrixOf).ncard = 2
    rwa [Set.ncard_range_of_injective hMatrixInj]
  obtain ⟨k, ⟨P, hP, hTable⟩, _⟩ := lattice_isometry_cartesian_classification b
  have hPtP := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP
  have hPPt := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP
  have hConjInj : Function.Injective (fun R : M3 => P * R * Pᵀ) := by
    intro R S he
    have hUndo (A : M3) : Pᵀ * (P * A * Pᵀ) * P = A := by
      calc
        _ = (Pᵀ * P) * A * (Pᵀ * P) := by noncomm_ring
        _ = A := by rw [hPtP, Matrix.one_mul, Matrix.mul_one]
    exact (hUndo R).symm.trans ((congrArg (fun A => Pᵀ * A * P) he).trans (hUndo S))
  have hKOrder : (cpgRealSet k).ncard = 2 := by
    rw [hTable, Set.ncard_image_of_injective _ hConjInj, hOrder]
  have hTableOrder : cpgOrder k = 2 := by
    simpa only [cpgRealSet, Set.ncard_coe_finset, cpgRealFinset_card] using hKOrder
  have hPossibilities : ∀ k : Fin 32, cpgOrder k = 2 → (-1 : Z3) ∈ cpgElems k →
      k = 1 := by decide +kernel
  let reverse : LatticeIsometry L :=
    ⟨(LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3).toLinearIsometry,
      fun x hx => L.neg_mem hx, fun y hy => ⟨-y, L.neg_mem hy, neg_neg y⟩⟩
  have hMinusG : (-1 : M3) ∈ G := by
    refine ⟨reverse, ?_⟩
    change LinearMap.toMatrix o o (-LinearMap.id) = -1
    rw [map_neg, LinearMap.toMatrix_id]
  have hMinusTable : (-1 : M3) ∈ cpgRealSet k := by
    rw [hTable]
    refine ⟨-1, hMinusG, ?_⟩
    change P * (-1 : M3) * Pᵀ = -1
    rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hPPt]
  have hMinusEmbed : cpgEmbed (cpgIsHex k) (-1 : Z3) = -1 := by
    let B := cpgBasis (cpgIsHex k)
    change B * cpgCast (-1 : Z3) * B⁻¹ = -1
    rw [map_neg, map_one, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_nonsing_inv B (cpgBasis_isUnit_det (cpgIsHex k))]
  change (-1 : M3) ∈ cpgRealFinset k at hMinusTable
  rw [cpgRealFinset, Finset.mem_image] at hMinusTable
  obtain ⟨A, hA, he⟩ := hMinusTable
  have hMinus : (-1 : Z3) ∈ cpgElems k :=
    cpgEmbed_injective _ (he.trans hMinusEmbed.symm) ▸ List.mem_toFinset.mp hA
  have hk := hPossibilities k hTableOrder hMinus
  subst k
  exact ⟨P, hP, hTable⟩

/-- An actual lattice with two isometries has point-group class `-1` and its original
basis gives exact primitive triclinic coordinates. -/
theorem triclinic_conventional_cell_of_order2 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 2) :
    CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) (cpgRealSet 1) ∧
      ∀ x : E3, x ∈ Submodule.span ℤ (Set.range b) ↔
        ∃ n : Fin 3 → ℤ, x = ∑ i, n i • b i := by
  refine ⟨order2_triclinic_table_frame b hCard, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    have hRepr := (b.mem_span_iff_repr_mem ℤ x).mp hx
    choose n hn using hRepr
    refine ⟨n, ?_⟩
    calc
      x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
      _ = ∑ i, n i • b i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hn i]
        change (n i : ℝ) • b i = n i • b i
        exact Int.cast_smul_eq_zsmul ℝ (n i) (b i)
  · rintro ⟨n, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (n i) (Submodule.subset_span (Set.mem_range_self i))

end Coelestis.SolidState
