import Coelestis.SolidState.CubicHolohedryConventionalCell
import Coelestis.SolidState.MonoclinicFrameNormalizationAssembly

/-!
# Monoclinic conventional cell from an actual order-four lattice holohedry (SS-11)

The order-four table representatives are filtered by the central inversion
of every lattice, leaving `2/m`. Pullback through its orthonormal frame
preserves the full lattice property. Its axial reflection then supplies
an oblique primitive basal pair and a positive axial period, with a
primitive cell or one of the three base-centred presentations. The planar
swap or shear identifying their conventional centring type is
`monoclinic_centering_reindex`.

Catalogue bibliography: `bravais1850systemes` and Hahn, *International
Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "V2" => (Fin 2 → ℝ)

/-- Place an oblique-plane conventional cell into a physical Cartesian frame. -/
noncomputable def monoclinicPlacedPoint (P : M3) (e : Module.Basis (Fin 2) ℝ V2)
    (c : ℝ) (p : ℝ × ℝ × ℝ) : E3 :=
  let q := monoclinicFramePoint e c p
  cubicFramePoint P q.1 q.2.1 q.2.2

/-- Half-grid centring offsets repeated by the integer conventional translations. -/
def monoclinicHalfGrid (S : Set OrthoParity) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
    p.1 = i + orthoHalf u.1 ∧ p.2.1 = j + orthoHalf u.2.1 ∧ p.2.2 = k + orthoHalf u.2.2}

local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ

private lemma order4_monoclinic_table_frame (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 4) :
    CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) (cpgRealSet 4) := by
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
    Nat.finite_of_card_ne_zero (by change Nat.card (LatticeIsometry L) = 4 at hCard; omega)
  have hOrder : G.ncard = 4 := by
    change (Set.range matrixOf).ncard = 4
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
  have hKOrder : (cpgRealSet k).ncard = 4 := by
    rw [hTable, Set.ncard_image_of_injective _ hConjInj, hOrder]
  have hTableOrder : cpgOrder k = 4 := by
    simpa only [cpgRealSet, Set.ncard_coe_finset, cpgRealFinset_card] using hKOrder
  have hPossibilities : ∀ k : Fin 32, cpgOrder k = 4 → (-1 : Z3) ∈ cpgElems k →
      k = 4 := by decide +kernel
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

private def monoTripleVector : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv p := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' t p := by funext i; fin_cases i <;> rfl

private lemma monoTripleVector_apply (p : ℝ × ℝ × ℝ) :
    monoTripleVector p = ![p.1, p.2.1, p.2.2] := rfl

private def monoAxialReflect : Z3 := !![1,0,0; 0,1,0; 0,0,-1]

/-- An actual rank-three lattice with four isometries has a primitive or base-centred
monoclinic conventional cell. The three offsets describe coordinate presentations of
the same base-centred type. -/
theorem monoclinic_conventional_cell_of_order4 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 4) :
    ∃ (P : M3) (e : Module.Basis (Fin 2) ℝ V2) (c : ℝ) (S : Set OrthoParity),
      P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ 0 < c ∧
      (S = orthoP ∨ S = {0, (1, 0, 1)} ∨ S = {0, (0, 1, 1)} ∨ S = {0, (1, 1, 1)}) ∧
      (Submodule.span ℤ (Set.range b) : Set E3) = monoclinicPlacedPoint P e c '' monoclinicHalfGrid S := by
  let o := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := Submodule.span ℤ (Set.range b)
  obtain ⟨P, hP, hTable⟩ := order4_monoclinic_table_frame b hCard
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP
  let f : (ℝ × ℝ × ℝ) →ₗ[ℝ] E3 := o.equivFun.symm.toLinearMap.comp
    (Pᵀ.mulVecLin.comp monoTripleVector.toLinearMap)
  let decode : E3 →ₗ[ℝ] (ℝ × ℝ × ℝ) := monoTripleVector.symm.toLinearMap.comp
    (P.mulVecLin.comp o.equivFun.toLinearMap)
  have hf (p : ℝ × ℝ × ℝ) : o.equivFun (f p) = Pᵀ *ᵥ monoTripleVector p :=
    o.equivFun.apply_symm_apply _
  have hEncode (p : ℝ × ℝ × ℝ) : decode (f p) = p := by
    change monoTripleVector.symm (P *ᵥ o.equivFun (f p)) = p
    rw [hf, Matrix.mulVec_mulVec _ P Pᵀ, hPPt, Matrix.one_mulVec,
      monoTripleVector.symm_apply_apply]
  have hDecode (x : E3) : f (decode x) = x := by
    apply o.equivFun.injective
    rw [hf]
    change Pᵀ *ᵥ monoTripleVector (monoTripleVector.symm (P *ᵥ o.equivFun x)) = _
    rw [monoTripleVector.apply_symm_apply, Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
  have hfInj : Function.Injective f := Function.LeftInverse.injective hEncode
  have hfSurj : Function.Surjective f := Function.RightInverse.surjective hDecode
  let N := ZLattice.comap ℝ L f
  haveI : DiscreteTopology L := inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  haveI : DiscreteTopology N := ZLattice.comap_discreteTopology ℝ L
    f.continuous_of_finiteDimensional hfInj
  haveI : IsZLattice ℝ N := ⟨ZLattice.comap_span_top ℝ L (ZSpan.span_top b) (by
    rw [LinearMap.range_eq_top.mpr hfSurj]
    exact Set.subset_univ _)⟩
  let Q := cpgCast monoAxialReflect
  have hQ : Q ∈ cpgRealSet 4 := by
    classical
    change Q ∈ cpgRealFinset 4
    rw [cpgRealFinset, Finset.mem_image]
    refine ⟨monoAxialReflect, List.mem_toFinset.mpr (by decide +kernel), ?_⟩
    change (1 : M3) * Q * (1 : M3)⁻¹ = Q
    simp
  have hReflect (x y z : ℝ) (hp : (x, y, z) ∈ N) : (x, y, -z) ∈ N := by
    rw [hTable] at hQ
    obtain ⟨_, ⟨g, rfl⟩, hLift⟩ := hQ
    let M := LinearMap.toMatrix o o g.val.toLinearMap
    change P * M * Pᵀ = Q at hLift
    have hComm : Pᵀ * Q = M * Pᵀ := by
      rw [← hLift, ← Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc Pᵀ, hPtP, Matrix.one_mul]
    have hCoords : Q *ᵥ monoTripleVector (x, y, z) = monoTripleVector (x, y, -z) := by
      funext i
      fin_cases i <;> norm_num [Q, monoAxialReflect, monoTripleVector_apply, cpgCast_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have he : f (x, y, -z) = g.val (f (x, y, z)) := by
      apply o.equivFun.injective
      rw [hf, ← hCoords, Matrix.mulVec_mulVec, hComm, ← Matrix.mulVec_mulVec, ← hf]
      simpa only [M, Module.Basis.equivFun_apply, LinearIsometry.coe_toLinearMap] using
        LinearMap.toMatrix_mulVec_repr o o g.val.toLinearMap (f (x, y, z))
    change f (x, y, -z) ∈ L
    rw [he]
    exact g.property.1 _ hp
  obtain ⟨e, c, S, hc, hS, hPoints⟩ := monoclinic_reflection_conventional_cell N hReflect
  have hObliqueSurj : Function.Surjective (monoclinicFramePoint e c) := by
    rintro ⟨x, y, z⟩
    let v : V2 := ![x, y]
    let a := e.equivFun v 0
    let d := e.equivFun v 1
    refine ⟨(a, d, z/c), ?_⟩
    have he : a • e 0 + d • e 1 = v := by
      apply e.equivFun.injective
      funext i
      fin_cases i <;> simp [a, d, Module.Basis.equivFun_apply, Module.Basis.repr_self]
    change ((a • e 0 + d • e 1) 0, (a • e 0 + d • e 1) 1, c * (z/c)) = (x, y, z)
    rw [he, mul_div_cancel₀ z hc.ne']
    rfl
  refine ⟨P, e, c, S, hP, hc, hS, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := hfSurj x
    obtain ⟨⟨x, y, z⟩, rfl⟩ := hObliqueSurj p
    exact ⟨(x, y, z), (hPoints x y z).mp hx, rfl⟩
  · rintro ⟨⟨x, y, z⟩, hp, rfl⟩
    exact (hPoints x y z).mpr hp

end Coelestis.SolidState
