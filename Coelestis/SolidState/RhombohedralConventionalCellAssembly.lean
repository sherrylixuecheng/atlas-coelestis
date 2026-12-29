import Coelestis.SolidState.TrigonalConventionalNormalizationAssembly
import Coelestis.SolidState.PrimitiveHexagonalHolohedry
import Coelestis.SolidState.CubicHolohedryConventionalCell

/-!
# Rhombohedral centring from an actual order-12 lattice holohedry (SS-11)

Central inversion leaves two order-12 representatives, each with a threefold
rotation in hexagonal coordinates. Real-to-tripled normalization gives P or
R centring. A primitive grid would support all 24 integral isometries of its
positive primitive hexagonal Gram form, which lift to the actual lattice.
Thus only the two R-centred orientations remain.

The Bravais-type and point-group terminology refers to `bravais1850systemes`
and Hahn, *International Tables for Crystallography*, Vol. A
(`hahn2006international`) in the catalogue bibliography.
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "cartesianBasis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- Place a reference hexagonal coordinate triple in a Cartesian orthonormal frame. -/
noncomputable def rhombohedralHexFramePoint (P : M3) (p : ℝ × ℝ × ℝ) : E3 :=
  (cartesianBasis).equivFun.symm (Pᵀ *ᵥ (cpgHexBasis *ᵥ ![p.1, p.2.1, p.2.2]))

local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "V3" => (Fin 3 → ℝ)

private lemma order12_hexagonal_table_frame (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 12) :
    ∃ k : Fin 32, (k = 19 ∨ k = 22) ∧
      CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) (cpgRealSet k) := by
  let o := cartesianBasis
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
    Nat.finite_of_card_ne_zero (by change Nat.card (LatticeIsometry L) = 12 at hCard; omega)
  have hOrder : G.ncard = 12 := by
    change (Set.range matrixOf).ncard = 12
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
  have hKOrder : (cpgRealSet k).ncard = 12 := by
    rw [hTable, Set.ncard_image_of_injective _ hConjInj, hOrder]
  have hTableOrder : cpgOrder k = 12 := by
    simpa only [cpgRealSet, Set.ncard_coe_finset, cpgRealFinset_card] using hKOrder
  have hPossibilities : ∀ k : Fin 32, cpgOrder k = 12 → (-1 : Z3) ∈ cpgElems k →
      k = 19 ∨ k = 22 := by decide +kernel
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
  exact ⟨k, hPossibilities k hTableOrder hMinus, P, hP, hTable⟩

private lemma positive_hexagonal_grid_card_ge (L : Submodule ℤ E3) [Finite (LatticeIsometry L)]
    (F : V3 ≃ₗ[ℝ] E3) (A C : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hGrid : ∀ x : E3, x ∈ L ↔ ∃ z : Fin 3 → ℤ, F (fun i => (z i : ℝ)) = x)
    (hGram : ∀ v w : V3, ⟪F v, F w⟫ = w ⬝ᵥ (primitiveHexagonalGram A C *ᵥ v)) :
    24 ≤ Nat.card (LatticeIsometry L) := by
  let T := {M : Z3 // M ∈ cpgElems 26}
  have hCast (M : Z3) (v : Fin 3 → ℤ) :
      cpgCast M *ᵥ (fun i => (v i : ℝ)) = fun i => ((M *ᵥ v) i : ℝ) := by
    funext i
    exact (RingHom.map_mulVec (Int.castRingHom ℝ) M v i).symm
  let lift (m : T) : LatticeIsometry L := by
    let M := cpgCast m.val
    let g := F.toLinearMap.comp (M.mulVecLin.comp F.symm.toLinearMap)
    have hg (v : V3) : g (F v) = F (M *ᵥ v) := by simp [g]
    have hTable : cpgElems 26 = cpgHolo true := by decide +kernel
    have hm : m.val ∈ cpgHolo true := hTable ▸ m.property
    have hPresGram : Mᵀ * primitiveHexagonalGram A C * M = primitiveHexagonalGram A C :=
      (primitive_hexagonal_gram_stabilizer A C hA hC m.val).mpr hm
    have hInner (x y : E3) : ⟪g x, g y⟫ = ⟪x, y⟫ := by
      obtain ⟨v, rfl⟩ := F.surjective x
      obtain ⟨w, rfl⟩ := F.surjective y
      rw [hg, hg, hGram, hGram]
      calc
        _ = (primitiveHexagonalGram A C *ᵥ (M *ᵥ v)) ⬝ᵥ (M *ᵥ w) := dotProduct_comm _ _
        _ = w ⬝ᵥ (Mᵀ *ᵥ (primitiveHexagonalGram A C *ᵥ (M *ᵥ v))) :=
          (Matrix.dotProduct_transpose_mulVec M w _).symm
        _ = _ := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPresGram]
    have hPres (x : E3) (hx : x ∈ L) : g x ∈ L := by
      obtain ⟨z, rfl⟩ := (hGrid x).mp hx
      exact (hGrid _).mpr ⟨m.val *ᵥ z, by rw [hg, ← hCast m.val z]⟩
    have hTwelve : m.val ^ 12 = 1 := by
      rcases cpg_element_orders 26 m.val m.property with h | h | h | h | h
      · simp [h]
      · calc m.val ^ 12 = (m.val ^ 2) ^ 6 := by rw [← pow_mul]
             _ = 1 := by simp [h]
      · calc m.val ^ 12 = (m.val ^ 3) ^ 4 := by rw [← pow_mul]
             _ = 1 := by simp [h]
      · calc m.val ^ 12 = (m.val ^ 4) ^ 3 := by rw [← pow_mul]
             _ = 1 := by simp [h]
      · calc m.val ^ 12 = (m.val ^ 6) ^ 2 := by rw [← pow_mul]
             _ = 1 := by simp [h]
    refine ⟨g.isometryOfInner hInner, hPres, fun y hy => ?_⟩
    obtain ⟨z, rfl⟩ := (hGrid y).mp hy
    let u := m.val ^ 11 *ᵥ z
    refine ⟨F (fun i => (u i : ℝ)), (hGrid _).mpr ⟨u, rfl⟩, ?_⟩
    change g (F (fun i => (u i : ℝ))) = F (fun i => (z i : ℝ))
    have hInv : m.val * m.val ^ 11 = 1 := by rw [← pow_succ', hTwelve]
    rw [hg, hCast]
    dsimp only [M, u]
    rw [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
  have hInj : Function.Injective lift := by
    intro a b he
    apply Subtype.ext
    apply cpgCast_injective
    apply Matrix.mulVec_injective
    funext v
    apply F.injective
    have he' := congrArg (fun f : LatticeIsometry L => f.val (F v)) he
    change F (cpgCast a.val *ᵥ F.symm (F v)) = F (cpgCast b.val *ᵥ F.symm (F v)) at he'
    simpa only [LinearEquiv.symm_apply_apply] using he'
  have hCount : Nat.card T = 24 := by
    classical
    let S := (cpgElems (26 : Fin 32)).toFinset
    have hSet : ({m : Z3 | m ∈ cpgElems 26} : Set Z3) = ↑S := by
      ext m
      exact List.mem_toFinset.symm
    change Nat.card ({m : Z3 | m ∈ cpgElems 26} : Set Z3) = 24
    rw [hSet, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [show S.card = (cpgElems 26).length from List.toFinset_card_of_nodup (cpg_nodup 26),
      cpg_length]
    rfl
  rw [← hCount]
  exact Nat.card_le_card_of_injective lift hInj

private def trigTripleVector : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] V3 where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv p := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' t p := by funext i; fin_cases i <;> rfl

private lemma trigTripleVector_apply (p : ℝ × ℝ × ℝ) :
    trigTripleVector p = ![p.1, p.2.1, p.2.2] := rfl

private def hexThreefoldMatrix : Z3 := !![0,-1,0; 1,-1,0; 0,0,1]

/-- An actual rank-three lattice with 12 isometries is R-centred in a conventional hexagonal
frame, with either sign of the centring orientation. -/
theorem rhombohedral_conventional_cell_of_order12 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 12) :
    ∃ (P : M3) (u v c : ℝ) (s : ℤ), P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      0 < u ^ 2 - u * v + v ^ 2 ∧ 0 < c ∧ (s = 1 ∨ s = -1) ∧
      (Submodule.span ℤ (Set.range b) : Set E3) =
        (fun p : HexTriple => rhombohedralHexFramePoint P (trigonalTripleCoordinates u v c p)) ''
          hexCentered s := by
  let o := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := Submodule.span ℤ (Set.range b)
  obtain ⟨k, hk, P, hP, hTable⟩ := order12_hexagonal_table_frame b hCard
  have hHex : cpgIsHex k = true := by rcases hk with rfl | rfl <;> decide +kernel
  have hThreefold : hexThreefoldMatrix ∈ cpgElems k := by rcases hk with rfl | rfl <;> decide +kernel
  let B := cpgHexBasis
  have hB : IsUnit B.det := cpgBasis_isUnit_det true
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP
  let f : (ℝ × ℝ × ℝ) →ₗ[ℝ] E3 := o.equivFun.symm.toLinearMap.comp
    (Pᵀ.mulVecLin.comp (B.mulVecLin.comp trigTripleVector.toLinearMap))
  let decode : E3 →ₗ[ℝ] (ℝ × ℝ × ℝ) := trigTripleVector.symm.toLinearMap.comp
    (B⁻¹.mulVecLin.comp (P.mulVecLin.comp o.equivFun.toLinearMap))
  let N := L.toAddSubgroup.comap f.toAddMonoidHom
  have hf (p : ℝ × ℝ × ℝ) : o.equivFun (f p) = Pᵀ *ᵥ (B *ᵥ trigTripleVector p) :=
    o.equivFun.apply_symm_apply _
  have hEncode (p : ℝ × ℝ × ℝ) : decode (f p) = p := by
    change trigTripleVector.symm (B⁻¹ *ᵥ (P *ᵥ o.equivFun (f p))) = p
    rw [hf, Matrix.mulVec_mulVec _ P Pᵀ, hPPt, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec,
      trigTripleVector.symm_apply_apply]
  have hDecode (x : E3) : f (decode x) = x := by
    apply o.equivFun.injective
    rw [hf]
    change Pᵀ *ᵥ (B *ᵥ trigTripleVector (trigTripleVector.symm (B⁻¹ *ᵥ (P *ᵥ o.equivFun x)))) = _
    rw [trigTripleVector.apply_symm_apply, Matrix.mulVec_mulVec _ B B⁻¹,
      Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec, Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
  have hfInj : Function.Injective f := Function.LeftInverse.injective hEncode
  have hfSurj : Function.Surjective f := Function.RightInverse.surjective hDecode
  haveI : DiscreteTopology (L : Set E3) :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  haveI : DiscreteTopology N := DiscreteTopology.preimage_of_continuous_injective
    (L : Set E3) f.continuous_of_finiteDimensional hfInj
  let A := cpgCast hexThreefoldMatrix
  let Q := cpgEmbed true hexThreefoldMatrix
  have hQ : Q ∈ cpgRealSet k := by
    classical
    change Q ∈ cpgRealFinset k
    rw [cpgRealFinset, Finset.mem_image]
    refine ⟨hexThreefoldMatrix, List.mem_toFinset.mpr hThreefold, ?_⟩
    rw [hHex]
  have hRotate (x y z : ℝ) (hp : (x, y, z) ∈ N) : (-y, x - y, z) ∈ N := by
    rw [hTable] at hQ
    obtain ⟨_, ⟨g, rfl⟩, hLift⟩ := hQ
    let M := LinearMap.toMatrix o o g.val.toLinearMap
    change P * M * Pᵀ = Q at hLift
    have hComm : Pᵀ * Q = M * Pᵀ := by
      rw [← hLift, ← Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc Pᵀ, hPtP, Matrix.one_mul]
    have hQB : Q * B = B * A := by
      change B * A * B⁻¹ * B = B * A
      rw [Matrix.mul_assoc (B * A), Matrix.nonsing_inv_mul B hB, Matrix.mul_one]
    have hCoords : A *ᵥ trigTripleVector (x, y, z) = trigTripleVector (-y, x - y, z) := by
      funext i
      fin_cases i <;> norm_num [A, hexThreefoldMatrix, trigTripleVector_apply, cpgCast_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
    have hInner : B *ᵥ (A *ᵥ trigTripleVector (x, y, z)) =
        Q *ᵥ (B *ᵥ trigTripleVector (x, y, z)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQB]
    have he : f (-y, x - y, z) = g.val (f (x, y, z)) := by
      apply o.equivFun.injective
      rw [hf, ← hCoords, hInner, Matrix.mulVec_mulVec, hComm, ← Matrix.mulVec_mulVec, ← hf]
      simpa only [M, Module.Basis.equivFun_apply, LinearIsometry.coe_toLinearMap] using
        LinearMap.toMatrix_mulVec_repr o o g.val.toLinearMap (f (x, y, z))
    change f (-y, x - y, z) ∈ L
    rw [he]
    exact g.property.1 _ hp
  have hWitness (χ : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) (p : ℝ × ℝ × ℝ) (hp : χ p ≠ 0) :
      ∃ q ∈ N, χ q ≠ 0 := by
    by_contra! hAll
    have hZero : χ.comp decode = (0 : E3 →ₗ[ℝ] ℝ) := by
      apply b.ext
      intro i
      have hi : decode (b i) ∈ N := by
        change f (decode (b i)) ∈ L
        rw [hDecode]
        exact Submodule.subset_span (Set.mem_range_self i)
      exact hAll _ hi
    have hEval := LinearMap.congr_fun hZero (f p)
    change χ (decode (f p)) = 0 at hEval
    rw [hEncode] at hEval
    exact hp hEval
  have hBasal : ∃ x y : ℝ, (x, y, 0) ∈ N ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0 := by
    obtain ⟨⟨x, y, z⟩, hp, hx⟩ := hWitness (LinearMap.fst ℝ ℝ (ℝ × ℝ)) (1, 0, 0) one_ne_zero
    refine ⟨3 * x, 3 * y, (hex_threefold_triple_components N hRotate x y z hp).1, ?_⟩
    intro he
    have hx' : 3 * x = 0 := congrArg Prod.fst he
    change x ≠ 0 at hx
    exact hx (by linarith only [hx'])
  have hAxial : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0 := by
    obtain ⟨⟨x, y, z⟩, hp, hz⟩ := hWitness
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 0, 1) one_ne_zero
    exact ⟨3 * z, (hex_threefold_triple_components N hRotate x y z hp).2,
      mul_ne_zero (by norm_num) hz⟩
  obtain ⟨u, v, c, hPos, hc, S, hClass, hGrid⟩ := hex_threefold_real_centering N hBasal hAxial hRotate
  have hPrimitive : S ≠ hexPrimitive := by
    rintro rfl
    let D : M3 := !![u,-v,0; v,u-v,0; 0,0,c]
    have hD : IsUnit D.det := by
      have he : D.det = c * (u ^ 2 - u * v + v ^ 2) := by
        norm_num [D, Matrix.det_fin_three]; ring
      rw [he]
      exact isUnit_iff_ne_zero.mpr (mul_pos hc hPos).ne'
    let F₀ : V3 →ₗ[ℝ] E3 := f.comp (trigTripleVector.symm.toLinearMap.comp D.mulVecLin)
    have hF₀ (w : V3) : F₀ w = f (w 0 * u - w 1 * v, w 0 * v + w 1 * (u - v), c * w 2) := by
      change f (trigTripleVector.symm (D *ᵥ w)) = _
      apply congrArg f
      apply trigTripleVector.injective
      rw [trigTripleVector.apply_symm_apply]
      funext i
      fin_cases i <;> norm_num [D, trigTripleVector_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, sub_eq_add_neg, mul_comm]
    have hF₀Inj : Function.Injective F₀ := by
      intro w z he
      change f (trigTripleVector.symm (D *ᵥ w)) = f (trigTripleVector.symm (D *ᵥ z)) at he
      have he' := trigTripleVector.symm.injective (hfInj he)
      have hInv (q : V3) : D⁻¹ *ᵥ (D *ᵥ q) = q := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D hD, Matrix.one_mulVec]
      rw [← hInv w, he', hInv z]
    have hF₀Surj : Function.Surjective F₀ := by
      intro x
      refine ⟨D⁻¹ *ᵥ trigTripleVector (decode x), ?_⟩
      change f (trigTripleVector.symm (D *ᵥ (D⁻¹ *ᵥ trigTripleVector (decode x)))) = x
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D hD, Matrix.one_mulVec,
        trigTripleVector.symm_apply_apply, hDecode]
    let F := LinearEquiv.ofBijective F₀ ⟨hF₀Inj, hF₀Surj⟩
    have hF (w : V3) : F w = f (w 0 * u - w 1 * v, w 0 * v + w 1 * (u - v), c * w 2) := hF₀ w
    have hNGrid (x : E3) : x ∈ L ↔ ∃ z : Fin 3 → ℤ, F (fun i => (z i : ℝ)) = x := by
      constructor
      · intro hx
        have hxN : decode x ∈ N := by change f (decode x) ∈ L; rwa [hDecode]
        change decode x ∈ (N : Set (ℝ × ℝ × ℝ)) at hxN
        rw [hGrid] at hxN
        obtain ⟨⟨i, j, k⟩, ⟨⟨i', rfl⟩, ⟨j', rfl⟩, ⟨k', rfl⟩⟩, he⟩ := hxN
        refine ⟨![i', j', k'], ?_⟩
        calc
          _ = f (trigonalTripleCoordinates u v c (3 * i', 3 * j', 3 * k')) := by
            rw [hF]
            apply congrArg f
            apply Prod.ext
            · dsimp [trigonalTripleCoordinates]; push_cast; ring
            · apply Prod.ext
              · dsimp [trigonalTripleCoordinates]; push_cast; ring
              · dsimp [trigonalTripleCoordinates]; push_cast; ring
          _ = x := by rw [he, hDecode]
      · rintro ⟨z, rfl⟩
        rw [hF]
        change ((z 0 : ℝ) * u - (z 1 : ℝ) * v, (z 0 : ℝ) * v + (z 1 : ℝ) * (u - v),
          c * (z 2 : ℝ)) ∈ (N : Set (ℝ × ℝ × ℝ))
        rw [hGrid]
        refine ⟨(3 * z 0, 3 * z 1, 3 * z 2), ⟨dvd_mul_right 3 (z 0),
          dvd_mul_right 3 (z 1), dvd_mul_right 3 (z 2)⟩, ?_⟩
        exact Prod.ext (by dsimp [trigonalTripleCoordinates]; push_cast; ring)
          (Prod.ext (by dsimp [trigonalTripleCoordinates]; push_cast; ring)
            (by dsimp [trigonalTripleCoordinates]; push_cast; ring))
    have hMetric (p q : ℝ × ℝ × ℝ) :
        ⟪f p, f q⟫ = p.1 * q.1 - (p.1 * q.2.1 + p.2.1 * q.1) / 2 +
          p.2.1 * q.2.1 + p.2.2 * q.2.2 := by
      change o.equivFun (f q) ⬝ᵥ o.equivFun (f p) = _
      rw [hf, hf, ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hPPt, Matrix.one_mulVec]
      have hThree : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
      norm_num [B, cpgHexBasis, trigTripleVector_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linear_combination (p.2.1 * q.2.1 / 4) * hThree
    have hGram (r s : V3) : ⟪F r, F s⟫ =
        s ⬝ᵥ (primitiveHexagonalGram ((u ^ 2 - u * v + v ^ 2) / 2) (c ^ 2 / 2) *ᵥ r) := by
      rw [hF, hF, hMetric]
      simp [primitiveHexagonalGram, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    haveI : Finite (LatticeIsometry L) :=
      Nat.finite_of_card_ne_zero (by change Nat.card (LatticeIsometry L) = 12 at hCard; omega)
    have hLower := positive_hexagonal_grid_card_ge L F _ _ (by linarith only [hPos])
      (by positivity) hNGrid hGram
    change Nat.card (LatticeIsometry L) = 12 at hCard
    omega
  have hFinish (s : ℤ) (hs : s = 1 ∨ s = -1) (hS : S = hexCentered s) :
      ∃ (P : M3) (u v c : ℝ) (s : ℤ), P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
        0 < u ^ 2 - u * v + v ^ 2 ∧ 0 < c ∧ (s = 1 ∨ s = -1) ∧
        (L : Set E3) =
          (fun p : HexTriple => rhombohedralHexFramePoint P (trigonalTripleCoordinates u v c p)) ''
            hexCentered s := by
    refine ⟨P, u, v, c, s, hP, hPos, hc, hs, ?_⟩
    rw [← hS]
    ext x
    constructor
    · intro hx
      have hxN : decode x ∈ N := by change f (decode x) ∈ L; rwa [hDecode]
      change decode x ∈ (N : Set (ℝ × ℝ × ℝ)) at hxN
      rw [hGrid] at hxN
      obtain ⟨p, hp, he⟩ := hxN
      refine ⟨p, hp, ?_⟩
      change f (trigonalTripleCoordinates u v c p) = x
      rw [he, hDecode]
    · rintro ⟨p, hp, rfl⟩
      change trigonalTripleCoordinates u v c p ∈ (N : Set (ℝ × ℝ × ℝ))
      rw [hGrid]
      exact ⟨p, hp, rfl⟩
  rcases hClass with hP | hR | hR
  · exact (hPrimitive hP).elim
  · exact hFinish 1 (Or.inl rfl) hR
  · exact hFinish (-1) (Or.inr rfl) hR

end Coelestis.SolidState
