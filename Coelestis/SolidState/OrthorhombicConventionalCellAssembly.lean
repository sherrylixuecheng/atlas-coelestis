import Coelestis.SolidState.CubicHolohedryConventionalCell
import Coelestis.SolidState.TetragonalConventionalNormalizationAssembly
import Coelestis.SolidState.OrthorhombicConventionalNormalizationAssembly

/-!
# Orthorhombic conventional cell of an order-eight lattice (SS-11)

Central inversion leaves `mmm` and `4/m` among the order-eight representatives.
The quarter-turn in `4/m` yields a square primitive or body-centred cell. Such a
cell necessarily admits a vertical reflection, which fixes its axis and has
determinant −1. Every determinant −1 element of `4/m` reverses that axis.
Thus `mmm` supplies the actual lattice frame. Its three independent coordinate
reflections and primitive pure periods give P, I, F or one of the orientations
of C by orthorhombic centring.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "cartesianBasis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

private lemma order8_table_frame (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 8) :
    ∃ k : Fin 32, (k = 7 ∨ k = 10) ∧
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
    Nat.finite_of_card_ne_zero (by change Nat.card (LatticeIsometry L) = 8 at hCard; omega)
  have hOrder : G.ncard = 8 := by
    change (Set.range matrixOf).ncard = 8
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
  have hKOrder : (cpgRealSet k).ncard = 8 := by
    rw [hTable, Set.ncard_image_of_injective _ hConjInj, hOrder]
  have hTableOrder : cpgOrder k = 8 := by
    simpa only [cpgRealSet, Set.ncard_coe_finset, cpgRealFinset_card] using hKOrder
  have hPossibilities : ∀ k : Fin 32, cpgOrder k = 8 → (-1 : Z3) ∈ cpgElems k →
      k = 7 ∨ k = 10 := by decide +kernel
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

private def orthoFrameVector : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv p := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' a p := by funext i; fin_cases i <;> rfl

private lemma orthoFrameVector_apply (p : ℝ × ℝ × ℝ) : orthoFrameVector p = ![p.1, p.2.1, p.2.2] := rfl

private def reflectFirst : Z3 := !![-1,0,0; 0,1,0; 0,0,1]
private def reflectSecond : Z3 := !![1,0,0; 0,-1,0; 0,0,1]
private def reflectThird : Z3 := !![1,0,0; 0,1,0; 0,0,-1]
private def rotateBasalAxes : Z3 := !![0,-1,0; 1,0,0; 0,0,1]
private def swapBasalAxes : Z3 := !![0,1,0; 1,0,0; 0,0,1]

private lemma nonhexagonal_table_mem (k : Fin 32) (hk : cpgIsHex k = false) (A : Z3) :
    cpgCast A ∈ cpgRealSet k ↔ A ∈ cpgElems k := by
  change cpgCast A ∈ cpgRealFinset k ↔ _
  rw [cpgRealFinset, Finset.mem_image]
  have hEmbed (B : Z3) : cpgEmbed (cpgIsHex k) B = cpgCast B := by
    rw [hk]
    change (1 : M3) * cpgCast B * (1 : M3)⁻¹ = cpgCast B
    simp
  simp only [List.mem_toFinset, hEmbed]
  exact ⟨fun ⟨B, hB, he⟩ => cpgCast_injective he ▸ hB, fun hA => ⟨A, hA, rfl⟩⟩

private lemma squareCenters_basalSwap (S : Set OrthoParity) (hS : S = orthoP ∨ S = orthoI)
    (u : OrthoParity) (hu : u ∈ S) : basalSwap u ∈ S := by
  rcases hS with rfl | rfl
  · simp only [orthoP, Set.mem_singleton_iff] at hu ⊢
    subst u
    rfl
  · simp only [orthoI, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma square_grid_vertical_mirror (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hBasal : ∃ x y : ℝ, (x, y, 0) ∈ N ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0)
    (hAxis : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0)
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ N → (-y, x, z) ∈ N) :
    ∃ Q : M3, Qᵀ * Q = 1 ∧ Q * Q = 1 ∧ Q.det = -1 ∧ Q 2 2 = 1 ∧
      ∀ p : ℝ × ℝ × ℝ, p ∈ N → orthoFrameVector.symm (Q *ᵥ orthoFrameVector p) ∈ N := by
  obtain ⟨u, v, c, S, hPos, hc, hS, hPoints⟩ := tetragonal_quarter_turn_conventional_cell N hBasal hAxis hRotate
  let D : M3 := !![u,-v,0; v,u,0; 0,0,c]
  let J : M3 := !![0,1,0; 1,0,0; 0,0,1]
  let Q := D * J * D⁻¹
  have hD : IsUnit D.det := by
    have he : D.det = c * (u ^ 2 + v ^ 2) := by norm_num [D, Matrix.det_fin_three]; ring
    rw [he]
    exact isUnit_iff_ne_zero.mpr (mul_pos hc hPos).ne'
  have hJ₂ : J * J = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  have hJdet : J.det = -1 := by norm_num [J, Matrix.det_fin_three]
  have hQD : Q * D = D * J := by
    dsimp only [Q]
    rw [Matrix.mul_assoc (D * J), Matrix.nonsing_inv_mul D hD, Matrix.mul_one]
  have hOrtho : Qᵀ * Q = 1 := by
    apply cpg_conj_orthogonal D J hD
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [D, J, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three] <;> ring
  have hQ₂ : Q * Q = 1 := by
    calc
      _ = D * (J * (D⁻¹ * D) * J) * D⁻¹ := by dsimp [Q]; noncomm_ring
      _ = 1 := by rw [Matrix.nonsing_inv_mul D hD, Matrix.mul_one, hJ₂, Matrix.mul_one,
        Matrix.mul_nonsing_inv D hD]
  have hQdet : Q.det = -1 := by
    have he : Q.det * D.det = D.det * J.det := by
      calc
        _ = (Q * D).det := (Matrix.det_mul _ _).symm
        _ = (D * J).det := congrArg Matrix.det hQD
        _ = _ := Matrix.det_mul _ _
    rw [hJdet, mul_comm D.det] at he
    exact mul_right_cancel₀ (isUnit_iff_ne_zero.mp hD) he
  let axis : Fin 3 → ℝ := ![0,0,1]
  have hDax : D *ᵥ axis = c • axis := by
    funext i
    fin_cases i <;> norm_num [D, axis, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hJax : J *ᵥ axis = axis := by
    funext i
    fin_cases i <;> norm_num [J, axis, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQax : Q *ᵥ axis = axis := by
    have he := congrArg (fun M : M3 => M *ᵥ axis) hQD
    simp only [← Matrix.mulVec_mulVec, hDax, hJax, Matrix.mulVec_smul] at he
    exact smul_right_injective _ hc.ne' he
  have hQ22 : Q 2 2 = 1 := by
    have he := congrFun hQax 2
    simpa [axis, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using he
  refine ⟨Q, hOrtho, hQ₂, hQdet, hQ22, ?_⟩
  rintro ⟨x, y, z⟩ hp
  obtain ⟨i, j, k, r, hr, hx, hy, hz⟩ := (hPoints x y z).mp hp
  let p : ℝ × ℝ × ℝ := (i + orthoHalf r.1, j + orthoHalf r.2.1, k + orthoHalf r.2.2)
  have hDcoords (w : ℝ × ℝ × ℝ) : D *ᵥ orthoFrameVector w =
      orthoFrameVector (w.1 * u - w.2.1 * v, w.1 * v + w.2.1 * u, c * w.2.2) := by
    funext l
    fin_cases l <;> norm_num [D, orthoFrameVector_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, sub_eq_add_neg, mul_comm]
  have hP : D *ᵥ orthoFrameVector p = orthoFrameVector (x, y, z) := by
    rw [hDcoords, hx, hy, hz]
  have hJcoords : J *ᵥ orthoFrameVector p = orthoFrameVector (p.2.1, p.1, p.2.2) := by
    funext l
    fin_cases l <;> norm_num [J, orthoFrameVector_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have he : Q *ᵥ orthoFrameVector (x, y, z) =
      orthoFrameVector (p.2.1 * u - p.1 * v, p.2.1 * v + p.1 * u, c * p.2.2) := by
    rw [← hP, Matrix.mulVec_mulVec, hQD, ← Matrix.mulVec_mulVec, hJcoords, hDcoords]
  rw [he, LinearEquiv.symm_apply_apply]
  exact (hPoints _ _ _).mpr ⟨j, i, k, basalSwap r, squareCenters_basalSwap S hS r hr, rfl, rfl, rfl⟩

/-- An actual rank-three lattice with eight isometries has an `mmm` frame that realizes
its orthorhombic conventional cell with P, I, F or an axis presentation of C centring. -/
theorem orthorhombic_conventional_cell_of_order8 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 8) :
    ∃ (P : M3) (a d c : ℝ) (S : Set OrthoParity), P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      (cpgRealSet 7 = (fun Q : M3 => P * Q * Pᵀ) ''
        latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) ∧
      0 < a ∧ 0 < d ∧ 0 < c ∧
      (S = orthoP ∨ S = orthoI ∨ S = orthoF ∨ S = orthoC ∨
        orthoCycle '' S = orthoC ∨ orthoCycle '' (orthoCycle '' S) = orthoC) ∧
      ∀ x y z : ℝ, cubicFramePoint P (a * x) (d * y) (c * z) ∈ Submodule.span ℤ (Set.range b) ↔
        ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
          x = i + orthoHalf u.1 ∧ y = j + orthoHalf u.2.1 ∧ z = k + orthoHalf u.2.2 := by
  let o := cartesianBasis
  let L := Submodule.span ℤ (Set.range b)
  obtain ⟨k, hk, P, hP, hTable⟩ := order8_table_frame b hCard
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP
  let f : (ℝ × ℝ × ℝ) →ₗ[ℝ] E3 := o.equivFun.symm.toLinearMap.comp
    (Pᵀ.mulVecLin.comp orthoFrameVector.toLinearMap)
  let decode : E3 →ₗ[ℝ] (ℝ × ℝ × ℝ) := orthoFrameVector.symm.toLinearMap.comp
    (P.mulVecLin.comp o.equivFun.toLinearMap)
  let N := L.toAddSubgroup.comap f.toAddMonoidHom
  have hf (p : ℝ × ℝ × ℝ) : o.equivFun (f p) = Pᵀ *ᵥ orthoFrameVector p :=
    o.equivFun.apply_symm_apply _
  have hEncode (p : ℝ × ℝ × ℝ) : decode (f p) = p := by
    change orthoFrameVector.symm (P *ᵥ o.equivFun (f p)) = p
    rw [hf, Matrix.mulVec_mulVec, hPPt, Matrix.one_mulVec, orthoFrameVector.symm_apply_apply]
  have hDecode (x : E3) : f (decode x) = x := by
    apply o.equivFun.injective
    rw [hf]
    change Pᵀ *ᵥ orthoFrameVector (orthoFrameVector.symm (P *ᵥ o.equivFun x)) = _
    rw [orthoFrameVector.apply_symm_apply, Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
  haveI : DiscreteTopology (L : Set E3) :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  haveI : DiscreteTopology N := DiscreteTopology.preimage_of_continuous_injective
    (L : Set E3) f.continuous_of_finiteDimensional (Function.LeftInverse.injective hEncode)
  have hAction (Q : M3) (hQ : Q ∈ cpgRealSet k) (p : ℝ × ℝ × ℝ) (hp : p ∈ N) :
      orthoFrameVector.symm (Q *ᵥ orthoFrameVector p) ∈ N := by
    rw [hTable] at hQ
    obtain ⟨_, ⟨g, rfl⟩, hLift⟩ := hQ
    let M := LinearMap.toMatrix o o g.val.toLinearMap
    change P * M * Pᵀ = Q at hLift
    have hComm : Pᵀ * Q = M * Pᵀ := by
      rw [← hLift, ← Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc Pᵀ, hPtP, Matrix.one_mul]
    have he : f (orthoFrameVector.symm (Q *ᵥ orthoFrameVector p)) = g.val (f p) := by
      apply o.equivFun.injective
      rw [hf, orthoFrameVector.apply_symm_apply, Matrix.mulVec_mulVec, hComm,
        ← Matrix.mulVec_mulVec, ← hf]
      simpa only [M, Module.Basis.equivFun_apply, LinearIsometry.coe_toLinearMap] using
        LinearMap.toMatrix_mulVec_repr o o g.val.toLinearMap (f p)
    change f (orthoFrameVector.symm (Q *ᵥ orthoFrameVector p)) ∈ L
    rw [he]
    exact g.property.1 _ hp
  have hTableMem (A : Z3) (hA : A ∈ cpgElems k) : cpgCast A ∈ cpgRealSet k :=
    (nonhexagonal_table_mem k (by rcases hk with rfl | rfl <;> decide +kernel) A).mpr hA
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
  obtain ⟨⟨x₁, y₁, z₁⟩, h1, hn1⟩ := hWitness (LinearMap.fst ℝ ℝ (ℝ × ℝ)) (1, 0, 0) one_ne_zero
  obtain ⟨⟨x₂, y₂, z₂⟩, h2, hn2⟩ := hWitness
    ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 1, 0) one_ne_zero
  obtain ⟨⟨x₃, y₃, z₃⟩, h3, hn3⟩ := hWitness
    ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 0, 1) one_ne_zero
  change x₁ ≠ 0 at hn1
  change y₂ ≠ 0 at hn2
  change z₃ ≠ 0 at hn3
  have hK : k = 7 := by
    rcases hk with h7 | h10
    · exact h7
    · exfalso
      subst k
      have hRotate (x y z : ℝ) (h : (x, y, z) ∈ N) : (-y, x, z) ∈ N := by
        have he : cpgCast rotateBasalAxes *ᵥ orthoFrameVector (x, y, z) = orthoFrameVector (-y, x, z) := by
          funext i
          fin_cases i <;> norm_num [orthoFrameVector_apply, rotateBasalAxes, cpgCast_apply,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have hQ := hAction _ (hTableMem rotateBasalAxes (by decide +kernel)) _ h
        rwa [he, LinearEquiv.symm_apply_apply] at hQ
      have hPure (x y z : ℝ) (hp : (x, y, z) ∈ N) : (2*x, 2*y, 0) ∈ N ∧ (0, 0, 2*z) ∈ N := by
        have hr : (-x, -y, z) ∈ N := by simpa using hRotate (-y) x z (hRotate x y z hp)
        have he : (x, y, z) - (-x, -y, z) = (2*x, 2*y, 0) :=
          Prod.ext (by change x - -x = 2*x; ring)
            (Prod.ext (by change y - -y = 2*y; ring) (sub_self z))
        exact ⟨he ▸ N.sub_mem hp hr,
          by simpa only [Prod.mk_add_mk, add_neg_cancel, ← two_mul] using N.add_mem hp hr⟩
      obtain ⟨Q, hQorth, hQ₂, hQdet, hQ22, hStable⟩ := square_grid_vertical_mirror N
        ⟨2*x₁, 2*y₁, (hPure _ _ _ h1).1, fun he => mul_ne_zero two_ne_zero hn1 (congrArg Prod.fst he)⟩
        ⟨2*z₃, (hPure _ _ _ h3).2, mul_ne_zero two_ne_zero hn3⟩ hRotate
      let M := Pᵀ * Q * P
      let g := Matrix.toLin o o M
      have hM₂ : M * M = 1 := by
        calc
          _ = Pᵀ * Q * (P * Pᵀ) * Q * P := by dsimp [M]; noncomm_ring
          _ = Pᵀ * (Q * Q) * P := by rw [hPPt, Matrix.mul_one]; noncomm_ring
          _ = 1 := by rw [hQ₂, Matrix.mul_one, hPtP]
      have hMGram : Mᵀ * M = 1 := by
        simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        calc
          _ = Pᵀ * Qᵀ * (P * Pᵀ) * Q * P := by noncomm_ring
          _ = Pᵀ * (Qᵀ * Q) * P := by rw [hPPt, Matrix.mul_one]; noncomm_ring
          _ = 1 := by rw [hQorth, Matrix.mul_one, hPtP]
      have hg (x : E3) : o.equivFun (g x) = M *ᵥ o.equivFun x := by
        simpa only [g, Module.Basis.equivFun_apply] using Matrix.repr_toLin o o M x
      have hInner (x y : E3) : ⟪g x, g y⟫ = ⟪x, y⟫ := by
        change o.equivFun (g y) ⬝ᵥ o.equivFun (g x) = o.equivFun y ⬝ᵥ o.equivFun x
        rw [hg, hg, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hMGram, Matrix.one_mulVec]
        exact dotProduct_comm _ _
      have hGf (p : ℝ × ℝ × ℝ) : g (f p) = f (orthoFrameVector.symm (Q *ᵥ orthoFrameVector p)) := by
        apply o.equivFun.injective
        rw [hg, hf, hf, orthoFrameVector.apply_symm_apply]
        calc
          _ = Pᵀ *ᵥ (Q *ᵥ (P *ᵥ (Pᵀ *ᵥ orthoFrameVector p))) := by
            simp only [M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = _ := by rw [Matrix.mulVec_mulVec _ P Pᵀ, hPPt, Matrix.one_mulVec]
      have hPres (x : E3) (hx : x ∈ L) : g x ∈ L := by
        have hp : decode x ∈ N := by change f (decode x) ∈ L; rwa [hDecode]
        have h := hStable _ hp
        change f (orthoFrameVector.symm (Q *ᵥ orthoFrameVector (decode x))) ∈ L at h
        rwa [← hGf, hDecode] at h
      have hInvG (x : E3) : g (g x) = x := by
        apply o.equivFun.injective
        rw [hg, hg, Matrix.mulVec_mulVec, hM₂, Matrix.one_mulVec]
      let latticeG : LatticeIsometry L :=
        ⟨g.isometryOfInner hInner, hPres, fun y hy => ⟨g y, hPres y hy, hInvG y⟩⟩
      have hIn : M ∈ latticeIsometryCartesianSet L := by
        refine ⟨latticeG, ?_⟩
        change LinearMap.toMatrix o o g = M
        exact LinearMap.toMatrix_toLin o o M
      have hQIn : Q ∈ cpgRealSet 10 := by
        rw [hTable]
        refine ⟨M, hIn, ?_⟩
        calc
          _ = (P * Pᵀ) * Q * (P * Pᵀ) := by dsimp [M]; noncomm_ring
          _ = Q := by rw [hPPt, Matrix.one_mul, Matrix.mul_one]
      have hEmbed (A : Z3) : cpgEmbed (cpgIsHex 10) A = cpgCast A := by
        change (1 : M3) * cpgCast A * (1 : M3)⁻¹ = cpgCast A
        simp
      change Q ∈ cpgRealFinset 10 at hQIn
      rw [cpgRealFinset, Finset.mem_image] at hQIn
      obtain ⟨A, hA, he⟩ := hQIn
      rw [hEmbed] at he
      have hDetA : A.det = -1 := by
        have hDetReal : (A.det : ℝ) = -1 := by rw [← cpgCast_det, he, hQdet]
        exact_mod_cast hDetReal
      have hCheck : (cpgElems 10).all (fun A => decide (A.det = -1 → A 2 2 = -1)) = true := by
        decide +kernel
      have hA22 : A 2 2 = -1 :=
        (of_decide_eq_true (List.all_eq_true.mp hCheck _ (List.mem_toFinset.mp hA))) hDetA
      have he22 : cpgCast A 2 2 = Q 2 2 := congrArg (fun A : M3 => A 2 2) he
      rw [cpgCast_apply, hA22, hQ22] at he22
      norm_num at he22
  have hX (x y z : ℝ) (h : (x, y, z) ∈ N) : (-x, y, z) ∈ N := by
    have he : cpgCast reflectFirst *ᵥ orthoFrameVector (x, y, z) = orthoFrameVector (-x, y, z) := by
      funext i
      fin_cases i <;> norm_num [orthoFrameVector_apply, reflectFirst, cpgCast_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    have hQ := hAction _ (hTableMem _ (hK.symm ▸ (by decide +kernel : reflectFirst ∈ cpgElems 7))) _ h
    rwa [he, LinearEquiv.symm_apply_apply] at hQ
  have hY (x y z : ℝ) (h : (x, y, z) ∈ N) : (x, -y, z) ∈ N := by
    have he : cpgCast reflectSecond *ᵥ orthoFrameVector (x, y, z) = orthoFrameVector (x, -y, z) := by
      funext i
      fin_cases i <;> norm_num [orthoFrameVector_apply, reflectSecond, cpgCast_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    have hQ := hAction _ (hTableMem _ (hK.symm ▸ (by decide +kernel : reflectSecond ∈ cpgElems 7))) _ h
    rwa [he, LinearEquiv.symm_apply_apply] at hQ
  have hZ (x y z : ℝ) (h : (x, y, z) ∈ N) : (x, y, -z) ∈ N := by
    have he : cpgCast reflectThird *ᵥ orthoFrameVector (x, y, z) = orthoFrameVector (x, y, -z) := by
      funext i
      fin_cases i <;> norm_num [orthoFrameVector_apply, reflectThird, cpgCast_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    have hQ := hAction _ (hTableMem _ (hK.symm ▸ (by decide +kernel : reflectThird ∈ cpgElems 7))) _ h
    rwa [he, LinearEquiv.symm_apply_apply] at hQ
  have hXnonzero : ∃ x : ℝ, (x, 0, 0) ∈ N ∧ x ≠ 0 := by
    refine ⟨2*x₁, ?_, mul_ne_zero two_ne_zero hn1⟩
    have he : (x₁, y₁, z₁) - (-x₁, y₁, z₁) = (2*x₁, 0, 0) :=
      Prod.ext (by change x₁ - -x₁ = 2*x₁; ring) (Prod.ext (sub_self y₁) (sub_self z₁))
    exact he ▸ N.sub_mem h1 (hX _ _ _ h1)
  have hYnonzero : ∃ y : ℝ, (0, y, 0) ∈ N ∧ y ≠ 0 := by
    refine ⟨2*y₂, ?_, mul_ne_zero two_ne_zero hn2⟩
    have he : (x₂, y₂, z₂) - (x₂, -y₂, z₂) = (0, 2*y₂, 0) :=
      Prod.ext (sub_self x₂) (Prod.ext (by change y₂ - -y₂ = 2*y₂; ring) (sub_self z₂))
    exact he ▸ N.sub_mem h2 (hY _ _ _ h2)
  have hZnonzero : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0 := by
    refine ⟨2*z₃, ?_, mul_ne_zero two_ne_zero hn3⟩
    have he : (x₃, y₃, z₃) - (x₃, y₃, -z₃) = (0, 0, 2*z₃) :=
      Prod.ext (sub_self x₃) (Prod.ext (sub_self y₃) (by change z₃ - -z₃ = 2*z₃; ring))
    exact he ▸ N.sub_mem h3 (hZ _ _ _ h3)
  obtain ⟨a, d, c, S, ha, hd, hc, hS, hPoints⟩ :=
    orthorhombic_reflection_conventional_cell N hXnonzero hYnonzero hZnonzero hX hY hZ
  exact ⟨P, a, d, c, S, hP, hK ▸ hTable, ha, hd, hc, hS, hPoints⟩

end Coelestis.SolidState
