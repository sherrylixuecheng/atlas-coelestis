import Coelestis.SolidState.CubicHolohedryConventionalCell

/-!
# Order-24 lattice holohedry is hexagonal (SS-11)

A lattice contains the negative of each of its points, so its holohedry contains
central inversion. For order 24, this leaves `m-3` and `6/mmm` in the point-group
table. In an `m-3` frame, coordinate reflections and the axis cycle give one of
the conventional cubic grids. All three grids also admit an axis swap missing
from `m-3`, so that table group cannot be a full lattice holohedry.
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "cartesianBasis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

private def xyzVector : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv p := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' a p := by funext i; fin_cases i <;> rfl

private lemma xyzVector_apply (p : ℝ × ℝ × ℝ) : xyzVector p = ![p.1, p.2.1, p.2.2] := rfl

private def reflectFirst : Z3 := !![-1,0,0; 0,1,0; 0,0,1]
private def reflectSecond : Z3 := !![1,0,0; 0,-1,0; 0,0,1]
private def reflectThird : Z3 := !![1,0,0; 0,1,0; 0,0,-1]
private def cycleAxes : Z3 := !![0,1,0; 0,0,1; 1,0,0]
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

private lemma basalSwap_mem_cubic_centering (S : Set OrthoParity)
    (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF) (u : OrthoParity) (hu : u ∈ S) :
    basalSwap u ∈ S := by
  rcases hS with rfl | rfl | rfl
  · simp only [orthoP, Set.mem_singleton_iff] at hu ⊢
    subst u
    rfl
  · simp only [orthoI, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp only [orthoF, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- The crystallographic point group `m-3` cannot be the full isometry group of a rank-three
lattice. The lattice would also admit a coordinate swap missing from this representative. -/
theorem lattice_holohedry_excludes_cubic_m_minus_three (b : Module.Basis (Fin 3) ℝ E3) :
    ¬ CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) (cpgRealSet 28) := by
  rintro ⟨P, hP, hTable⟩
  let o := cartesianBasis
  let L := Submodule.span ℤ (Set.range b)
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP
  let f : (ℝ × ℝ × ℝ) →ₗ[ℝ] E3 :=
    o.equivFun.symm.toLinearMap.comp (Pᵀ.mulVecLin.comp xyzVector.toLinearMap)
  let N := L.toAddSubgroup.comap f.toAddMonoidHom
  have hf (p : ℝ × ℝ × ℝ) : o.equivFun (f p) = Pᵀ *ᵥ xyzVector p :=
    o.equivFun.apply_symm_apply _
  have hInv (v : Fin 3 → ℝ) : P *ᵥ (Pᵀ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hPPt, Matrix.one_mulVec]
  have hfInj : Function.Injective f := by
    intro p q he
    apply xyzVector.injective
    rw [← hInv (xyzVector p), ← hf, he, hf, hInv]
  have hfSurj : Function.Surjective f := by
    intro x
    refine ⟨xyzVector.symm (P *ᵥ o.equivFun x), o.equivFun.injective ?_⟩
    rw [hf, xyzVector.apply_symm_apply, Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
  haveI : DiscreteTopology (L : Set E3) :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  haveI : DiscreteTopology N :=
    DiscreteTopology.preimage_of_continuous_injective (L : Set E3)
      f.continuous_of_finiteDimensional hfInj
  have hTransport (Q : M3) (hQ : Q ∈ cpgRealSet 28) (p : ℝ × ℝ × ℝ) (hp : p ∈ N) :
      xyzVector.symm (Q *ᵥ xyzVector p) ∈ N := by
    rw [hTable] at hQ
    obtain ⟨_, ⟨g, rfl⟩, hLift⟩ := hQ
    let M := LinearMap.toMatrix o o g.val.toLinearMap
    change P * M * Pᵀ = Q at hLift
    have hComm : Pᵀ * Q = M * Pᵀ := by
      rw [← hLift, ← Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc Pᵀ, hPtP, Matrix.one_mul]
    have he : f (xyzVector.symm (Q *ᵥ xyzVector p)) = g.val (f p) := by
      apply o.equivFun.injective
      rw [hf, xyzVector.apply_symm_apply, Matrix.mulVec_mulVec, hComm,
        ← Matrix.mulVec_mulVec, ← hf]
      simpa only [M, Module.Basis.equivFun_apply, LinearIsometry.coe_toLinearMap] using
        LinearMap.toMatrix_mulVec_repr o o g.val.toLinearMap (f p)
    change f (xyzVector.symm (Q *ᵥ xyzVector p)) ∈ L
    rw [he]
    exact g.property.1 _ hp
  have hTableMem (A : Z3) (hA : A ∈ cpgElems 28) : cpgCast A ∈ cpgRealSet 28 :=
    (nonhexagonal_table_mem 28 (by decide +kernel) A).mpr hA
  have hX (x y z : ℝ) (h : (x, y, z) ∈ N) : (-x, y, z) ∈ N := by
    have he : cpgCast reflectFirst *ᵥ xyzVector (x, y, z) = xyzVector (-x, y, z) := by
      funext i
      fin_cases i <;> norm_num [xyzVector_apply, reflectFirst, cpgCast_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    have hQ := hTransport (cpgCast reflectFirst) (hTableMem _ (by decide +kernel)) _ h
    rwa [he, LinearEquiv.symm_apply_apply] at hQ
  have hY (x y z : ℝ) (h : (x, y, z) ∈ N) : (x, -y, z) ∈ N := by
    have he : cpgCast reflectSecond *ᵥ xyzVector (x, y, z) = xyzVector (x, -y, z) := by
      funext i
      fin_cases i <;> norm_num [xyzVector_apply, reflectSecond, cpgCast_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    have hQ := hTransport (cpgCast reflectSecond) (hTableMem _ (by decide +kernel)) _ h
    rwa [he, LinearEquiv.symm_apply_apply] at hQ
  have hZ (x y z : ℝ) (h : (x, y, z) ∈ N) : (x, y, -z) ∈ N := by
    have he : cpgCast reflectThird *ᵥ xyzVector (x, y, z) = xyzVector (x, y, -z) := by
      funext i
      fin_cases i <;> norm_num [xyzVector_apply, reflectThird, cpgCast_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    have hQ := hTransport (cpgCast reflectThird) (hTableMem _ (by decide +kernel)) _ h
    rwa [he, LinearEquiv.symm_apply_apply] at hQ
  have hCycle (x y z : ℝ) (h : (x, y, z) ∈ N) : (y, z, x) ∈ N := by
    have he : cpgCast cycleAxes *ᵥ xyzVector (x, y, z) = xyzVector (y, z, x) := by
      funext i
      fin_cases i <;> norm_num [xyzVector_apply, cycleAxes, cpgCast_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    have hQ := hTransport (cpgCast cycleAxes) (hTableMem _ (by decide +kernel)) _ h
    rwa [he, LinearEquiv.symm_apply_apply] at hQ
  have hNZ : ∃ x y z : ℝ, (x, y, z) ∈ N ∧ x ≠ 0 := by
    by_contra! hZero
    obtain ⟨⟨x, y, z⟩, hp⟩ := hfSurj (b 0)
    have hpN : (x, y, z) ∈ N := by
      change f (x, y, z) ∈ L
      rw [hp]
      exact Submodule.subset_span (Set.mem_range_self 0)
    have h₁ := hCycle x y z hpN
    have h₂ := hCycle y z x h₁
    have hpZero : ((x, y, z) : ℝ × ℝ × ℝ) = 0 :=
      Prod.ext (hZero _ _ _ hpN) (Prod.ext (hZero _ _ _ h₁) (hZero _ _ _ h₂))
    exact b.ne_zero 0 (by rw [← hp, hpZero, map_zero])
  obtain ⟨a, S, _, _, hS, hPoints⟩ := cubic_conventional_cell N hNZ hX hY hZ hCycle
  have hSwap (x y z : ℝ) (hp : (x, y, z) ∈ N) : (y, x, z) ∈ N := by
    obtain ⟨i, j, k, u, hu, hx, hy, hz⟩ := (hPoints x y z).mp hp
    exact (hPoints y x z).mpr ⟨j, i, k, basalSwap u, basalSwap_mem_cubic_centering S hS u hu,
      hy, hx, hz⟩
  let Q := cpgCast swapBasalAxes
  have hQsym : Qᵀ = Q := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, swapBasalAxes, cpgCast_apply, Matrix.transpose_apply]
  have hQsq : Q * Q = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, swapBasalAxes, cpgCast_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  let M := Pᵀ * Q * P
  let g := Matrix.toLin o o M
  have hM₂ : M * M = 1 := by
    calc
      _ = Pᵀ * Q * (P * Pᵀ) * Q * P := by dsimp [M]; noncomm_ring
      _ = Pᵀ * (Q * Q) * P := by rw [hPPt, Matrix.mul_one]; noncomm_ring
      _ = 1 := by rw [hQsq, Matrix.mul_one, hPtP]
  have hMSym : Mᵀ = M := by
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hQsym]
    noncomm_ring
  have hg (x : E3) : o.equivFun (g x) = M *ᵥ o.equivFun x := by
    simpa only [g, Module.Basis.equivFun_apply] using Matrix.repr_toLin o o M x
  have hInner (x y : E3) : ⟪g x, g y⟫ = ⟪x, y⟫ := by
    change o.equivFun (g y) ⬝ᵥ o.equivFun (g x) = o.equivFun y ⬝ᵥ o.equivFun x
    rw [hg, hg, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hMSym, hM₂,
      Matrix.one_mulVec]
    exact dotProduct_comm _ _
  have hGf (p : ℝ × ℝ × ℝ) : g (f p) = f (p.2.1, p.1, p.2.2) := by
    have hQvec : Q *ᵥ xyzVector p = xyzVector (p.2.1, p.1, p.2.2) := by
      funext i
      fin_cases i <;> norm_num [xyzVector_apply, Q, swapBasalAxes, cpgCast_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    apply o.equivFun.injective
    calc
      _ = M *ᵥ (Pᵀ *ᵥ xyzVector p) := by rw [hg, hf]
      _ = Pᵀ *ᵥ (Q *ᵥ (P *ᵥ (Pᵀ *ᵥ xyzVector p))) := by
        simp only [M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = o.equivFun (f (p.2.1, p.1, p.2.2)) := by rw [hInv, hQvec, hf]
  have hPres (x : E3) (hx : x ∈ L) : g x ∈ L := by
    obtain ⟨⟨u, v, w⟩, rfl⟩ := hfSurj x
    have hp : (u, v, w) ∈ N := hx
    rw [hGf]
    exact hSwap u v w hp
  have hInvG (x : E3) : g (g x) = x := by
    apply o.equivFun.injective
    rw [hg, hg, Matrix.mulVec_mulVec, hM₂, Matrix.one_mulVec]
  let latticeG : LatticeIsometry L :=
    ⟨g.isometryOfInner hInner, hPres, fun y hy => ⟨g y, hPres y hy, hInvG y⟩⟩
  have hIn : M ∈ latticeIsometryCartesianSet L := by
    refine ⟨latticeG, ?_⟩
    change LinearMap.toMatrix o o g = M
    exact LinearMap.toMatrix_toLin o o M
  have hQIn : Q ∈ cpgRealSet 28 := by
    rw [hTable]
    refine ⟨M, hIn, ?_⟩
    calc
      _ = (P * Pᵀ) * Q * (P * Pᵀ) := by dsimp [M]; noncomm_ring
      _ = Q := by rw [hPPt, Matrix.one_mul, Matrix.mul_one]
  exact (by decide +kernel : swapBasalAxes ∉ cpgElems 28)
    ((nonhexagonal_table_mem 28 (by decide +kernel) swapBasalAxes).mp hQIn)

/-- A rank-three lattice with 24 isometries has the hexagonal holohedry `6/mmm`. -/
theorem hexagonal_holohedry_of_lattice_isometry_card (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 24) :
    CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) (cpgRealSet 26) := by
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
    Nat.finite_of_card_ne_zero (by change Nat.card (LatticeIsometry L) = 24 at hCard; omega)
  have hOrder : G.ncard = 24 := by
    change (Set.range matrixOf).ncard = 24
    rwa [Set.ncard_range_of_injective hMatrixInj]
  obtain ⟨k, ⟨P, hP, hTable⟩, _⟩ := lattice_isometry_cartesian_classification b
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP
  have hConjInj : Function.Injective (fun R : M3 => P * R * Pᵀ) := by
    intro R S he
    have hUndo (A : M3) : Pᵀ * (P * A * Pᵀ) * P = A := by
      calc
        _ = (Pᵀ * P) * A * (Pᵀ * P) := by noncomm_ring
        _ = A := by rw [hPtP, Matrix.one_mul, Matrix.mul_one]
    exact (hUndo R).symm.trans ((congrArg (fun A => Pᵀ * A * P) he).trans (hUndo S))
  have hKOrder : (cpgRealSet k).ncard = 24 := by
    rw [hTable, Set.ncard_image_of_injective _ hConjInj, hOrder]
  have hTableOrder : cpgOrder k = 24 := by
    simpa only [cpgRealSet, Set.ncard_coe_finset, cpgRealFinset_card] using hKOrder
  have hPossibilities : ∀ k : Fin 32, cpgOrder k = 24 → k = 26 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by
    decide +kernel
  let reverse : LatticeIsometry L :=
    ⟨(LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3).toLinearIsometry,
      fun x hx => L.neg_mem hx, fun y hy => ⟨-y, L.neg_mem hy, neg_neg y⟩⟩
  have hMinusG : (-1 : M3) ∈ G := by
    refine ⟨reverse, ?_⟩
    change LinearMap.toMatrix o o (-LinearMap.id) = -1
    rw [map_neg, LinearMap.toMatrix_id]
  have hMinusTable : cpgCast (-1 : Z3) ∈ cpgRealSet k := by
    rw [hTable]
    refine ⟨-1, hMinusG, ?_⟩
    change P * (-1 : M3) * Pᵀ = cpgCast (-1 : Z3)
    rw [map_neg, map_one, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hPPt]
  rcases hPossibilities k hTableOrder with rfl | rfl | rfl | rfl
  · exact ⟨P, hP, hTable⟩
  · exact False.elim (lattice_holohedry_excludes_cubic_m_minus_three b ⟨P, hP, hTable⟩)
  · exact False.elim ((by decide +kernel : (-1 : Z3) ∉ cpgElems 29)
      ((nonhexagonal_table_mem 29 (by decide +kernel) _).mp hMinusTable))
  · exact False.elim ((by decide +kernel : (-1 : Z3) ∉ cpgElems 30)
      ((nonhexagonal_table_mem 30 (by decide +kernel) _).mp hMinusTable))

end Coelestis.SolidState
