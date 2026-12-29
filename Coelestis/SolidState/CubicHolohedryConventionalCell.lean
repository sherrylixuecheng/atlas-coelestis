import Coelestis.SolidState.PointGroupFrames
import Coelestis.SolidState.SellingHolohedry
import Coelestis.SolidState.CubicConventionalCell

/-!
# Order-48 lattice holohedry and the cubic conventional cell (SS-11)

For a rank-three lattice in Euclidean three-space, the matrices of its
lattice isometries in an orthonormal basis form a crystallographic point
group. Integrality in its lattice basis is a consequence of preservation
of the lattice. The sole order-48 point-group representative is
`m-3m`, whose coordinate reflections and axis cycle give a cubic frame.
The conventional-cell result then exhausts the primitive, body-centred
and face-centred possibilities in this frame.

The crystallographic labels and centring cosets follow International Tables
for Crystallography, Vol. A, §§1.3.2.4 and 1.3.4.4.3.
-/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "cartesianBasis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- Matrices of the full lattice isometry group in standard orthonormal coordinates. -/
noncomputable def latticeIsometryCartesianSet (L : Submodule ℤ E3) : Set M3 :=
  Set.range fun f : LatticeIsometry L =>
    LinearMap.toMatrix cartesianBasis cartesianBasis f.val.toLinearMap

/-- The point with coordinates `(x,y,z)` in the frame that sends original
Cartesian coordinates to new coordinates by applying `P`. -/
noncomputable def cubicFramePoint (P : M3) (x y z : ℝ) : E3 :=
  (cartesianBasis).equivFun.symm (Pᵀ *ᵥ ![x, y, z])

/-- An actual rank-three lattice holohedry, expressed in Cartesian coordinates,
is orthogonally conjugate to a unique crystallographic point-group representative. -/
theorem lattice_isometry_cartesian_classification (b : Module.Basis (Fin 3) ℝ E3)
    [Finite (LatticeIsometry (Submodule.span ℤ (Set.range b)))] :
    ∃! k : Fin 32, CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b)))
      (cpgRealSet k) := by
  let o := EuclideanSpace.basisFun (Fin 3) ℝ
  let L := Submodule.span ℤ (Set.range b)
  let G := latticeIsometryCartesianSet L
  apply cpg_classification G
  · exact Set.finite_range _
  · let f : LatticeIsometry L :=
      ⟨LinearIsometry.id, fun _ hx => hx, fun y hy => ⟨y, hy, rfl⟩⟩
    exact ⟨f, LinearMap.toMatrix_id o.toBasis⟩
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    let h : LatticeIsometry L :=
      ⟨f.val.comp g.val,
        fun x hx => f.property.1 _ (g.property.1 x hx),
        fun z hz => by
          obtain ⟨y, hy, hfy⟩ := f.property.2 z hz
          obtain ⟨x, hx, hgx⟩ := g.property.2 y hy
          exact ⟨x, hx, by change f.val (g.val x) = z; rw [hgx, hfy]⟩⟩
    exact ⟨h, LinearMap.toMatrix_comp _ _ _ _ _⟩
  · rintro _ ⟨f, rfl⟩
    let e := LinearIsometryEquiv.ofSurjective f.val
      (LinearMap.surjective_of_injective (f := f.val.toLinearMap) f.val.injective)
    exact e.toMatrix_mem_unitaryGroup o o
  · let B := o.toBasis.toMatrix b
    letI : Invertible B := o.toBasis.invertibleToMatrix b
    refine ⟨B, Matrix.isUnit_det_of_invertible B, ?_⟩
    rintro _ ⟨f, rfl⟩
    have hInverse : B⁻¹ = b.toMatrix o.toBasis :=
      Matrix.inv_eq_left_inv (b.toMatrix_mul_toMatrix_flip o.toBasis)
    change ∃ n : Matrix (Fin 3) (Fin 3) ℤ,
      B⁻¹ * LinearMap.toMatrix o.toBasis o.toBasis f.val.toLinearMap * B =
        n.map (Int.cast : ℤ → ℝ)
    have hChange := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      b o.toBasis b o.toBasis f.val.toLinearMap
    rw [hInverse]
    change ∃ n : Matrix (Fin 3) (Fin 3) ℤ,
      b.toMatrix o.toBasis * LinearMap.toMatrix o.toBasis o.toBasis f.val.toLinearMap *
        o.toBasis.toMatrix b = n.map (Int.cast : ℤ → ℝ)
    rw [hChange]
    have hCoords (j i : Fin 3) : ∃ n : ℤ, (n : ℝ) = b.repr (f.val (b j)) i :=
      ((b.mem_span_iff_repr_mem ℤ _).mp
        (f.property.1 _ (Submodule.subset_span (Set.mem_range_self j)))) i
    choose n hn using hCoords
    refine ⟨Matrix.of (fun i j => n j i), ?_⟩
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, Matrix.of_apply, LinearIsometry.coe_toLinearMap]
    exact (hn j i).symm

private def tripleAsVector : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv p := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' t p := by funext i; fin_cases i <;> rfl

private lemma tripleAsVector_apply (p : ℝ × ℝ × ℝ) :
    tripleAsVector p = ![p.1, p.2.1, p.2.2] := rfl

private def cubicReflectX : Matrix (Fin 3) (Fin 3) ℤ := !![-1,0,0; 0,1,0; 0,0,1]
private def cubicReflectY : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0; 0,-1,0; 0,0,1]
private def cubicReflectZ : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0; 0,1,0; 0,0,-1]
private def cubicCycle : Matrix (Fin 3) (Fin 3) ℤ := !![0,1,0; 0,0,1; 1,0,0]

private lemma cubic_table_mem (A : Matrix (Fin 3) (Fin 3) ℤ) (h : A ∈ cpgElems 31) :
    cpgCast A ∈ cpgRealSet 31 := by
  change cpgCast A ∈ cpgRealFinset 31
  rw [cpgRealFinset, Finset.mem_image]
  refine ⟨A, List.mem_toFinset.mpr h, ?_⟩
  change (1 : M3) * cpgCast A * (1 : M3)⁻¹ = cpgCast A
  simp

/-- A full rank-three lattice with 48 isometries admits a cubic orthogonal
frame, and in that frame its points are exactly the conventional translates
of the primitive, body-centred or face-centred cosets. -/
theorem cubic_cell_of_lattice_isometry_card (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 48) :
    ∃ (P : M3) (a : ℝ) (S : Set OrthoParity),
      P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ 0 < a ∧
      (∀ t : ℝ, cubicFramePoint P t 0 0 ∈ Submodule.span ℤ (Set.range b) ↔
        ∃ n : ℤ, t = a * n) ∧
      (S = orthoP ∨ S = orthoI ∨ S = orthoF) ∧
      (∀ x y z : ℝ, cubicFramePoint P x y z ∈ Submodule.span ℤ (Set.range b) ↔
        ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
          x = a * (i + orthoHalf u.1) ∧
          y = a * (j + orthoHalf u.2.1) ∧
          z = a * (k + orthoHalf u.2.2)) := by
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
    Nat.finite_of_card_ne_zero (by change Nat.card (LatticeIsometry L) = 48 at hCard; omega)
  have hOrder : G.ncard = 48 := by
    change (Set.range matrixOf).ncard = 48
    rwa [Set.ncard_range_of_injective hMatrixInj]
  obtain ⟨k, ⟨P, hP, hPG⟩, _⟩ := lattice_isometry_cartesian_classification b
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP
  have hConjInj : Function.Injective (fun R : M3 => P * R * Pᵀ) := by
    intro R S he
    have hUndo (A : M3) : Pᵀ * (P * A * Pᵀ) * P = A := by
      calc
        _ = (Pᵀ * P) * A * (Pᵀ * P) := by noncomm_ring
        _ = A := by rw [hPtP, Matrix.one_mul, Matrix.mul_one]
    exact (hUndo R).symm.trans ((congrArg (fun A => Pᵀ * A * P) he).trans (hUndo S))
  have hKOrder : (cpgRealSet k).ncard = 48 := by
    rw [hPG, Set.ncard_image_of_injective _ hConjInj, hOrder]
  have hTableOrder : cpgOrder k = 48 := by
    simpa only [cpgRealSet, Set.ncard_coe_finset, cpgRealFinset_card] using hKOrder
  have hUniqueOrder : ∀ j : Fin 32, cpgOrder j = 48 → j = 31 := by decide +kernel
  have hCubic : cpgRealSet 31 = (fun R : M3 => P * R * Pᵀ) '' G := by
    simpa only [hUniqueOrder k hTableOrder] using hPG
  let f : (ℝ × ℝ × ℝ) →ₗ[ℝ] E3 :=
    o.equivFun.symm.toLinearMap.comp (Pᵀ.mulVecLin.comp tripleAsVector.toLinearMap)
  let N := L.toAddSubgroup.comap f.toAddMonoidHom
  have hf (p : ℝ × ℝ × ℝ) : o.equivFun (f p) = Pᵀ *ᵥ tripleAsVector p :=
    o.equivFun.apply_symm_apply _
  have hInv (v : Fin 3 → ℝ) : P *ᵥ (Pᵀ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hPPt, Matrix.one_mulVec]
  have hfInj : Function.Injective f := by
    intro p q he
    apply tripleAsVector.injective
    rw [← hInv (tripleAsVector p), ← hf, he, hf, hInv]
  haveI : DiscreteTopology (L : Set E3) :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  haveI : DiscreteTopology N :=
    DiscreteTopology.preimage_of_continuous_injective (L : Set E3)
      f.continuous_of_finiteDimensional hfInj
  have hTransport (Q : M3) (hQ : Q ∈ cpgRealSet 31) (p : ℝ × ℝ × ℝ) (hp : p ∈ N) :
      tripleAsVector.symm (Q *ᵥ tripleAsVector p) ∈ N := by
    rw [hCubic] at hQ
    obtain ⟨_, ⟨g, rfl⟩, hLift⟩ := hQ
    change P * matrixOf g * Pᵀ = Q at hLift
    have hComm : Pᵀ * Q = matrixOf g * Pᵀ := by
      rw [← hLift, ← Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc Pᵀ, hPtP, Matrix.one_mul]
    have he : f (tripleAsVector.symm (Q *ᵥ tripleAsVector p)) = g.val (f p) := by
      apply o.equivFun.injective
      rw [hf, tripleAsVector.apply_symm_apply, Matrix.mulVec_mulVec, hComm,
        ← Matrix.mulVec_mulVec, ← hf]
      simpa only [matrixOf, Module.Basis.equivFun_apply, LinearIsometry.coe_toLinearMap] using
        LinearMap.toMatrix_mulVec_repr o o g.val.toLinearMap (f p)
    change f (tripleAsVector.symm (Q *ᵥ tripleAsVector p)) ∈ L
    rw [he]
    exact g.property.1 _ hp
  have hReflectX (x y z : ℝ) (h : (x, y, z) ∈ N) : (-x, y, z) ∈ N := by
    have hQ := hTransport (cpgCast cubicReflectX) (cubic_table_mem _ (by decide +kernel)) _ h
    have he : cpgCast cubicReflectX *ᵥ tripleAsVector (x, y, z) =
        tripleAsVector (-x, y, z) := by
      funext i
      fin_cases i <;> norm_num [tripleAsVector_apply, cubicReflectX, cpgCast_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    rwa [he, LinearEquiv.symm_apply_apply] at hQ
  have hReflectY (x y z : ℝ) (h : (x, y, z) ∈ N) : (x, -y, z) ∈ N := by
    have hQ := hTransport (cpgCast cubicReflectY) (cubic_table_mem _ (by decide +kernel)) _ h
    have he : cpgCast cubicReflectY *ᵥ tripleAsVector (x, y, z) =
        tripleAsVector (x, -y, z) := by
      funext i
      fin_cases i <;> norm_num [tripleAsVector_apply, cubicReflectY, cpgCast_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    rwa [he, LinearEquiv.symm_apply_apply] at hQ
  have hReflectZ (x y z : ℝ) (h : (x, y, z) ∈ N) : (x, y, -z) ∈ N := by
    have hQ := hTransport (cpgCast cubicReflectZ) (cubic_table_mem _ (by decide +kernel)) _ h
    have he : cpgCast cubicReflectZ *ᵥ tripleAsVector (x, y, z) =
        tripleAsVector (x, y, -z) := by
      funext i
      fin_cases i <;> norm_num [tripleAsVector_apply, cubicReflectZ, cpgCast_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    rwa [he, LinearEquiv.symm_apply_apply] at hQ
  have hCycle (x y z : ℝ) (h : (x, y, z) ∈ N) : (y, z, x) ∈ N := by
    have hQ := hTransport (cpgCast cubicCycle) (cubic_table_mem _ (by decide +kernel)) _ h
    have he : cpgCast cubicCycle *ᵥ tripleAsVector (x, y, z) =
        tripleAsVector (y, z, x) := by
      funext i
      fin_cases i <;> norm_num [tripleAsVector_apply, cubicCycle, cpgCast_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    rwa [he, LinearEquiv.symm_apply_apply] at hQ
  have hNZ : ∃ x y z : ℝ, (x, y, z) ∈ N ∧ x ≠ 0 := by
    by_contra! hZero
    let p := tripleAsVector.symm (P *ᵥ o.equivFun (b 0))
    have hp : f p = b 0 := by
      apply o.equivFun.injective
      rw [hf]
      change Pᵀ *ᵥ tripleAsVector (tripleAsVector.symm (P *ᵥ o.equivFun (b 0))) = _
      rw [tripleAsVector.apply_symm_apply, Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
    have hpN : p ∈ N := by
      change f p ∈ L
      rw [hp]
      exact Submodule.subset_span (Set.mem_range_self 0)
    have hpN' : (p.1, p.2.1, p.2.2) ∈ N := hpN
    have hc₁ := hCycle p.1 p.2.1 p.2.2 hpN'
    have hc₂ := hCycle p.2.1 p.2.2 p.1 hc₁
    have hpZero : p = 0 :=
      Prod.ext (hZero _ _ _ hpN') (Prod.ext (hZero _ _ _ hc₁) (hZero _ _ _ hc₂))
    exact b.ne_zero 0 (by rw [← hp, hpZero, map_zero])
  obtain ⟨a, S, ha, hAxial, hClass, hPoints⟩ :=
    cubic_conventional_cell N hNZ hReflectX hReflectY hReflectZ hCycle
  exact ⟨P, a, S, hP, ha, hAxial, hClass, hPoints⟩

end Coelestis.SolidState
