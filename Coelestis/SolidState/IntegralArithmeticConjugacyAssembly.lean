import Coelestis.SolidState.LatticeArithmeticFrameTransportAssembly
import Coelestis.SolidState.BravaisExactRepresentativeAssembly
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Actual lattice arithmetic equivalence and integral matrix conjugacy (SS-11)

In real coordinates, function conjugacy of the full linear action is
equivalent to matrix conjugacy. In primitive integer lattice coordinates, a
real matrix carries the integer grid onto itself exactly when it comes from
a unimodular integer matrix. Together these identify the arithmetic relation
on actual Euclidean lattices with integral conjugacy of the full primitive
basis holohedry representations.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3

/-- The actions of a Cartesian coordinate matrix table, viewed as functions. -/
def matrixLatticeActions (G : Set M3) : Set (V3 → V3) :=
  (fun A : M3 => fun x : V3 => A *ᵥ x) '' G

/-- The complete actual holohedry in the real coordinates of a primitive basis. -/
noncomputable def primitiveBasisHolohedry (b : Basis3) : Set M3 :=
  Set.range (fun f : LatticeIsometry (Submodule.span ℤ (Set.range b)) =>
    LinearMap.toMatrix b b f.val.toLinearMap)

private lemma matrix_action_transport (e : V3 ≃ₗ[ℝ] V3) (A : M3)
    (ha : ∀ x, e x = A *ᵥ x) (hb : ∀ x, e.symm x = A⁻¹ *ᵥ x) (G : Set M3) :
    conjugatedLatticeAction e '' matrixLatticeActions G =
      matrixLatticeActions ((fun R : M3 => A * R * A⁻¹) '' G) := by
  rw [matrixLatticeActions, matrixLatticeActions, Set.image_image, Set.image_image]
  congr 1
  funext R x
  change e (R *ᵥ e.symm x) = (A * R * A⁻¹) *ᵥ x
  rw [ha, hb, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma matrixLatticeActions_injective : Function.Injective matrixLatticeActions :=
  Function.Injective.image_injective (show Function.Injective (fun A : M3 => fun x : V3 => A *ᵥ x)
    from Matrix.mulVec_injective)

/-- In Cartesian coordinates, arithmetic equivalence of grids with prescribed full
actions is equivalent to preserving the grid and conjugating the matrix tables. -/
theorem linear_lattice_arithmetic_equiv_matrix_iff (S T : Set V3) (G H : Set M3) :
    LinearLatticeArithmeticEquiv S T (matrixLatticeActions G) (matrixLatticeActions H) ↔
      ∃ A : M3, IsUnit A.det ∧ (fun x : V3 => A *ᵥ x) '' S = T ∧
        (fun R : M3 => A * R * A⁻¹) '' G = H := by
  constructor
  · rintro ⟨e, hGrid, hActions⟩
    let A := e.toLinearMap.toMatrix'
    let B := e.symm.toLinearMap.toMatrix'
    have ha (x : V3) : e x = A *ᵥ x := (LinearMap.toMatrix'_mulVec e.toLinearMap x).symm
    have hb (x : V3) : e.symm x = B *ᵥ x := (LinearMap.toMatrix'_mulVec e.symm.toLinearMap x).symm
    have hBA : B * A = 1 := by
      apply Matrix.mulVec_injective
      funext x
      rw [← Matrix.mulVec_mulVec, ← ha, ← hb, e.symm_apply_apply, Matrix.one_mulVec]
    have hDet : B.det * A.det = 1 := by rw [← Matrix.det_mul, hBA, Matrix.det_one]
    have hInv : A⁻¹ = B := Matrix.inv_eq_left_inv hBA
    have hAct := matrix_action_transport e A ha (by simpa [hInv] using hb) G
    refine ⟨A, IsUnit.of_mul_eq_one B.det (by simpa [mul_comm] using hDet), ?_, ?_⟩
    · simpa only [← ha] using hGrid
    · exact matrixLatticeActions_injective (hAct.symm.trans hActions)
  · rintro ⟨A, hA, hGrid, hConj⟩
    let e := Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 3)) A hA
    have ha (x : V3) : e x = A *ᵥ x := by
      change (Matrix.toLin (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) A) x = A *ᵥ x
      rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
      rfl
    have hb (x : V3) : e.symm x = A⁻¹ *ᵥ x := by
      apply e.injective
      rw [e.apply_symm_apply, ha, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
    refine ⟨e, ?_, (matrix_action_transport e A ha hb G).trans (congrArg matrixLatticeActions hConj)⟩
    simpa only [ha] using hGrid

private lemma integer_map_into_grid (A : M3)
    (h : ∀ x ∈ conventionalIntegerGrid, A *ᵥ x ∈ conventionalIntegerGrid) :
    ∃ M : Z3, cpgCast M = A := by
  have hCol (j : Fin 3) : ∃ z : Fin 3 → ℤ, A *ᵥ Pi.single j 1 = fun i => (z i : ℝ) := by
    apply h
    refine ⟨Pi.single j 1, ?_⟩
    funext i
    by_cases hi : i = j <;> simp [hi]
  choose z hz using hCol
  refine ⟨Matrix.of (fun i j => z j i), ?_⟩
  ext i j
  have hi := congrFun (hz j) i
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hi
  exact hi.symm

private lemma cast_grid_point (M : Z3) (n : Fin 3 → ℤ) :
    cpgCast M *ᵥ (fun i => (n i : ℝ)) = fun i => ((M *ᵥ n) i : ℝ) := by
  funext i
  exact (RingHom.map_mulVec (Int.castRingHom ℝ) M n i).symm

/-- A nonsingular real matrix preserves the integer grid exactly when it is the cast
of a unimodular integer matrix. -/
theorem matrix_integer_grid_equiv_iff (A : M3) (hA : IsUnit A.det) :
    (fun x : V3 => A *ᵥ x) '' conventionalIntegerGrid = conventionalIntegerGrid ↔
      ∃ M : Z3, IsUnit M.det ∧ cpgCast M = A := by
  constructor
  · intro hGrid
    obtain ⟨M, hM⟩ := integer_map_into_grid A (by
      intro x hx
      rw [← hGrid]
      exact ⟨x, hx, rfl⟩)
    obtain ⟨N, hN⟩ := integer_map_into_grid A⁻¹ (by
      intro x hx
      rw [← hGrid] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
      exact hy)
    have hNM : N * M = 1 := by
      apply cpgCast_injective
      rw [map_mul, hM, hN, Matrix.nonsing_inv_mul A hA, map_one]
    have hDet : N.det * M.det = 1 := by rw [← Matrix.det_mul, hNM, Matrix.det_one]
    exact ⟨M, IsUnit.of_mul_eq_one N.det (by simpa [mul_comm] using hDet), hM⟩
  · rintro ⟨M, hM, rfl⟩
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨M *ᵥ n, cast_grid_point M n⟩
    · rintro ⟨n, rfl⟩
      let z := M⁻¹ *ᵥ n
      refine ⟨fun i => (z i : ℝ), ⟨z, rfl⟩, ?_⟩
      change cpgCast M *ᵥ (fun i => (z i : ℝ)) = fun i => (n i : ℝ)
      rw [cast_grid_point, show M *ᵥ z = n by
        dsimp [z]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]]

private lemma primitive_frame_grid (b : Basis3) :
    b.equivFun.symm '' conventionalIntegerGrid = (Submodule.span ℤ (Set.range b) : Set E3) := by
  ext x
  rw [Set.mem_image]
  change (∃ v ∈ conventionalIntegerGrid, b.equivFun.symm v = x) ↔ x ∈ Submodule.span ℤ (Set.range b)
  rw [b.mem_span_iff_repr_mem ℤ]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩ i
    refine ⟨z i, ?_⟩
    exact congrFun (b.equivFun.apply_symm_apply fun j => (z j : ℝ)).symm i
  · intro h
    choose z hz using h
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    apply b.equivFun.injective
    rw [b.equivFun.apply_symm_apply]
    exact funext hz

private lemma primitive_basis_matrix_apply (b : Basis3)
    (f : LatticeIsometry (Submodule.span ℤ (Set.range b))) (u : V3) :
    LinearMap.toMatrix b b f.val.toLinearMap *ᵥ u = b.equivFun (f.val (b.equivFun.symm u)) := by
  have h := LinearMap.toMatrix_mulVec_repr b b f.val.toLinearMap (b.equivFun.symm u)
  change LinearMap.toMatrix b b f.val.toLinearMap *ᵥ u =
    b.equivFun (f.val.toLinearMap (b.equivFun.symm u))
  simpa only [← Module.Basis.equivFun_apply, b.equivFun.apply_symm_apply] using h

private lemma primitive_frame_actions (b : Basis3) :
    conjugatedLatticeAction b.equivFun.symm '' matrixLatticeActions (primitiveBasisHolohedry b) =
      actualLatticeActions (Submodule.span ℤ (Set.range b)) := by
  let L := Submodule.span ℤ (Set.range b)
  let F := b.equivFun.symm
  let M (f : LatticeIsometry L) := LinearMap.toMatrix b b f.val.toLinearMap
  have hM (f : LatticeIsometry L) (u : V3) :
      M f *ᵥ u = F.symm (f.val (F u)) := primitive_basis_matrix_apply b f u
  have he (f : LatticeIsometry L) :
      conjugatedLatticeAction F (fun x : V3 => M f *ᵥ x) = (f.val : E3 → E3) := by
    funext x
    change F (M f *ᵥ F.symm x) = f.val x
    simp only [hM, F.apply_symm_apply]
  ext q
  constructor
  · rintro ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, rfl⟩
    exact ⟨f, (he f).symm⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fun x : V3 => M f *ᵥ x, ⟨M f, ⟨f, rfl⟩, rfl⟩, he f⟩

/-- Physical arithmetic equivalence in actual rank-three lattices is precisely
conjugacy of their full primitive-basis holohedries by a unimodular integer matrix. -/
theorem actual_lattice_arithmetic_equiv_integral_iff (b c : Basis3) :
    ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) ↔
      ∃ M : Z3, IsUnit M.det ∧
        (fun R : M3 => cpgCast M * R * (cpgCast M)⁻¹) '' primitiveBasisHolohedry b =
          primitiveBasisHolohedry c := by
  rw [actual_lattice_arithmetic_equiv_in_frames _ _ b.equivFun.symm c.equivFun.symm
    conventionalIntegerGrid conventionalIntegerGrid _ _
    (primitive_frame_grid b) (primitive_frame_grid c) (primitive_frame_actions b) (primitive_frame_actions c),
    linear_lattice_arithmetic_equiv_matrix_iff]
  constructor
  · rintro ⟨A, hA, hGrid, hConj⟩
    obtain ⟨M, hM, rfl⟩ := (matrix_integer_grid_equiv_iff A hA).mp hGrid
    exact ⟨M, hM, hConj⟩
  · rintro ⟨M, hM, hConj⟩
    have hA : IsUnit (cpgCast M).det := by
      rw [show (cpgCast M).det = (M.det : ℝ) by exact (RingHom.map_det (Int.castRingHom ℝ) M).symm]
      exact hM.map (Int.castRingHom ℝ)
    exact ⟨cpgCast M, hA, (matrix_integer_grid_equiv_iff _ hA).mpr ⟨M, hM, rfl⟩, hConj⟩

/-- The full primitive-basis matrix representation is exactly the cast of
the integral Gram stabilizer. -/
theorem primitive_basis_holohedry_eq_integral_gram (b : Basis3)
    (G : M3) (hG : IsUnit G.det) (hGram : RealBasisHasGram b G) :
    primitiveBasisHolohedry b =
      cpgCast '' {M : Z3 | (cpgCast M)ᵀ * G * cpgCast M = G} := by
  let L := Submodule.span ℤ (Set.range b)
  let F := b.equivFun.symm
  let T : Set Z3 := {M | (cpgCast M)ᵀ * G * cpgCast M = G}
  have hFrame : F '' conventionalIntegerGrid = (L : Set E3) := primitive_frame_grid b
  have : Finite (LatticeIsometry L) := Nat.finite_of_card_ne_zero (by
    intro hz
    have h := card_latticeIsometry_mem b
    change Nat.card (LatticeIsometry L) ∈ _ at h
    rw [hz] at h
    norm_num at h)
  obtain ⟨e⟩ := integral_gram_stabilizer_equiv_lattice b G hG hGram
  have : Finite T := Finite.of_injective (show T → LatticeIsometry L from e) e.injective
  have hInto : primitiveBasisHolohedry b ⊆ cpgCast '' T := by
    rintro _ ⟨f, rfl⟩
    let A := LinearMap.toMatrix b b f.val.toLinearMap
    have hAct (x : V3) : A *ᵥ x = F.symm (f.val (F x)) := primitive_basis_matrix_apply b f x
    obtain ⟨M, hM⟩ := integer_map_into_grid A (by
      intro x hx
      have hFx : F x ∈ L := by
        change F x ∈ (L : Set E3)
        rw [← hFrame]
        exact ⟨x, hx, rfl⟩
      have hF' : f.val (F x) ∈ (L : Set E3) := f.property.1 _ hFx
      rw [← hFrame] at hF'
      obtain ⟨y, hy, he⟩ := hF'
      have hEq : y = A *ᵥ x := F.injective (he.trans (by rw [hAct, F.apply_symm_apply]))
      exact hEq ▸ hy)
    have hGramA (v w : V3) : w ⬝ᵥ ((Aᵀ * G * A) *ᵥ v) = w ⬝ᵥ (G *ᵥ v) := by
      have hGa (x y : V3) : ⟪F x, F y⟫ = y ⬝ᵥ (G *ᵥ x) := hGram x y
      calc
        _ = (G *ᵥ (A *ᵥ v)) ⬝ᵥ (A *ᵥ w) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          exact Matrix.dotProduct_transpose_mulVec A w _
        _ = ⟪F (A *ᵥ v), F (A *ᵥ w)⟫ := by
          rw [hGa]
          exact dotProduct_comm _ _
        _ = ⟪F v, F w⟫ := by simp only [hAct, F.apply_symm_apply, f.val.inner_map_map]
        _ = _ := hGa v w
    have hPres : M ∈ T := by
      change (cpgCast M)ᵀ * G * cpgCast M = G
      rw [hM]
      apply Matrix.mulVec_injective
      funext v
      funext i
      simpa only [single_dotProduct, one_mul] using hGramA v (Pi.single i 1)
    exact ⟨M, hPres, hM⟩
  have hFiniteT : (cpgCast '' T).Finite := (Set.toFinite T).image _
  have hCardT : (cpgCast '' T).ncard = Nat.card (LatticeIsometry L) := by
    rw [Set.ncard_image_of_injective T cpgCast_injective, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e
  have hCardP : (primitiveBasisHolohedry b).ncard = Nat.card (LatticeIsometry L) := by
    refine Set.ncard_range_of_injective ?_
    intro f g h
    apply Subtype.ext
    apply LinearIsometry.toLinearMap_injective
    exact (LinearMap.toMatrix b b).injective h
  change primitiveBasisHolohedry b = cpgCast '' T
  exact Set.eq_of_subset_of_ncard_le hInto (by rw [hCardT, hCardP]) hFiniteT

/-- Primitive hexagonal bases with any positive basal and axial squared lengths give the
same arithmetic type. Their verified exact integral Gram tables are identical. -/
theorem primitive_hexagonal_gram_models_same_arithmetic_type (b c : Basis3)
    (A C D E : ℝ) (hA : 0 < A) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E)
    (hb : RealBasisHasGram b (primitiveHexagonalGram A C))
    (hc : RealBasisHasGram c (primitiveHexagonalGram D E)) :
    ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) := by
  have hDet (a c : ℝ) (ha : 0 < a) (hc : 0 < c) : IsUnit (primitiveHexagonalGram a c).det := by
    apply isUnit_iff_ne_zero.mpr
    have he : (primitiveHexagonalGram a c).det = 6 * a ^ 2 * c := by
      norm_num [primitiveHexagonalGram, Matrix.det_fin_three]
      ring
    rw [he]
    positivity
  have hB := primitive_basis_holohedry_eq_integral_gram b _ (hDet A C hA hC) hb
  have hC' := primitive_basis_holohedry_eq_integral_gram c _ (hDet D E hD hE) hc
  have hSet : ({M : Z3 | (cpgCast M)ᵀ * primitiveHexagonalGram A C * cpgCast M =
      primitiveHexagonalGram A C} : Set Z3) =
      {M : Z3 | (cpgCast M)ᵀ * primitiveHexagonalGram D E * cpgCast M =
      primitiveHexagonalGram D E} := by
    ext M
    exact (primitive_hexagonal_gram_stabilizer A C hA hC M).trans
      (primitive_hexagonal_gram_stabilizer D E hD hE M).symm
  apply (actual_lattice_arithmetic_equiv_integral_iff b c).mpr
  refine ⟨1, isUnit_one, ?_⟩
  have hId (R : M3) : cpgCast (1 : Z3) * R * (cpgCast (1 : Z3))⁻¹ = R := by simp
  rw [show (fun R : M3 => cpgCast (1 : Z3) * R * (cpgCast (1 : Z3))⁻¹) = id from funext hId,
    Set.image_id, hB, hC', hSet]

end Coelestis.SolidState
