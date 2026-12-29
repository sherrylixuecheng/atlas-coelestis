import Coelestis.SolidState.CubicHolohedryConventionalCell
import Coelestis.SolidState.TetragonalConventionalNormalizationAssembly

/-!
# Primitive or body-centred tetragonal cell from an order-16 holohedry (SS-11)

Among the crystallographic point-group representatives, order 16 selects
`4/mmm`. Its basal quarter-turn gives the discrete lattice a primitive
square basal subgroup. In this square and along the perpendicular primitive
axis the doubled projection argument and centring quotient leave P or I.

Catalogue bibliography: `bravais1850systemes` for the Bravais types and
Hahn, *International Tables for Crystallography*, Vol. A
(`hahn2006international`) for the crystallographic point-group conventions.
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "cartesianBasis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

private lemma order16_tetragonal_table_frame (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 16) :
    CpgConj (latticeIsometryCartesianSet (Submodule.span ℤ (Set.range b))) (cpgRealSet 14) := by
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
    Nat.finite_of_card_ne_zero (by change Nat.card (LatticeIsometry L) = 16 at hCard; omega)
  have hOrder : G.ncard = 16 := by
    change (Set.range matrixOf).ncard = 16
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
  have hKOrder : (cpgRealSet k).ncard = 16 := by
    rw [hTable, Set.ncard_image_of_injective _ hConjInj, hOrder]
  have hTableOrder : cpgOrder k = 16 := by
    simpa only [cpgRealSet, Set.ncard_coe_finset, cpgRealFinset_card] using hKOrder
  have hUnique : ∀ j : Fin 32, cpgOrder j = 16 → j = 14 := by decide +kernel
  have hk := hUnique k hTableOrder
  subst k
  exact ⟨P, hP, hTable⟩

private def squareTripleVector : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv p := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' t p := by funext i; fin_cases i <;> rfl

private lemma squareTripleVector_apply (p : ℝ × ℝ × ℝ) :
    squareTripleVector p = ![p.1, p.2.1, p.2.2] := rfl

private def squareQuarterTurn : Z3 := !![0,-1,0; 1,0,0; 0,0,1]

/-- A rank-three lattice with 16 isometries has a square basal conventional pair, a positive
perpendicular axial period, and exactly the points of a primitive or body-centred cell. -/
theorem tetragonal_conventional_cell_of_order16 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 16) :
    ∃ (p q w : E3) (S : Set OrthoParity),
      0 < ⟪p, p⟫ ∧ ⟪q, q⟫ = ⟪p, p⟫ ∧ ⟪p, q⟫ = 0 ∧
      0 < ⟪w, w⟫ ∧ ⟪p, w⟫ = 0 ∧ ⟪q, w⟫ = 0 ∧ (S = orthoP ∨ S = orthoI) ∧
      ∀ x : E3, x ∈ Submodule.span ℤ (Set.range b) ↔
        ∃ (i j k : ℤ) (r : OrthoParity), r ∈ S ∧
          x = ((i : ℝ) + orthoHalf r.1) • p + ((j : ℝ) + orthoHalf r.2.1) • q +
            ((k : ℝ) + orthoHalf r.2.2) • w := by
  let o := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := Submodule.span ℤ (Set.range b)
  obtain ⟨P, hP, hTable⟩ := order16_tetragonal_table_frame b hCard
  let B : M3 := 1
  have hB : IsUnit B.det := by simp [B]
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP
  let f : (ℝ × ℝ × ℝ) →ₗ[ℝ] E3 := o.equivFun.symm.toLinearMap.comp
    (Pᵀ.mulVecLin.comp (B.mulVecLin.comp squareTripleVector.toLinearMap))
  let decode : E3 →ₗ[ℝ] (ℝ × ℝ × ℝ) := squareTripleVector.symm.toLinearMap.comp
    (B⁻¹.mulVecLin.comp (P.mulVecLin.comp o.equivFun.toLinearMap))
  let N := L.toAddSubgroup.comap f.toAddMonoidHom
  have hf (p : ℝ × ℝ × ℝ) : o.equivFun (f p) = Pᵀ *ᵥ (B *ᵥ squareTripleVector p) :=
    o.equivFun.apply_symm_apply _
  have hEncode (p : ℝ × ℝ × ℝ) : decode (f p) = p := by
    change squareTripleVector.symm (B⁻¹ *ᵥ (P *ᵥ o.equivFun (f p))) = p
    rw [hf, Matrix.mulVec_mulVec _ P Pᵀ, hPPt, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec,
      squareTripleVector.symm_apply_apply]
  have hDecode (x : E3) : f (decode x) = x := by
    apply o.equivFun.injective
    rw [hf]
    change Pᵀ *ᵥ (B *ᵥ squareTripleVector (squareTripleVector.symm (B⁻¹ *ᵥ (P *ᵥ o.equivFun x)))) = _
    rw [squareTripleVector.apply_symm_apply, Matrix.mulVec_mulVec _ B B⁻¹,
      Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec, Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
  have hfInj : Function.Injective f := Function.LeftInverse.injective hEncode
  have hfSurj : Function.Surjective f := Function.RightInverse.surjective hDecode
  haveI : DiscreteTopology (L : Set E3) :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  haveI : DiscreteTopology N := DiscreteTopology.preimage_of_continuous_injective
    (L : Set E3) f.continuous_of_finiteDimensional hfInj
  let A := cpgCast squareQuarterTurn
  let Q := cpgEmbed false squareQuarterTurn
  have hQ : Q ∈ cpgRealSet 14 := by
    classical
    change Q ∈ cpgRealFinset 14
    rw [cpgRealFinset, Finset.mem_image]
    refine ⟨squareQuarterTurn, List.mem_toFinset.mpr (by decide +kernel), ?_⟩
    rfl
  have hRotate (x y z : ℝ) (hp : (x, y, z) ∈ N) : (-y, x, z) ∈ N := by
    rw [hTable] at hQ
    obtain ⟨_, ⟨g, rfl⟩, hLift⟩ := hQ
    let M := LinearMap.toMatrix o o g.val.toLinearMap
    change P * M * Pᵀ = Q at hLift
    have hComm : Pᵀ * Q = M * Pᵀ := by
      rw [← hLift, ← Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc Pᵀ, hPtP, Matrix.one_mul]
    have hQB : Q * B = B * A := by
      change B * A * B⁻¹ * B = B * A
      rw [Matrix.mul_assoc (B * A), Matrix.nonsing_inv_mul B hB, Matrix.mul_one]
    have hCoords : A *ᵥ squareTripleVector (x, y, z) = squareTripleVector (-y, x, z) := by
      funext i
      fin_cases i <;> norm_num [A, squareQuarterTurn, squareTripleVector_apply, cpgCast_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
    have hInner : B *ᵥ (A *ᵥ squareTripleVector (x, y, z)) =
        Q *ᵥ (B *ᵥ squareTripleVector (x, y, z)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQB]
    have he : f (-y, x, z) = g.val (f (x, y, z)) := by
      apply o.equivFun.injective
      rw [hf, ← hCoords, hInner, Matrix.mulVec_mulVec, hComm, ← Matrix.mulVec_mulVec, ← hf]
      simpa only [M, Module.Basis.equivFun_apply, LinearIsometry.coe_toLinearMap] using
        LinearMap.toMatrix_mulVec_repr o o g.val.toLinearMap (f (x, y, z))
    change f (-y, x, z) ∈ L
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
  have hPure (x y z : ℝ) (hp : (x, y, z) ∈ N) : (2 * x, 2 * y, 0) ∈ N ∧ (0, 0, 2 * z) ∈ N := by
    have hr : (-x, -y, z) ∈ N := by simpa using hRotate (-y) x z (hRotate x y z hp)
    have he : (x, y, z) - (-x, -y, z) = (2 * x, 2 * y, 0) :=
      Prod.ext (by change x - -x = 2 * x; ring)
        (Prod.ext (by change y - -y = 2 * y; ring) (sub_self z))
    exact ⟨he ▸ N.sub_mem hp hr,
      by simpa only [Prod.mk_add_mk, add_neg_cancel, ← two_mul] using N.add_mem hp hr⟩
  have hBasal : ∃ x y : ℝ, (x, y, 0) ∈ N ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0 := by
    obtain ⟨⟨x, y, z⟩, hp, hx⟩ := hWitness (LinearMap.fst ℝ ℝ (ℝ × ℝ)) (1, 0, 0) one_ne_zero
    refine ⟨2 * x, 2 * y, (hPure x y z hp).1, ?_⟩
    intro he
    have hx' : 2 * x = 0 := congrArg Prod.fst he
    change x ≠ 0 at hx
    exact hx (by linarith only [hx'])
  have hAxial : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0 := by
    obtain ⟨⟨x, y, z⟩, hp, hz⟩ := hWitness
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 0, 1) one_ne_zero
    exact ⟨2 * z, (hPure x y z hp).2, mul_ne_zero two_ne_zero hz⟩
  obtain ⟨u, v, c, S, hPos, hc, hS, hGrid⟩ := tetragonal_quarter_turn_conventional_cell N hBasal hAxial hRotate
  have hMetric (p q : ℝ × ℝ × ℝ) : ⟪f p, f q⟫ =
      p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2 := by
    change o.equivFun (f q) ⬝ᵥ o.equivFun (f p) = _
    rw [hf, hf, ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, hPPt, Matrix.one_mulVec]
    simp [B, squareTripleVector_apply, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three]
  let p := f (u, v, 0)
  let q := f (-v, u, 0)
  let w := f (0, 0, c)
  have hLength : ⟪p, p⟫ = u ^ 2 + v ^ 2 := by
    dsimp only [p]; rw [hMetric]; dsimp; ring
  have hComb (a b d : ℝ) : a • p + b • q + d • w =
      f (a * u - b * v, a * v + b * u, c * d) := by
    calc
      _ = f (a • (u, v, 0) + b • (-v, u, 0) + d • (0, 0, c)) := by
        simp only [map_add, map_smul, p, q, w]
      _ = _ := by
        congr 1
        apply Prod.ext
        · change a * u + b * -v + d * 0 = _
          ring
        · apply Prod.ext
          · change a * v + b * u + d * 0 = _
            ring
          · change a * 0 + b * 0 + d * c = _
            ring
  refine ⟨p, q, w, S, (by rwa [hLength]), ?_, ?_, ?_, ?_, ?_, hS, ?_⟩
  · rw [hLength]; dsimp only [q]; rw [hMetric]; dsimp; ring
  · dsimp only [p, q]; rw [hMetric]; dsimp; ring
  · dsimp only [w]; rw [hMetric]; dsimp; positivity
  · dsimp only [p, w]; rw [hMetric]; dsimp; ring
  · dsimp only [q, w]; rw [hMetric]; dsimp; ring
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨r, s, t⟩, rfl⟩ := hfSurj x
      have hp : (r, s, t) ∈ N := hx
      obtain ⟨i, j, k, m, hm, hi, hj, hk⟩ := (hGrid r s t).mp hp
      exact ⟨i, j, k, m, hm, by rw [hComb, ← hi, ← hj, ← hk]⟩
    · rintro ⟨i, j, k, m, hm, rfl⟩
      rw [hComb]
      exact (hGrid _ _ _).mpr ⟨i, j, k, m, hm, rfl, rfl, rfl⟩

end Coelestis.SolidState
