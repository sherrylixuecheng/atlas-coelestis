import Coelestis.SolidState.HexagonalHolohedryIdentificationAssembly
import Coelestis.SolidState.HexagonalConventionalNormalization

/-!
# Primitive hexagonal conventional cell from an order-24 lattice holohedry (SS-11)

The hexagonal point-group identification supplies a 60-degree rotation in
hexagonal coordinates. The sixfold normalization splits the lattice into its
basal and axial parts and constructs their primitive translation generators.
The resulting conventional basis has equal basal lengths, a 120-degree basal
angle, a positive perpendicular axial length, and independent integer
coordinates for every lattice point.

The Bravais-type terminology is recorded in the catalogue bibliography under
`bravais1850systemes`. The crystallographic point-group conventions use Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private def hexTripleVector : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv p := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' t p := by funext i; fin_cases i <;> rfl

private lemma hexTripleVector_apply (p : ℝ × ℝ × ℝ) :
    hexTripleVector p = ![p.1, p.2.1, p.2.2] := rfl

private def hexSixfoldMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![1,-1,0; 1,0,0; 0,0,1]

/-- An actual rank-three lattice with 24 isometries has a primitive 120-degree hexagonal
conventional basis. Its lattice points are exactly the integer combinations of the basis. -/
theorem primitive_hexagonal_conventional_cell_of_order24 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 24) :
    ∃ p q w : E3, 0 < ⟪p, p⟫ ∧ ⟪q, q⟫ = ⟪p, p⟫ ∧ ⟪p, q⟫ = -(⟪p, p⟫ / 2) ∧
      0 < ⟪w, w⟫ ∧ ⟪p, w⟫ = 0 ∧ ⟪q, w⟫ = 0 ∧
      ∀ x : E3, x ∈ Submodule.span ℤ (Set.range b) ↔ ∃ i j k : ℤ,
        x = (i : ℝ) • p + (j : ℝ) • q + (k : ℝ) • w := by
  let o := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := Submodule.span ℤ (Set.range b)
  obtain ⟨P, hP, hTable⟩ := hexagonal_holohedry_of_lattice_isometry_card b hCard
  let B := cpgHexBasis
  have hB : IsUnit B.det := cpgBasis_isUnit_det true
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP
  let f : (ℝ × ℝ × ℝ) →ₗ[ℝ] E3 := o.equivFun.symm.toLinearMap.comp
    (Pᵀ.mulVecLin.comp (B.mulVecLin.comp hexTripleVector.toLinearMap))
  let decode : E3 →ₗ[ℝ] (ℝ × ℝ × ℝ) := hexTripleVector.symm.toLinearMap.comp
    (B⁻¹.mulVecLin.comp (P.mulVecLin.comp o.equivFun.toLinearMap))
  let N := L.toAddSubgroup.comap f.toAddMonoidHom
  have hf (p : ℝ × ℝ × ℝ) : o.equivFun (f p) = Pᵀ *ᵥ (B *ᵥ hexTripleVector p) :=
    o.equivFun.apply_symm_apply _
  have hEncode (p : ℝ × ℝ × ℝ) : decode (f p) = p := by
    change hexTripleVector.symm (B⁻¹ *ᵥ (P *ᵥ o.equivFun (f p))) = p
    rw [hf, Matrix.mulVec_mulVec _ P Pᵀ, hPPt, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec,
      hexTripleVector.symm_apply_apply]
  have hDecode (x : E3) : f (decode x) = x := by
    apply o.equivFun.injective
    rw [hf]
    change Pᵀ *ᵥ (B *ᵥ hexTripleVector (hexTripleVector.symm (B⁻¹ *ᵥ (P *ᵥ o.equivFun x)))) = _
    rw [hexTripleVector.apply_symm_apply, Matrix.mulVec_mulVec _ B B⁻¹,
      Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec, Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
  have hfInj : Function.Injective f := Function.LeftInverse.injective hEncode
  have hfSurj : Function.Surjective f := Function.RightInverse.surjective hDecode
  haveI : DiscreteTopology (L : Set E3) :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  haveI : DiscreteTopology N := DiscreteTopology.preimage_of_continuous_injective
    (L : Set E3) f.continuous_of_finiteDimensional hfInj
  let A := cpgCast hexSixfoldMatrix
  let Q := cpgEmbed true hexSixfoldMatrix
  have hQ : Q ∈ cpgRealSet 26 := by
    classical
    change Q ∈ cpgRealFinset 26
    rw [cpgRealFinset, Finset.mem_image]
    refine ⟨hexSixfoldMatrix, List.mem_toFinset.mpr (by decide +kernel), ?_⟩
    rfl
  have hRotate (x y z : ℝ) (hp : (x, y, z) ∈ N) : (x - y, x, z) ∈ N := by
    rw [hTable] at hQ
    obtain ⟨_, ⟨g, rfl⟩, hLift⟩ := hQ
    let M := LinearMap.toMatrix o o g.val.toLinearMap
    change P * M * Pᵀ = Q at hLift
    have hComm : Pᵀ * Q = M * Pᵀ := by
      rw [← hLift, ← Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc Pᵀ, hPtP, Matrix.one_mul]
    have hQB : Q * B = B * A := by
      change B * A * B⁻¹ * B = B * A
      rw [Matrix.mul_assoc (B * A), Matrix.nonsing_inv_mul B hB, Matrix.mul_one]
    have hCoords : A *ᵥ hexTripleVector (x, y, z) = hexTripleVector (x - y, x, z) := by
      funext i
      fin_cases i <;> norm_num [A, hexSixfoldMatrix, hexTripleVector_apply, cpgCast_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
    have hInner : B *ᵥ (A *ᵥ hexTripleVector (x, y, z)) =
        Q *ᵥ (B *ᵥ hexTripleVector (x, y, z)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQB]
    have he : f (x - y, x, z) = g.val (f (x, y, z)) := by
      apply o.equivFun.injective
      rw [hf, ← hCoords, hInner, Matrix.mulVec_mulVec, hComm, ← Matrix.mulVec_mulVec, ← hf]
      simpa only [M, Module.Basis.equivFun_apply, LinearIsometry.coe_toLinearMap] using
        LinearMap.toMatrix_mulVec_repr o o g.val.toLinearMap (f (x, y, z))
    change f (x - y, x, z) ∈ L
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
    refine ⟨x, y, (hex_sixfold_pure_components N hRotate x y z hp).1, ?_⟩
    exact fun he => hx (congrArg Prod.fst he)
  have hAxial : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0 := by
    obtain ⟨⟨x, y, z⟩, hp, hz⟩ := hWitness
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 0, 1) one_ne_zero
    exact ⟨z, (hex_sixfold_pure_components N hRotate x y z hp).2, hz⟩
  obtain ⟨u, v, c, hPos, hc, hGrid⟩ := hex_sixfold_real_conventional_cell N hBasal hAxial hRotate
  have hGrid120 (x y z : ℝ) : (x, y, z) ∈ N ↔ ∃ i j k : ℤ,
      x = i * u - j * v ∧ y = i * v + j * (u - v) ∧ z = c * k := by
    rw [hGrid]
    constructor
    · rintro ⟨i, j, k, hx, hy, hz⟩
      refine ⟨i + j, j, k, ?_, ?_, hz⟩
      · rw [hx, Int.cast_add]; ring
      · rw [hy, Int.cast_add]; ring
    · rintro ⟨i, j, k, hx, hy, hz⟩
      refine ⟨i - j, j, k, ?_, ?_, hz⟩
      · rw [hx, Int.cast_sub]; ring
      · rw [hy, Int.cast_sub]; ring
  have hMetric (p q : ℝ × ℝ × ℝ) :
      ⟪f p, f q⟫ = p.1 * q.1 - (p.1 * q.2.1 + p.2.1 * q.1) / 2 +
        p.2.1 * q.2.1 + p.2.2 * q.2.2 := by
    change o.equivFun (f q) ⬝ᵥ o.equivFun (f p) = _
    rw [hf, hf, ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, hPPt, Matrix.one_mulVec]
    have hThree : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
    norm_num [B, cpgHexBasis, hexTripleVector_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (p.2.1 * q.2.1 / 4) * hThree
  let p := f (u, v, 0)
  let q := f (-v, u - v, 0)
  let w := f (0, 0, c)
  have hLength : ⟪p, p⟫ = u ^ 2 - u * v + v ^ 2 := by
    dsimp only [p]; rw [hMetric]; dsimp; ring
  have hComb (i j k : ℤ) : (i : ℝ) • p + (j : ℝ) • q + (k : ℝ) • w =
      f ((i : ℝ) * u - j * v, (i : ℝ) * v + j * (u - v), c * k) := by
    calc
      _ = f ((i : ℝ) • (u, v, 0) + (j : ℝ) • (-v, u - v, 0) + (k : ℝ) • (0, 0, c)) := by
        simp only [map_add, map_smul, p, q, w]
      _ = _ := by
        congr 1
        apply Prod.ext
        · change (i : ℝ) * u + (j : ℝ) * -v + (k : ℝ) * 0 = _
          ring
        · apply Prod.ext
          · change (i : ℝ) * v + (j : ℝ) * (u - v) + (k : ℝ) * 0 = _
            ring
          · change (i : ℝ) * 0 + (j : ℝ) * 0 + (k : ℝ) * c = _
            ring
  refine ⟨p, q, w, (by rwa [hLength]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLength]; dsimp only [q]; rw [hMetric]; dsimp; ring
  · rw [hLength]; dsimp only [p, q]; rw [hMetric]; dsimp; ring
  · dsimp only [w]; rw [hMetric]; dsimp; positivity
  · dsimp only [p, w]; rw [hMetric]; dsimp; ring
  · dsimp only [q, w]; rw [hMetric]; dsimp; ring
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨r, s, t⟩, rfl⟩ := hfSurj x
      have hp : (r, s, t) ∈ N := hx
      obtain ⟨i, j, k, hi, hj, hk⟩ := (hGrid120 r s t).mp hp
      exact ⟨i, j, k, by rw [hComb, ← hi, ← hj, ← hk]⟩
    · rintro ⟨i, j, k, rfl⟩
      rw [hComb]
      exact (hGrid120 _ _ _).mpr ⟨i, j, k, rfl, rfl, rfl⟩

end Coelestis.SolidState
