import Coelestis.SolidState.IntegralArithmeticConjugacyAssembly
import Coelestis.SolidState.RhombohedralConventionalCellAssembly
import Coelestis.SolidState.CenteredCubicHolohedry

/-!
# Actual rhombohedral same-type arithmetic equivalence (SS-11)

The two oriented R-centred hexagonal presentations give primitive three-axis
rhombohedral bases by the existing integer reindexing. The corresponding
Gram has equal diagonal and equal off-diagonal entries. Its three cubic
enhancement ratios would give forty-eight isometries, so a genuine
order-twelve lattice avoids them. The full integral Gram table is then
independent of both metric parameters, proving same-type arithmetic
equivalence for any two actual order-twelve lattices.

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
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

private def orientHexAxial (s : ℤ) (p : HexTriple) : HexTriple :=
  (p.1, p.2.1, s * p.2.2)

private lemma rhombo_oriented_range (s : ℤ) (hs : s = 1 ∨ s = -1) :
    hexCentered s = Set.range (fun n => orientHexAxial s (rhombohedralHexReindex n)) := by
  have hInvol (z : ℤ) : s * (s * z) = z := by rcases hs with rfl | rfl <;> simp
  ext p
  rcases p with ⟨x,y,z⟩
  constructor
  · intro h
    have he : (x, y, s * z) ∈ hexCentered 1 := by simpa [hexCentered] using h
    rw [hex_centered_basis] at he
    obtain ⟨n, hn⟩ := he
    refine ⟨n, ?_⟩
    change orientHexAxial s (rhombohedralHexReindex n) = (x, y, z)
    rw [hn]
    simp [orientHexAxial, hInvol]
  · rintro ⟨n, hn⟩
    change orientHexAxial s (rhombohedralHexReindex n) = (x, y, z) at hn
    rw [← hn]
    have he : rhombohedralHexReindex n ∈ hexCentered 1 := by rw [hex_centered_basis]; exact ⟨n, rfl⟩
    simpa [hexCentered, orientHexAxial, hInvol] using he

private def rhoPrimitiveReindexMatrix : M3 := !![2,-1,-1; 1,1,-2; 1,1,1]

private def tripleToVec (p : HexTriple) : V3 := ![(p.1 : ℝ), p.2.1, p.2.2]

private noncomputable def orientedTripleMatrix (u v c : ℝ) (s : ℤ) : M3 :=
  !![u / 3, -v / 3, 0; v / 3, (u - v) / 3, 0; 0, 0, c * (s : ℝ) / 3]

private lemma rhombo_real_primitive_basis (b : Basis3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 12) :
    ∃ (d : Basis3) (A B : ℝ), 0 < A - B ∧ 0 < A + 2 * B ∧
      RealBasisHasGram d (primitiveRhombohedralGram A B) ∧
      Submodule.span ℤ (Set.range d) = Submodule.span ℤ (Set.range b) := by
  obtain ⟨P, u, v, c, s, hP, hUV, hc, hs, hGrid⟩ := rhombohedral_conventional_cell_of_order12 b hCard
  let U := (u ^ 2 - u * v + v ^ 2) / 9
  let W := c ^ 2 / 9
  let A := 3 * U + W
  let B := W - (3 / 2) * U
  let D := orientedTripleMatrix u v c s
  let J := rhoPrimitiveReindexMatrix
  let X := Pᵀ * cpgHexBasis * D * J
  have hU : 0 < U := div_pos hUV (by norm_num)
  have hW : 0 < W := by dsimp [W]; positivity
  have hPPt := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP
  have hPtP := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP
  have hDetP : IsUnit (Pᵀ).det := IsUnit.of_mul_eq_one P.det (by
    rw [← Matrix.det_mul, hPtP, Matrix.det_one])
  have hDetD : IsUnit D.det := by
    apply isUnit_iff_ne_zero.mpr
    have hd : D.det = (s : ℝ) * c * (u ^ 2 - u * v + v ^ 2) / 27 := by
      norm_num [D, orientedTripleMatrix, Matrix.det_fin_three]
      ring
    have hs0 : (s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    rw [hd]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hs0 hc.ne') hUV.ne') (by norm_num)
  have hDetJ : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    norm_num [J, rhoPrimitiveReindexMatrix, Matrix.det_fin_three]
  have hDetB : IsUnit cpgHexBasis.det := cpgBasis_isUnit_det true
  have hDet : IsUnit X.det := by
    simp only [X, Matrix.det_mul]
    exact ((hDetP.mul hDetB).mul hDetD).mul hDetJ
  have hHex : cpgHexBasisᵀ * cpgHexBasis = (1 / 2 : ℝ) • cpgCast (cpgGramZ true) :=
    cpgBasis_gram true
  have hMetricD : Dᵀ * (cpgHexBasisᵀ * cpgHexBasis) * D =
      !![U, -U / 2, 0; -U / 2, U, 0; 0, 0, W] := by
    rw [hHex]
    rcases hs with rfl | rfl <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [D, U, W, orientedTripleMatrix, cpgGramZ, cpgCast_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;> ring
  have hGramX : Xᵀ * X = primitiveRhombohedralGram A B := by
    have hProd : Xᵀ * X = Jᵀ * (Dᵀ * (cpgHexBasisᵀ * cpgHexBasis) * D) * J := by
      calc
        _ = Jᵀ * Dᵀ * cpgHexBasisᵀ * (P * Pᵀ) * cpgHexBasis * D * J := by
          simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose]
          noncomm_ring
        _ = _ := by rw [hPPt, Matrix.mul_one]; noncomm_ring
    rw [hProd, hMetricD]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, rhoPrimitiveReindexMatrix, A, B, primitiveRhombohedralGram, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_three] <;> ring
  let F := (Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 3)) X hDet).trans (cartesian).equivFun.symm
  have hF (x : V3) : F x = (cartesian).equivFun.symm (X *ᵥ x) := by
    change (cartesian).equivFun.symm
      ((Matrix.toLin (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) X) x) = _
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
    rfl
  let d := Module.Basis.ofEquivFun F.symm
  have hd : d.equivFun.symm = F := by simp [d]
  have hFrame (p : HexTriple) : F (tripleToVec p) =
      rhombohedralHexFramePoint P (trigonalTripleCoordinates u v c
        (orientHexAxial s (rhombohedralHexReindex p))) := by
    rw [hF]
    change (cartesian).equivFun.symm (X *ᵥ tripleToVec p) =
      (cartesian).equivFun.symm (Pᵀ *ᵥ (cpgHexBasis *ᵥ ![
        (trigonalTripleCoordinates u v c (orientHexAxial s (rhombohedralHexReindex p))).1,
        (trigonalTripleCoordinates u v c (orientHexAxial s (rhombohedralHexReindex p))).2.1,
        (trigonalTripleCoordinates u v c (orientHexAxial s (rhombohedralHexReindex p))).2.2]))
    apply congrArg (cartesian).equivFun.symm
    simp only [X, ← Matrix.mulVec_mulVec]
    apply congrArg (fun z => Pᵀ *ᵥ (cpgHexBasis *ᵥ z))
    rcases p with ⟨i, j, k⟩
    funext l
    fin_cases l <;>
      norm_num [D, J, orientedTripleMatrix, rhoPrimitiveReindexMatrix, rhombohedralHexFramePoint,
        trigonalTripleCoordinates, orientHexAxial, rhombohedralHexReindex, tripleToVec,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> push_cast <;> ring
  refine ⟨d, A, B, by dsimp [A,B]; linarith, by dsimp [A,B]; linarith, ?_, ?_⟩
  · intro x y
    rw [hd, hF, hF]
    have hCartesian : (cartesian).equivFun = WithLp.linearEquiv 2 ℝ V3 := by
      rw [OrthonormalBasis.coe_toBasis_repr]
      apply LinearEquiv.ext
      intro x
      funext i
      rfl
    rw [hCartesian]
    have hDot (x y : V3) : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = y ⬝ᵥ x := by
      simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
    change ⟪WithLp.toLp 2 (X *ᵥ x), WithLp.toLp 2 (X *ᵥ y)⟫ =
      y ⬝ᵥ (primitiveRhombohedralGram A B *ᵥ x)
    rw [hDot, dotProduct_comm (X *ᵥ y) (X *ᵥ x), ← Matrix.dotProduct_transpose_mulVec,
      Matrix.mulVec_mulVec, hGramX]
  · apply SetLike.coe_injective
    rw [hGrid, rhombo_oriented_range s hs]
    ext x
    change x ∈ Submodule.span ℤ (Set.range d) ↔ _
    rw [d.mem_span_iff_repr_mem ℤ]
    constructor
    · intro h
      choose n hn using h
      let p : HexTriple := (n 0, n 1, n 2)
      have hVec : tripleToVec p = fun i => (n i : ℝ) := by
        funext i
        fin_cases i <;> rfl
      have hp : F (tripleToVec p) = x := by
        rw [← hd]
        apply d.equivFun.injective
        rw [d.equivFun.apply_symm_apply, hVec]
        exact funext hn
      exact ⟨_, ⟨p, rfl⟩, (hFrame p).symm.trans hp⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩ i
      change d.repr (rhombohedralHexFramePoint P
          (trigonalTripleCoordinates u v c (orientHexAxial s (rhombohedralHexReindex p)))) i ∈
        Set.range (algebraMap ℤ ℝ)
      rw [← hFrame p, ← hd, ← Module.Basis.equivFun_apply, d.equivFun.apply_symm_apply]
      fin_cases i
      · exact ⟨p.1, rfl⟩
      · exact ⟨p.2.1, rfl⟩
      · exact ⟨p.2.2, rfl⟩

private lemma rhombohedral_not_cubic (b : Basis3) (A B : ℝ)
    (hGram : RealBasisHasGram b (primitiveRhombohedralGram A B))
    (hU : 0 < A - B) (hW : 0 < A + 2 * B)
    (hOrder : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 12) :
    A + 3 * B ≠ 0 ∧ B ≠ 0 ∧ A ≠ 2 * B := by
  have hA : 0 < A := by linarith
  have hPos := (primitive_rhombohedral_gram_posDef A B).mpr ⟨hU, hW⟩
  obtain ⟨e⟩ := integral_gram_stabilizer_equiv_lattice b _
    ((Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit) hGram
  have hNo48 : Nat.card (IntegralGramStabilizer (primitiveRhombohedralGram A B)) ≠ 48 := by
    intro h
    have h' := (Nat.card_congr e).symm.trans h
    rw [hOrder] at h'
    norm_num at h'
  refine ⟨fun hb => hNo48 ?_, fun hp => hNo48 ?_, fun hf => hNo48 ?_⟩
  · have hB : B = -(A / 3) := by linarith
    rw [hB]
    exact centered_cubic_gram_stabilizer_card false A hA
  · have he : primitiveRhombohedralGram A B = A • (1 : M3) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [primitiveRhombohedralGram, Matrix.one_apply, hp]
    rw [he]
    exact primitive_cubic_gram_stabilizer_card A hA
  · have hB : B = A / 2 := by linarith
    rw [hB]
    exact centered_cubic_gram_stabilizer_card true A hA

/-- Any two actual rank-three lattices with twelve isometries have the same
R-centred rhombohedral arithmetic type. -/
theorem rhombohedral_same_arithmetic_type (b c : Basis3)
    (hb : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 12)
    (hc : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range c))) = 12) :
    ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) := by
  obtain ⟨d, A, B, hU, hW, hD, hd⟩ := rhombo_real_primitive_basis b hb
  obtain ⟨e, C, D, hU', hW', hE, he⟩ := rhombo_real_primitive_basis c hc
  have hO : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range d))) = 12 := by rw [hd]; exact hb
  have hO' : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range e))) = 12 := by rw [he]; exact hc
  obtain ⟨hBCC, hSC, hFCC⟩ := rhombohedral_not_cubic d A B hD hU hW hO
  obtain ⟨hBCC', hSC', hFCC'⟩ := rhombohedral_not_cubic e C D hE hU' hW' hO'
  have hDet (a b : ℝ) (hu : 0 < a - b) (hw : 0 < a + 2 * b) :
      IsUnit (primitiveRhombohedralGram a b).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((primitive_rhombohedral_gram_posDef a b).mpr ⟨hu, hw⟩).isUnit
  have hMatD := primitive_basis_holohedry_eq_integral_gram d _ (hDet A B hU hW) hD
  have hMatE := primitive_basis_holohedry_eq_integral_gram e _ (hDet C D hU' hW') hE
  have hSets : ({M : Z3 | (cpgCast M)ᵀ * primitiveRhombohedralGram A B * cpgCast M =
      primitiveRhombohedralGram A B} : Set Z3) =
      {M : Z3 | (cpgCast M)ᵀ * primitiveRhombohedralGram C D * cpgCast M =
      primitiveRhombohedralGram C D} := by
    ext M
    exact (primitive_rhombohedral_gram_stabilizer A B hU hW hBCC hSC hFCC M).trans
      (primitive_rhombohedral_gram_stabilizer C D hU' hW' hBCC' hSC' hFCC' M).symm
  rw [← hd, ← he]
  apply (actual_lattice_arithmetic_equiv_integral_iff d e).mpr
  refine ⟨1, isUnit_one, ?_⟩
  have hId (R : M3) : cpgCast (1 : Z3) * R * (cpgCast (1 : Z3))⁻¹ = R := by simp
  rw [show (fun R : M3 => cpgCast (1 : Z3) * R * (cpgCast (1 : Z3))⁻¹) = id from funext hId,
    Set.image_id, hMatD, hMatE, hSets]

end Coelestis.SolidState
