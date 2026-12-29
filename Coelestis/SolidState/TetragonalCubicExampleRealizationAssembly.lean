import Coelestis.SolidState.IntegralGramLatticeRealizationAssembly
import Coelestis.SolidState.CubicCenteringSimilarity
import Coelestis.SolidState.BodyTetragonalHolohedry

/-!
# Actual tetragonal and centred cubic Bravais examples (SS-11)

The conventional body- and face-centred primitive basis matrices give exact
doubled coordinate grids by integer parity. Their integer spans are carried
to real lattices whose Gram stabilizers are the verified native tables.
The same doubled body-centred grid with squared axial ratio three supplies
an actual body-centred tetragonal lattice, alongside the primitive square
tetragonal lattice. The unit diagonal metric gives the two centred cubic
lattices.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "V3" => (Fin 3 → ℝ)
local notation "I3" => (Fin 3 → ℤ)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Triple" => (ℝ × ℝ × ℝ)

/-- The conventional cubic coordinate triple, indexed by the three axes. -/
def cubicIndexedPoint (x : Triple) : V3 :=
  ![x.1, x.2.1, x.2.2]

private lemma centered_basis_inverse_twice (fcc : Bool) :
    centeredCubicBasisTwice fcc * centeredCubicBasisTwice (!fcc) = (2 : ℤ) • (1 : Z3) := by
  cases fcc <;> decide +kernel

private lemma centered_integral_range (fcc : Bool) (x : I3) :
    (∃ n : I3, centeredCubicBasisTwice fcc *ᵥ n = x) ↔
      ∀ i, ((centeredCubicBasisTwice (!fcc) *ᵥ x) i) % 2 = 0 := by
  constructor
  · rintro ⟨n, rfl⟩ i
    have hInv := centered_basis_inverse_twice (!fcc)
    simp only [Bool.not_not] at hInv
    rw [Matrix.mulVec_mulVec, hInv, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp
  · intro hx
    let y := centeredCubicBasisTwice (!fcc) *ᵥ x
    let n : I3 := fun i => y i / 2
    have hTwo : (2 : ℤ) • n = y := by
      funext i
      change 2 * (y i / 2) = y i
      have hi : y i % 2 = 0 := hx i
      omega
    have he : (2 : ℤ) • (centeredCubicBasisTwice fcc *ᵥ n) = (2 : ℤ) • x := by
      rw [← Matrix.mulVec_smul, hTwo, Matrix.mulVec_mulVec, centered_basis_inverse_twice,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    refine ⟨n, funext fun i => ?_⟩
    have hi := congrFun he i
    change 2 * (centeredCubicBasisTwice fcc *ᵥ n) i = 2 * x i at hi
    omega

private lemma centered_residue_iff (fcc : Bool) (x : I3) :
    cubicCoordinateResidues (x 0, x 1, x 2) ∈ (if fcc then orthoF else orthoI) ↔
      ∀ i, ((centeredCubicBasisTwice (!fcc) *ᵥ x) i) % 2 = 0 := by
  have hFin (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
    refine ⟨fun h => ⟨h 0, h 1, h 2⟩, ?_⟩
    rintro ⟨h₀, h₁, h₂⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  rw [hFin]
  cases fcc <;>
    by_cases h₀ : x 0 % 2 = 0 <;> by_cases h₁ : x 1 % 2 = 0 <;> by_cases h₂ : x 2 % 2 = 0 <;>
    simp [cubicCoordinateResidues, orthoI, orthoF, h₀, h₁, h₂, centeredCubicBasisTwice,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> omega

private lemma centered_real_range (fcc : Bool) (p : Triple) :
    (∃ z : I3, cpgCast (centeredCubicBasisTwice fcc) *ᵥ (fun i => (z i : ℝ)) =
      cubicIndexedPoint p) ↔ p ∈ cubicDoubledGrid (if fcc then orthoF else orthoI) := by
  have hCast (z : I3) :
      cpgCast (centeredCubicBasisTwice fcc) *ᵥ (fun i => (z i : ℝ)) =
        (fun i => ((centeredCubicBasisTwice fcc *ᵥ z) i : ℝ)) := by
    funext i
    exact (RingHom.map_mulVec (Int.castRingHom ℝ) _ z i).symm
  constructor
  · rintro ⟨z, hz⟩
    let x := centeredCubicBasisTwice fcc *ᵥ z
    have hx : (fun i => (x i : ℝ)) = cubicIndexedPoint p := (hCast z).symm.trans hz
    refine ⟨(x 0, x 1, x 2), (centered_residue_iff fcc x).mpr
      ((centered_integral_range fcc x).mp ⟨z, rfl⟩), ?_⟩
    exact Prod.ext (congrFun hx 0) (Prod.ext (congrFun hx 1) (congrFun hx 2))
  · rintro ⟨⟨i, j, k⟩, h, rfl⟩
    let x : I3 := ![i, j, k]
    have hx : cubicCoordinateResidues (x 0, x 1, x 2) ∈ (if fcc then orthoF else orthoI) := h
    obtain ⟨z, hz⟩ := (centered_integral_range fcc x).mpr ((centered_residue_iff fcc x).mp hx)
    refine ⟨z, ?_⟩
    rw [hCast, hz]
    funext l
    fin_cases l <;> rfl

private lemma integer_grid_basis (b : Module.Basis (Fin 3) ℝ E3) (x : V3) :
    b.equivFun.symm x ∈ Submodule.span ℤ (Set.range b) ↔
      ∃ n : I3, x = fun i => (n i : ℝ) := by
  rw [b.mem_span_iff_repr_mem ℤ]
  simp only [← Module.Basis.equivFun_apply, b.equivFun.apply_symm_apply]
  constructor
  · intro h
    choose n hn using h
    exact ⟨n, funext fun i => (hn i).symm⟩
  · rintro ⟨n, rfl⟩ i
    exact ⟨n i, rfl⟩

private lemma centered_basis_det (fcc : Bool) : IsUnit (cpgCast (centeredCubicBasisTwice fcc)).det := by
  apply isUnit_iff_ne_zero.mpr
  cases fcc <;> norm_num [centeredCubicBasisTwice, cpgCast, Matrix.det_fin_three]

private lemma make_centered_example (fcc : Bool) (D : M3) (d : Module.Basis (Fin 3) ℝ E3)
    (hd : RealBasisHasGram d D) :
    ∃ b : Module.Basis (Fin 3) ℝ E3,
      RealBasisHasGram b ((cpgCast (centeredCubicBasisTwice fcc))ᵀ * D *
        cpgCast (centeredCubicBasisTwice fcc)) ∧
      ∀ p : Triple, d.equivFun.symm (cubicIndexedPoint p) ∈ Submodule.span ℤ (Set.range b) ↔
        p ∈ cubicDoubledGrid (if fcc then orthoF else orthoI) := by
  let B := cpgCast (centeredCubicBasisTwice fcc)
  let E := Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 3)) B (centered_basis_det fcc)
  have hE (x : V3) : E x = B *ᵥ x := by
    change (Matrix.toLin (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) B) x = B *ᵥ x
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
    rfl
  let F := E.trans d.equivFun.symm
  let b := Module.Basis.ofEquivFun F.symm
  have hb : b.equivFun.symm = F := by simp [b]
  have hF (x : V3) : F x = d.equivFun.symm (B *ᵥ x) := by
    change d.equivFun.symm (E x) = _
    rw [hE]
  refine ⟨b, ?_, fun p => ?_⟩
  · intro v w
    rw [hb, hF, hF, hd, dotProduct_comm]
    calc
      (D *ᵥ (B *ᵥ v)) ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ (Bᵀ *ᵥ (D *ᵥ (B *ᵥ v))) :=
        (Matrix.dotProduct_transpose_mulVec B w _).symm
      _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  · rw [← centered_real_range]
    obtain ⟨u, hu⟩ := F.surjective (d.equivFun.symm (cubicIndexedPoint p))
    have hBu : B *ᵥ u = cubicIndexedPoint p := by
      rw [hF] at hu
      exact d.equivFun.symm.injective hu
    rw [← hu, ← hb, integer_grid_basis, ← hBu]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, E.injective ?_⟩
      rw [hE, hE]
      exact hn.symm

private lemma centered_cubic_unit_gram (fcc : Bool) :
    (cpgCast (centeredCubicBasisTwice fcc))ᵀ * (1 : M3) * cpgCast (centeredCubicBasisTwice fcc) =
      centeredCubicGram fcc (if fcc then 2 else 3) := by
  cases fcc <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [centeredCubicBasisTwice, centeredCubicGram, primitiveRhombohedralGram, cpgCast,
      Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]

/-- Both cubic centred types occur as exact conventional grids with 48 actual isometries.
The Boolean selects FCC when true and BCC when false. -/
theorem centered_cubic_actual_example (fcc : Bool) :
    ∃ d b : Module.Basis (Fin 3) ℝ E3,
      RealBasisHasGram d 1 ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 48 ∧
      ∀ p : Triple, d.equivFun.symm (cubicIndexedPoint p) ∈ Submodule.span ℤ (Set.range b) ↔
        p ∈ cubicDoubledGrid (if fcc then orthoF else orthoI) := by
  have hOne : (1 : M3).PosDef := by
    rw [← Matrix.diagonal_one]
    exact Matrix.posDef_diagonal_iff.mpr (fun _ => by norm_num)
  obtain ⟨d, hd, _⟩ := integral_gram_stabilizer_realized _ hOne
  obtain ⟨b, hGram, hPoints⟩ := make_centered_example fcc _ d hd
  rw [centered_cubic_unit_gram] at hGram
  let A : ℝ := if fcc then 2 else 3
  have hA : 0 < A := by cases fcc <;> norm_num [A]
  have hPD : (centeredCubicGram fcc A).PosDef := by
    apply (primitive_rhombohedral_gram_posDef _ _).mpr
    cases fcc <;> norm_num [A]
  obtain ⟨e⟩ := integral_gram_stabilizer_equiv_lattice b _
    ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit) hGram
  exact ⟨d, b, hd, (Nat.card_congr e).symm.trans
    (centered_cubic_gram_stabilizer_card fcc A hA), hPoints⟩

private lemma primitive_tetragonal_stabilizer_transfer :
    Nat.card (IntegralGramStabilizer (Matrix.diagonal (![1,1,3] : V3))) = 16 := by
  let G := Matrix.diagonal (![1,1,3] : V3)
  have h (M : Z3) : (cpgCast M)ᵀ * G * cpgCast M = G ↔ primitiveTetragonalPreservesGram 1 3 M := by
    have hEntry (i j : Fin 3) : ((cpgCast M)ᵀ * G * cpgCast M) i j =
        orthorhombicGram ![1, 1, 3] (fun k => M k i) (fun k => M k j) := by
      rw [Matrix.mul_apply]
      simp only [G, Matrix.mul_diagonal, Matrix.transpose_apply, cpgCast_apply, orthorhombicGram]
      apply Finset.sum_congr rfl
      intro k _
      ring
    constructor
    · intro he i j
      exact (hEntry i j).symm.trans
        ((congrArg (fun A : M3 => A i j) he).trans (by simp [G, Matrix.diagonal_apply]))
    · intro hp
      ext i j
      rw [hEntry]
      exact (hp i j).trans (by simp [G, Matrix.diagonal_apply])
  let e : IntegralGramStabilizer G ≃ {M : Z3 // primitiveTetragonalPreservesGram 1 3 M} :=
    Equiv.subtypeEquiv (Equiv.refl Z3) h
  exact (Nat.card_congr e).trans (primitive_tetragonal_gram_stabilizer_card 1 3
    (by norm_num) (by norm_num) (by norm_num))

/-- The primitive and body-centred tetragonal grids at squared axial ratio three
are exact order-sixteen lattice examples in the same orthogonal basis. -/
theorem tetragonal_primitive_body_actual_examples :
    ∃ d b : Module.Basis (Fin 3) ℝ E3,
      RealBasisHasGram d (Matrix.diagonal (![1,1,3] : V3)) ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range d))) = 16 ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 16 ∧
      (∀ x : V3, d.equivFun.symm x ∈ Submodule.span ℤ (Set.range d) ↔
        ∃ z : I3, x = fun i => (z i : ℝ)) ∧
      (∀ p : Triple, d.equivFun.symm (cubicIndexedPoint p) ∈ Submodule.span ℤ (Set.range b) ↔
        p ∈ cubicDoubledGrid orthoI) := by
  let D := Matrix.diagonal (![1,1,3] : V3)
  have hD : D.PosDef := Matrix.posDef_diagonal_iff.mpr (fun i => by fin_cases i <;> norm_num)
  obtain ⟨d, hd, ⟨eP⟩⟩ := integral_gram_stabilizer_realized _ hD
  obtain ⟨b, hGram, hPoints⟩ := make_centered_example false D d hd
  have hGram' : RealBasisHasGram b (bodyTetragonalGram 3) := hGram
  have hB := centered_basis_det false
  have hDet : IsUnit (bodyTetragonalGram 3).det := by
    rw [bodyTetragonalGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hB.mul ((Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit)).mul hB
  obtain ⟨eI⟩ := integral_gram_stabilizer_equiv_lattice b _ hDet hGram'
  have hI : Nat.card (IntegralGramStabilizer (bodyTetragonalGram 3)) = 16 := by
    simpa [IntegralGramStabilizer] using body_tetragonal_gram_stabilizer_card 3 (by norm_num)
  exact ⟨d, b, hd, (Nat.card_congr eP).symm.trans primitive_tetragonal_stabilizer_transfer,
    (Nat.card_congr eI).symm.trans hI, integer_grid_basis d, hPoints⟩

end Coelestis.SolidState
