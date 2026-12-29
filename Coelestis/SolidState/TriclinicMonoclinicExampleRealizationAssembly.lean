import Coelestis.SolidState.IntegralGramLatticeRealizationAssembly
import Coelestis.SolidState.TriclinicIndependentHolohedry
import Coelestis.SolidState.MonoclinicIndependentHolohedry
import Coelestis.SolidState.OrthorhombicArithmeticCenteringAssembly

/-!
# Actual triclinic and monoclinic Bravais examples (SS-11)

The positive-definite rationally independent Gram families from SS-52 and
SS-53 supply an actual triclinic lattice, a primitive monoclinic lattice, and a
base-centred monoclinic lattice. The integral Gram stabilizers transfer to the
actual lattices and yield exactly two or four isometries. The two monoclinic
models are placed in the same conventional frame: the centred primitive basis
is the specified half-diagonal reindexing, and its integer span is exactly
the conventional translations together with the mixed basal–axial half-offset.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "V3" => (Fin 3 → ℝ)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Parity" => (Fin 3 → Fin 2)

private lemma card_of_gram_finset (G : M3) (T : Finset Z3)
    (h : ∀ R : Z3, (cpgCast R)ᵀ * G * cpgCast R = G ↔ R ∈ T) :
    Nat.card (IntegralGramStabilizer G) = T.card := by
  let e : IntegralGramStabilizer G ≃ T := Equiv.subtypeEquiv (Equiv.refl Z3) h
  rw [Nat.card_congr e]
  exact (Nat.card_coe_set_eq (T : Set Z3)).trans (Set.ncard_coe_finset T)

private lemma basis_grid (b : Module.Basis (Fin 3) ℝ E3) (x : V3) :
    b.equivFun.symm x ∈ Submodule.span ℤ (Set.range b) ↔ ∃ n : Fin 3 → ℤ, ∀ i, x i = n i := by
  rw [b.mem_span_iff_repr_mem ℤ]
  simp only [← Module.Basis.equivFun_apply, b.equivFun.apply_symm_apply]
  constructor
  · intro h
    choose n hn using h
    exact ⟨n, fun i => (hn i).symm⟩
  · rintro ⟨n, hn⟩ i
    exact ⟨n i, (hn i).symm⟩

private lemma primitive_grid (x : V3) :
    x ∈ orthoNormalizedGrid ({0} : Set Parity) ↔ ∃ n : Fin 3 → ℤ, ∀ i, x i = n i := by
  constructor
  · rintro ⟨n, r, hr, he⟩
    obtain rfl : r = 0 := Set.mem_singleton_iff.mp hr
    exact ⟨n, fun i => by simpa [orthoHalf] using he i⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, 0, by simp, fun i => by simpa [orthoHalf] using hn i⟩

/-- There is an actual primitive triclinic lattice with only identity and inversion,
realizing a rationally independent positive-definite triclinic Gram form. -/
theorem triclinic_primitive_actual_example :
    ∃ (t : ℝ) (b : Module.Basis (Fin 3) ℝ E3),
      LinearIndependent ℚ (fun i : Fin 6 => t ^ (i : ℕ)) ∧
      RealBasisHasGram b (triclinicGram fun i : Fin 6 => t ^ (i : ℕ)) ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 2 ∧
      (∀ x : V3, b.equivFun.symm x ∈ Submodule.span ℤ (Set.range b) ↔ x ∈ orthoNormalizedGrid ({0} : Set Parity)) := by
  obtain ⟨t, _, _, hIndependent, hPositive⟩ := triclinic_gram_positive_independent_exists
  let g : Fin 6 → ℝ := fun i => t ^ (i : ℕ)
  let G := triclinicGram g
  obtain ⟨b, hGram, ⟨e⟩⟩ := integral_gram_stabilizer_realized G hPositive
  refine ⟨t, b, hIndependent, hGram, (Nat.card_congr e).symm.trans ?_,
    fun x => (basis_grid b x).trans (primitive_grid x).symm⟩
  let T : Finset Z3 := {1, -1}
  have h (R : Z3) : (cpgCast R)ᵀ * G * cpgCast R = G ↔ R ∈ T := by
    simpa [G, T] using triclinic_gram_stabilizer g hIndependent R
  exact (card_of_gram_finset G T h).trans (by decide +kernel)

private noncomputable def monoclinicChangeBasis : M3 :=
  (1 / 2 : ℝ) • cpgCast monoclinicCenteredBasisTwice

private lemma monoclinicChangeBasis_det : IsUnit monoclinicChangeBasis.det := by
  apply isUnit_iff_ne_zero.mpr
  norm_num [monoclinicChangeBasis, cpgCast, monoclinicCenteredBasisTwice,
    Matrix.det_fin_three, Matrix.smul_apply, smul_eq_mul]

private lemma centered_coordinate_formula (z : Fin 3 → ℤ) :
    monoclinicChangeBasis *ᵥ (fun i => (z i : ℝ)) =
      ![((z 0 : ℝ) + z 2) / 2, (z 1 : ℝ), ((z 0 : ℝ) - z 2) / 2] := by
  funext i
  fin_cases i <;> norm_num [monoclinicChangeBasis, cpgCast, monoclinicCenteredBasisTwice,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul] <;> ring

private lemma centered_grid (x : V3) :
    (∃ z : Fin 3 → ℤ, monoclinicChangeBasis *ᵥ (fun i => (z i : ℝ)) = x) ↔
      x ∈ orthoNormalizedGrid ({0, ![1,0,1]} : Set Parity) := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [centered_coordinate_formula]
    let j := (z 0 + z 2) / 2
    let k := j - z 2
    have hParity : z 0 + z 2 = 2 * j ∨ z 0 + z 2 = 2 * j + 1 := by dsimp [j]; omega
    have makeResidue (a : ℤ) (ha : a = 0 ∨ a = 1) (hEq : z 0 + z 2 = 2 * j + a) :
        ![((z 0 : ℝ) + z 2) / 2, (z 1 : ℝ), ((z 0 : ℝ) - z 2) / 2] ∈
          orthoNormalizedGrid ({0, ![1,0,1]} : Set Parity) := by
      have hReal : (z 0 : ℝ) + z 2 = 2 * (j : ℝ) + (a : ℝ) := by exact_mod_cast hEq
      have hk : (k : ℝ) = (j : ℝ) - (z 2 : ℝ) := by simp [k]
      rcases ha with rfl | rfl
      · refine ⟨![j, z 1, k], 0, by simp, fun i => ?_⟩
        fin_cases i <;> norm_num [orthoHalf] at hReal ⊢ <;> linarith
      · refine ⟨![j, z 1, k], ![1,0,1], by simp, fun i => ?_⟩
        fin_cases i <;> norm_num [orthoHalf] at hReal ⊢ <;> linarith
    rcases hParity with hEven | hOdd
    · exact makeResidue 0 (Or.inl rfl) (by simpa using hEven)
    · exact makeResidue 1 (Or.inr rfl) hOdd
  · rintro ⟨n, u, hu, he⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · refine ⟨![n 0 + n 2, n 1, n 0 - n 2], ?_⟩
      rw [centered_coordinate_formula]
      funext i
      fin_cases i <;> simp [he, orthoHalf]
    · refine ⟨![n 0 + n 2 + 1, n 1, n 0 - n 2], ?_⟩
      rw [centered_coordinate_formula]
      funext i
      fin_cases i <;> simp [he, orthoHalf] <;> ring

private lemma centered_gram_basis (g : Fin 4 → ℝ) (b : Module.Basis (Fin 3) ℝ E3)
    (hGram : RealBasisHasGram b (monoclinicGram g)) :
    ∃ c : Module.Basis (Fin 3) ℝ E3, RealBasisHasGram c (monoclinicCenteredGram g) ∧
      ∀ x : V3, b.equivFun.symm x ∈ Submodule.span ℤ (Set.range c) ↔
        x ∈ orthoNormalizedGrid ({0, ![1,0,1]} : Set Parity) := by
  let B := monoclinicChangeBasis
  let E := Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 3)) B monoclinicChangeBasis_det
  have hE (x : V3) : E x = B *ᵥ x := by
    change (Matrix.toLin (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) B) x = B *ᵥ x
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
    rfl
  let F := E.trans b.equivFun.symm
  let c := Module.Basis.ofEquivFun F.symm
  have hc : c.equivFun.symm = F := by simp [c]
  have hF (x : V3) : F x = b.equivFun.symm (B *ᵥ x) := by
    change b.equivFun.symm (E x) = _
    rw [hE]
  refine ⟨c, ?_, fun x => ?_⟩
  · intro v w
    rw [hc, hF, hF, hGram, dotProduct_comm]
    calc
      (monoclinicGram g *ᵥ (B *ᵥ v)) ⬝ᵥ (B *ᵥ w) =
          w ⬝ᵥ (Bᵀ *ᵥ (monoclinicGram g *ᵥ (B *ᵥ v))) :=
        (Matrix.dotProduct_transpose_mulVec B w _).symm
      _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl
  · rw [← centered_grid]
    obtain ⟨u, hu⟩ := F.surjective (b.equivFun.symm x)
    have hBu : B *ᵥ u = x := by
      rw [hF] at hu
      exact b.equivFun.symm.injective hu
    rw [← hu, ← hc, basis_grid, ← hBu]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, congrArg (fun v => B *ᵥ v) (funext hn).symm⟩
    · rintro ⟨n, hn⟩
      have hEu : E u = E (fun i => (n i : ℝ)) := by
        rw [hE, hE]
        exact hn.symm
      exact ⟨n, congrFun (E.injective hEu)⟩

/-- The primitive and base-centred monoclinic Gram models occur as actual order-four
lattices. The exact point sets in their common conventional frame exhibit P and C
centring, including the mixed basal–axial C offset. -/
theorem monoclinic_primitive_centered_actual_examples :
    ∃ (g : Fin 4 → ℝ) (b c : Module.Basis (Fin 3) ℝ E3),
      LinearIndependent ℚ g ∧
      RealBasisHasGram b (monoclinicGram g) ∧ RealBasisHasGram c (monoclinicCenteredGram g) ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 4 ∧ Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range c))) = 4 ∧
      (∀ x : V3, b.equivFun.symm x ∈ Submodule.span ℤ (Set.range b) ↔ x ∈ orthoNormalizedGrid ({0} : Set Parity)) ∧
      (∀ x : V3, b.equivFun.symm x ∈ Submodule.span ℤ (Set.range c) ↔
        x ∈ orthoNormalizedGrid ({0, ![1,0,1]} : Set Parity)) := by
  obtain ⟨g, hIndependent, hPositive, hCenteredPositive⟩ := monoclinic_gram_positive_independent_exists
  obtain ⟨b, hGram, ⟨eP⟩⟩ := integral_gram_stabilizer_realized (monoclinicGram g) hPositive
  obtain ⟨c, hCenteredGram, hCenteredGrid⟩ := centered_gram_basis g b hGram
  obtain ⟨eC⟩ := integral_gram_stabilizer_equiv_lattice c (monoclinicCenteredGram g)
    ((Matrix.isUnit_iff_isUnit_det _).mp hCenteredPositive.isUnit) hCenteredGram
  refine ⟨g, b, c, hIndependent, hGram, hCenteredGram, (Nat.card_congr eP).symm.trans ?_,
    (Nat.card_congr eC).symm.trans ?_, fun x => (basis_grid b x).trans (primitive_grid x).symm,
    hCenteredGrid⟩
  · let P : Finset Z3 := {1, -1, monoclinicAxialReflection, -monoclinicAxialReflection}
    have hp (M : Z3) : (cpgCast M)ᵀ * monoclinicGram g * cpgCast M = monoclinicGram g ↔ M ∈ P := by
      simpa [P] using monoclinic_primitive_gram_stabilizer g hIndependent M
    exact (card_of_gram_finset (monoclinicGram g) P hp).trans (by decide +kernel)
  · let C : Finset Z3 := {1, -1, monoclinicCenteredReflection, -monoclinicCenteredReflection}
    have hc (M : Z3) : (cpgCast M)ᵀ * monoclinicCenteredGram g * cpgCast M =
        monoclinicCenteredGram g ↔ M ∈ C := by
      simpa [C] using monoclinic_centered_gram_stabilizer g hIndependent M
    exact (card_of_gram_finset (monoclinicCenteredGram g) C hc).trans (by decide +kernel)

end Coelestis.SolidState
