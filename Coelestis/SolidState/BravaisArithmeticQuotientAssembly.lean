import Coelestis.SolidState.BravaisActualArithmeticClassificationAssembly
import Coelestis.SolidState.OrthorhombicStandardModelRealizationAssembly
import Coelestis.SolidState.CubicRepresentativeModelAlignmentAssembly
import Coelestis.SolidState.MonoclinicRepresentativeModelAlignmentAssembly

/-!
# The fourteen actual Bravais arithmetic classes (SS-11)

Exact P, I, F, C and R representatives show that every symbol of the
actual arithmetic classifier is attained. The quotient of actual
rank-three lattice bases by arithmetic conjugacy is consequently in
bijection with the fourteen standard Bravais symbols.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3

private lemma lattice_grid_image (b d : Basis3) (S : Set V3)
    (hGrid : LatticeHasCoordinateGrid b d S) :
    d.equivFun.symm '' S = (Submodule.span ℤ (Set.range b) : Set E3) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hGrid v).mpr hv
  · intro hx
    obtain ⟨v, rfl⟩ := d.equivFun.symm.surjective x
    exact ⟨v, (hGrid v).mp hx, rfl⟩

private lemma tetragonal_gram_13 (d : Basis3)
    (hd : RealBasisHasGram d (Matrix.diagonal (![1,1,3] : V3))) (x y : V3) :
    ⟪d.equivFun.symm x, d.equivFun.symm y⟫ = 1 * (x 0 * y 0 + x 1 * y 1) + 3 * (x 2 * y 2) := by
  rw [hd]
  simp [dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal] <;> ring

private lemma tetragonal_body_representative (b d : Basis3)
    (hd : RealBasisHasGram d (Matrix.diagonal (![1,1,3] : V3)))
    (hPoints : LatticeHasDoubledGrid b d orthoI)
    (hOrder : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 16) :
    ActualTetragonalArithmeticModel (Submodule.span ℤ (Set.range b)) true := by
  let F := (LinearEquiv.smulOfNeZero ℝ V3 2 (by norm_num)).trans d.equivFun.symm
  have hF (v : V3) : F v = d.equivFun.symm ((2 : ℝ) • v) := rfl
  refine tetragonal_arithmetic_model_of_conventional_frame _ F true 4 12 ?_ ?_ hOrder
  · intro x y
    rw [hF, hF, tetragonal_gram_13 d hd]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · have h0 : orthoIndexedResidue (0 : OrthoParity) = 0 := by
      funext i
      fin_cases i <;> rfl
    have hOff : orthoIndexedResidue '' orthoI = tetragonalArithmeticOffsets true := by
      simp [orthoI, tetragonalArithmeticOffsets, orthoIndexedResidue,
        show (![0,0,0] : Fin 3 → Fin 2) = 0 from h0]
    rw [← hOff]
    change (d.equivFun.symm ∘ fun v : V3 => (2 : ℝ) • v) ''
      orthoNormalizedGrid (orthoIndexedResidue '' orthoI) = _
    rw [Set.image_comp, ← cubic_doubled_grid_as_half_grid, Set.image_image]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hPoints p).mpr hp
    · intro hx
      obtain ⟨v, rfl⟩ := d.equivFun.symm.surjective x
      let p := (v 0, v 1, v 2)
      have hp : cubicIndexedPoint p = v := by funext i; fin_cases i <;> rfl
      rw [← hp] at hx ⊢
      exact ⟨p, (hPoints p).mp hx, rfl⟩

/-- Each of the fourteen actual arithmetic types has a rank-three lattice
whose full holohedry and centring satisfy its classification predicate. -/
theorem actual_bravais_type_realized (t : BravaisConventionalType) :
    ∃ b : Basis3, ActualBravaisType (Submodule.span ℤ (Set.range b)) t := by
  cases t with
  | aP =>
      obtain ⟨b, _, hOrder⟩ := every_bravais_conventional_type_realized .aP
      exact ⟨b, hOrder, trivial⟩
  | hR =>
      obtain ⟨b, _, hOrder⟩ := every_bravais_conventional_type_realized .hR
      exact ⟨b, hOrder, trivial⟩
  | hP =>
      obtain ⟨b, _, hOrder⟩ := every_bravais_conventional_type_realized .hP
      exact ⟨b, hOrder, trivial⟩
  | mP => exact monoclinic_arithmetic_labels_realized false
  | mC => exact monoclinic_arithmetic_labels_realized true
  | oP => exact actual_orthorhombic_arithmetic_model_realized 0
  | oI => exact actual_orthorhombic_arithmetic_model_realized 1
  | oF => exact actual_orthorhombic_arithmetic_model_realized 2
  | oC => exact actual_orthorhombic_arithmetic_model_realized 3
  | tP =>
      obtain ⟨b, ⟨hGram, hGrid⟩, hOrder⟩ := every_bravais_conventional_type_realized .tP
      refine ⟨b, hOrder, tetragonal_arithmetic_model_of_conventional_frame _ b.equivFun.symm
        false 1 3 (tetragonal_gram_13 b hGram) ?_ hOrder⟩
      change b.equivFun.symm '' orthoNormalizedGrid ({0} : Set (Fin 3 → Fin 2)) = _
      rw [primitive_conventional_half_grid_eq]
      exact lattice_grid_image b b _ hGrid
  | tI =>
      obtain ⟨b, ⟨d, hGram, hPoints⟩, hOrder⟩ := every_bravais_conventional_type_realized .tI
      exact ⟨b, hOrder, tetragonal_body_representative b d hGram hPoints hOrder⟩
  | cP => exact cubic_conventional_labels_realized orthoP (Or.inl rfl)
  | cI => exact cubic_conventional_labels_realized orthoI (Or.inr (Or.inl rfl))
  | cF => exact cubic_conventional_labels_realized orthoF (Or.inr (Or.inr rfl))

/-- Actual rank-three lattices have exactly fourteen arithmetic conjugacy classes.
Both physical arithmetic equivalence and its expression by unimodular integral
conjugacy of the full holohedries induce this same quotient. -/
theorem actual_bravais_arithmetic_quotient_equiv :
    ∃ r : Setoid Basis3,
      (∀ (b c : Basis3), r.r b c ↔
        ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c))) ∧
      (∀ (b c : Basis3), r.r b c ↔
        ∃ M : Z3, IsUnit M.det ∧
          (fun R : M3 => cpgCast M * R * (cpgCast M)⁻¹) '' primitiveBasisHolohedry b =
            primitiveBasisHolohedry c) ∧
      Nonempty (Quotient r ≃ BravaisConventionalType) ∧ Nat.card (Quotient r) = 14 := by
  obtain ⟨classify, hType, hEquiv⟩ := actual_bravais_arithmetic_classifier
  let r := Setoid.ker classify
  let f : Quotient r → BravaisConventionalType := Quotient.lift classify (fun _ _ h => h)
  have hInj : Function.Injective f := by
    intro q s
    refine Quotient.inductionOn₂ q s ?_
    intro b c h
    exact Quotient.sound (show r.r b c from h)
  have hSurj : Function.Surjective f := by
    intro t
    obtain ⟨b, hb⟩ := actual_bravais_type_realized t
    obtain ⟨u, _, hu⟩ := actual_bravais_type_existsUnique b
    exact ⟨Quotient.mk r b, (hu _ (hType b)).trans (hu _ hb).symm⟩
  let e := Equiv.ofBijective f ⟨hInj, hSurj⟩
  refine ⟨r, fun b c => (hEquiv b c).symm, fun b c => ?_, ⟨e⟩, ?_⟩
  · exact (hEquiv b c).symm.trans (actual_lattice_arithmetic_equiv_integral_iff b c)
  · rw [Nat.card_congr e, Nat.card_eq_fintype_card, bravais_conventional_type_card]

end Coelestis.SolidState
