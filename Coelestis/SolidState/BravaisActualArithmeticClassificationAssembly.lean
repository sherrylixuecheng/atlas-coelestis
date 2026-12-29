import Coelestis.SolidState.BravaisExactRepresentativeAssembly
import Coelestis.SolidState.OrthorhombicActualArithmeticClassificationAssembly
import Coelestis.SolidState.MonoclinicActualArithmeticClassificationAssembly
import Coelestis.SolidState.TetragonalActualArithmeticClassificationAssembly
import Coelestis.SolidState.CubicActualArithmeticClassificationAssembly
import Coelestis.SolidState.HexagonalSameTypeArithmeticAssembly
import Coelestis.SolidState.RhombohedralSameTypeArithmeticAssembly

/-!
# Actual three-dimensional Bravais arithmetic classification (SS-11)

Each rank-three lattice has a unique standard Bravais symbol. The full
linear holohedry order determines its lattice system. Where a system
has several centring types, the exact conventional lattice and its full
normalized group determine the symbol within that system. Two actual
Euclidean lattices are arithmetic equivalent precisely when their
symbols agree. In primitive integer bases this is unimodular integral
conjugacy of the full holohedry tables.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3

/-- The actual Bravais symbol of a physical lattice is specified by its holohedry order
and, in systems with several symbols, by its canonical conventional centring. -/
def ActualBravaisType (L : Submodule ℤ E3) (t : BravaisConventionalType) : Prop :=
  Nat.card (LatticeIsometry L) = t.system.holohedryOrder ∧
    match t with
    | .aP | .hR | .hP => True
    | .mP => ActualMonoclinicArithmeticModel L false
    | .mC => ActualMonoclinicArithmeticModel L true
    | .oP => ActualOrthorhombicArithmeticModel L 0
    | .oI => ActualOrthorhombicArithmeticModel L 1
    | .oF => ActualOrthorhombicArithmeticModel L 2
    | .oC => ActualOrthorhombicArithmeticModel L 3
    | .tP => ActualTetragonalArithmeticModel L false
    | .tI => ActualTetragonalArithmeticModel L true
    | .cP => CubicConventionalCentering L orthoP
    | .cI => CubicConventionalCentering L orthoI
    | .cF => CubicConventionalCentering L orthoF

private lemma holohedry_order_injective : Function.Injective LatticeSystem.holohedryOrder := by
  intro s t h
  cases s <;> cases t <;> first | rfl | simp [LatticeSystem.holohedryOrder] at h

private lemma actual_bravais_type_exists (b : Basis3) :
    ∃ t : BravaisConventionalType, ActualBravaisType (Submodule.span ℤ (Set.range b)) t := by
  obtain ⟨s, hOrder, _⟩ := existsUnique_latticeSystem b
  cases s with
  | triclinic => exact ⟨.aP, hOrder, trivial⟩
  | monoclinic =>
      obtain ⟨base, h⟩ := actual_monoclinic_arithmetic_model_of_order4 b hOrder
      cases base
      · exact ⟨.mP, hOrder, h⟩
      · exact ⟨.mC, hOrder, h⟩
  | orthorhombic =>
      obtain ⟨k, h⟩ := actual_orthorhombic_arithmetic_model_of_order8 b hOrder
      fin_cases k
      · exact ⟨.oP, hOrder, h⟩
      · exact ⟨.oI, hOrder, h⟩
      · exact ⟨.oF, hOrder, h⟩
      · exact ⟨.oC, hOrder, h⟩
  | rhombohedral => exact ⟨.hR, hOrder, trivial⟩
  | tetragonal =>
      obtain ⟨body, h⟩ := actual_tetragonal_arithmetic_model_of_order16 b hOrder
      cases body
      · exact ⟨.tP, hOrder, h⟩
      · exact ⟨.tI, hOrder, h⟩
  | hexagonal => exact ⟨.hP, hOrder, trivial⟩
  | cubic =>
      obtain ⟨S, h, _⟩ := cubic_conventional_centering_existsUnique b hOrder
      rcases h.1 with rfl | rfl | rfl
      · exact ⟨.cP, hOrder, h⟩
      · exact ⟨.cI, hOrder, h⟩
      · exact ⟨.cF, hOrder, h⟩

private lemma cubic_p_ne_i : orthoP ≠ orthoI := by
  intro h
  have hm : (1, 1, 1) ∈ orthoI := by simp [orthoI]
  rw [← h] at hm
  simp [orthoP] at hm

private lemma cubic_p_ne_f : orthoP ≠ orthoF := by
  intro h
  have hm : (1, 1, 0) ∈ orthoF := by simp [orthoF]
  rw [← h] at hm
  simp [orthoP] at hm

private lemma cubic_i_ne_f : orthoI ≠ orthoF := by
  intro h
  have hm : (1, 1, 1) ∈ orthoI := by simp [orthoI]
  rw [h] at hm
  simp [orthoF] at hm

set_option maxHeartbeats 1200000 in
/-- Two actual Euclidean lattices are arithmetically equivalent exactly when their
standard Bravais symbols agree. -/
theorem actual_bravais_arithmetic_equiv_iff_type (b c : Basis3)
    (s t : BravaisConventionalType)
    (hs : ActualBravaisType (Submodule.span ℤ (Set.range b)) s)
    (ht : ActualBravaisType (Submodule.span ℤ (Set.range c)) t) :
    ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) ↔
      s = t := by
  let L := Submodule.span ℤ (Set.range b)
  let K := Submodule.span ℤ (Set.range c)
  change ActualLatticeArithmeticEquiv L K ↔ s = t
  constructor
  · intro h
    have hOrder := actual_lattice_arithmetic_equiv_holohedry_order L K h
    have hSystem := holohedry_order_injective (hs.1.symm.trans (hOrder.trans ht.1))
    cases s <;> cases t
    all_goals
      first
      | rfl
      | exfalso; cases hSystem <;> contradiction
      | have he := (actual_monoclinic_arithmetic_iff_model L K _ _ hs.2 ht.2).mp h
        cases he
      | have he := (actual_orthorhombic_arithmetic_iff_model L K _ _ hs.2 ht.2).mp h
        norm_num at he
      | have he := (actual_tetragonal_arithmetic_iff_model L K _ _ hs.2 ht.2).mp h
        cases he
      | have he := (actual_cubic_arithmetic_iff_centering L K _ _ hs.1 ht.1 hs.2 ht.2).mp h
        simp [cubic_p_ne_i, cubic_p_ne_f, cubic_i_ne_f,
          Ne.symm cubic_p_ne_i, Ne.symm cubic_p_ne_f, Ne.symm cubic_i_ne_f] at he
  · rintro rfl
    cases s with
    | aP => exact triclinic_same_arithmetic_type b c hs.1 ht.1
    | mP => exact (actual_monoclinic_arithmetic_iff_model L K false false hs.2 ht.2).mpr rfl
    | mC => exact (actual_monoclinic_arithmetic_iff_model L K true true hs.2 ht.2).mpr rfl
    | oP => exact (actual_orthorhombic_arithmetic_iff_model L K 0 0 hs.2 ht.2).mpr rfl
    | oI => exact (actual_orthorhombic_arithmetic_iff_model L K 1 1 hs.2 ht.2).mpr rfl
    | oF => exact (actual_orthorhombic_arithmetic_iff_model L K 2 2 hs.2 ht.2).mpr rfl
    | oC => exact (actual_orthorhombic_arithmetic_iff_model L K 3 3 hs.2 ht.2).mpr rfl
    | hR => exact rhombohedral_same_arithmetic_type b c hs.1 ht.1
    | tP => exact (actual_tetragonal_arithmetic_iff_model L K false false hs.2 ht.2).mpr rfl
    | tI => exact (actual_tetragonal_arithmetic_iff_model L K true true hs.2 ht.2).mpr rfl
    | hP => exact hexagonal_same_arithmetic_type b c hs.1 ht.1
    | cP => exact cubic_same_centering_arithmetic_equiv L K orthoP hs.2 ht.2
    | cI => exact cubic_same_centering_arithmetic_equiv L K orthoI hs.2 ht.2
    | cF => exact cubic_same_centering_arithmetic_equiv L K orthoF hs.2 ht.2

/-- Every actual rank-three Euclidean lattice has a unique standard Bravais symbol. -/
theorem actual_bravais_type_existsUnique (b : Basis3) :
    ∃! t : BravaisConventionalType, ActualBravaisType (Submodule.span ℤ (Set.range b)) t := by
  obtain ⟨t, ht⟩ := actual_bravais_type_exists b
  refine ⟨t, ht, fun s hs => (actual_bravais_arithmetic_equiv_iff_type b b s t hs ht).mp ?_⟩
  refine ⟨LinearEquiv.refl ℝ E3, Set.image_id _, ?_⟩
  have hId : conjugatedLatticeAction (LinearEquiv.refl ℝ E3) = id := rfl
  rw [hId, Set.image_id]

/-- The fourteen-symbol classifier on actual lattices is exact for arithmetic conjugacy. -/
theorem actual_bravais_arithmetic_classifier :
    ∃ classify : Basis3 → BravaisConventionalType,
      (∀ (b : Basis3), ActualBravaisType (Submodule.span ℤ (Set.range b)) (classify b)) ∧
      ∀ (b c : Basis3),
        ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) ↔
          classify b = classify c := by
  let classify (b : Basis3) := Classical.choose (actual_bravais_type_exists b)
  have hClass (b : Basis3) : ActualBravaisType (Submodule.span ℤ (Set.range b)) (classify b) :=
    Classical.choose_spec (actual_bravais_type_exists b)
  exact ⟨classify, hClass, fun b c => actual_bravais_arithmetic_equiv_iff_type b c _ _ (hClass b) (hClass c)⟩

end Coelestis.SolidState
