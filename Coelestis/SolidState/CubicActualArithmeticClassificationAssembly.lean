import Coelestis.SolidState.CubicSameTypeArithmeticAssembly
import Coelestis.SolidState.CubicArithmeticCenteringAssembly
import Coelestis.SolidState.ConventionalFrameHolohedryAssembly

/-!
# Actual cubic arithmetic classification (SS-11)

Signed coordinate permutations preserve the exact doubled P, I and F grids
and the metric in any conformal cubic frame. Their forty-eight lifts
exhaust the actual cubic holohedry and align the standard matrix table in
the same coordinates as the lattice. The arithmetic normalizer then
distinguishes P, I and F for actual lattices. Equal centring already
supplies a real similarity and hence arithmetic equivalence.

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
local notation "Parity" => (Fin 3 → Fin 2)

private def signedPermutationInt (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Z3 :=
  Matrix.of fun i j => if j = σ.symm i then (if s i then -1 else 1) else 0

private lemma signed_perm_int_action (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → ℤ) (i : Fin 3) :
    (signedPermutationInt σ s *ᵥ x) i = if s i then -x (σ.symm i) else x (σ.symm i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (σ.symm i)]
  · cases hs : s i <;> simp [signedPermutationInt, hs]
  · intro j _ hj
    simp [signedPermutationInt, hj]
  · simp

private lemma cubic_table_int_mem (R : M3) :
    R ∈ cpgRealSet 31 ↔ ∃ W ∈ cpgElems 31, cpgCast W = R := by
  have h : cpgIsHex 31 = false := by decide +kernel
  rw [cpgRealSet, cpgRealFinset, Finset.coe_image]
  simp [cpgEmbed, h, cpgBasis]

private lemma cubic_table_signed_perm (R : Z3) (hR : R ∈ cpgElems 31) :
    ∃ p : Equiv.Perm (Fin 3) × (Fin 3 → Bool), signedPermutationInt p.1 p.2 = R := by
  have hAll : (cpgElems 31).all (fun M =>
      decide (∃ p : Equiv.Perm (Fin 3) × (Fin 3 → Bool), signedPermutationInt p.1 p.2 = M)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hAll R hR)

private lemma cubic_table_transpose (R : M3) (hR : R ∈ cpgRealSet 31) :
    Rᵀ ∈ cpgRealSet 31 := by
  obtain ⟨W, hW, rfl⟩ := (cubic_table_int_mem _).mp hR
  have hAll : (cpgElems 31).all (fun M => decide (Mᵀ ∈ cpgElems 31)) = true := by decide +kernel
  exact (cubic_table_int_mem _).mpr ⟨Wᵀ, of_decide_eq_true (List.all_eq_true.mp hAll W hW),
    cpgCast_transpose W⟩

private def intIndexedTriple (z : Fin 3 → ℤ) : HexTriple :=
  (z 0, z 1, z 2)

private def intIndexedResidue (z : Fin 3 → ℤ) : Parity :=
  orthoIndexedResidue (cubicCoordinateResidues (intIndexedTriple z))

private lemma intIndexedResidue_apply (z : Fin 3 → ℤ) (i : Fin 3) :
    intIndexedResidue z i = if z i % 2 = 0 then 0 else 1 := by
  fin_cases i <;> rfl

private lemma residue_signed_perm (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (z : Fin 3 → ℤ) :
    intIndexedResidue (signedPermutationInt σ s *ᵥ z) = intIndexedResidue z ∘ σ.symm := by
  funext i
  simp only [Function.comp_apply, intIndexedResidue_apply, signed_perm_int_action]
  have hn : -z (σ.symm i) % 2 = 0 ↔ z (σ.symm i) % 2 = 0 := by omega
  cases hs : s i <;> simp [hs, hn]

private def cubicOffsetFinsets (k : Fin 3) : Finset Parity :=
  ![{0}, {0, ![1,1,1]}, {0, ![1,1,0], ![1,0,1], ![0,1,1]}] k

private lemma cubic_offset_finsets_eq (k : Fin 3) :
    orthoIndexedResidue '' (![orthoP, orthoI, orthoF] k) = ↑(cubicOffsetFinsets k) := by
  have h0 : (![0,0,0] : Parity) = 0 := by funext i; fin_cases i <;> rfl
  fin_cases k <;> simp [cubicOffsetFinsets, orthoP, orthoI, orthoF, Set.image_insert_eq,
    Set.image_singleton, orthoIndexedResidue, h0]

private lemma cubic_offset_perm_closed (S : Set OrthoParity)
    (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF)
    (p : Parity) (hp : p ∈ orthoIndexedResidue '' S) (σ : Equiv.Perm (Fin 3)) :
    p ∘ σ.symm ∈ orthoIndexedResidue '' S := by
  have h (k : Fin 3) : p ∈ orthoIndexedResidue '' (![orthoP, orthoI, orthoF] k) →
      p ∘ σ.symm ∈ orthoIndexedResidue '' (![orthoP, orthoI, orthoF] k) := by
    rw [cubic_offset_finsets_eq]
    exact (by decide +kernel : ∀ (l : Fin 3) (q : Parity) (τ : Equiv.Perm (Fin 3)),
      q ∈ cubicOffsetFinsets l → q ∘ τ.symm ∈ cubicOffsetFinsets l) k p σ
  rcases hS with rfl | rfl | rfl
  · exact h 0 hp
  · exact h 1 hp
  · exact h 2 hp

private lemma indexed_residue_injective : Function.Injective orthoIndexedResidue := by
  intro p q h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

private lemma cubic_grid_maps_into (S : Set OrthoParity) (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF)
    (A : M3) (hA : A ∈ cpgRealSet 31)
    (x : V3) (hx : x ∈ cubicIndexedPoint '' cubicDoubledGrid S) :
    A *ᵥ x ∈ cubicIndexedPoint '' cubicDoubledGrid S := by
  obtain ⟨W, hW, rfl⟩ := (cubic_table_int_mem A).mp hA
  obtain ⟨⟨σ, s⟩, rfl⟩ := cubic_table_signed_perm W hW
  rcases hx with ⟨_, ⟨⟨i,j,k⟩, h, rfl⟩, rfl⟩
  let z : Fin 3 → ℤ := ![i,j,k]
  let z' := signedPermutationInt σ s *ᵥ z
  have hInput : intIndexedResidue z ∈ orthoIndexedResidue '' S := ⟨_, h, rfl⟩
  have hOutput : intIndexedResidue z' ∈ orthoIndexedResidue '' S := by
    rw [show intIndexedResidue z' = intIndexedResidue z ∘ σ.symm from residue_signed_perm σ s z]
    exact cubic_offset_perm_closed S hS _ hInput σ
  have hS' : cubicCoordinateResidues (intIndexedTriple z') ∈ S := by
    obtain ⟨p, hp, hEq⟩ := hOutput
    have he := indexed_residue_injective hEq
    exact he ▸ hp
  refine ⟨((z' 0 : ℝ), (z' 1 : ℝ), (z' 2 : ℝ)), ⟨intIndexedTriple z', hS', rfl⟩, ?_⟩
  have hCast : cpgCast (signedPermutationInt σ s) *ᵥ (fun l => (z l : ℝ)) =
      fun l => ((z' l : ℤ) : ℝ) := by
    funext l
    exact (RingHom.map_mulVec (Int.castRingHom ℝ) _ z l).symm
  have hx : cubicIndexedPoint ((i : ℝ), (j : ℝ), (k : ℝ)) = fun l => (z l : ℝ) := by
    funext l
    fin_cases l <;> rfl
  rw [hx, hCast]
  funext l
  fin_cases l <;> rfl

private lemma cubic_grid_matrix_image (S : Set OrthoParity) (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF)
    (A : M3) (hA : A ∈ cpgRealSet 31) :
    (fun x : V3 => A *ᵥ x) '' (cubicIndexedPoint '' cubicDoubledGrid S) =
      cubicIndexedPoint '' cubicDoubledGrid S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact cubic_grid_maps_into S hS A hA y hy
  · intro hx
    have hAt := cubic_table_transpose A hA
    have hAA := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (cpgRealSet_orthogonal 31 A hA)
    refine ⟨Aᵀ *ᵥ x, cubic_grid_maps_into S hS Aᵀ hAt x hx, ?_⟩
    change A *ᵥ (Aᵀ *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]

/-- In a suitable conformal conventional frame of an actual cubic lattice, both the
exact centring grid and the full standard cubic matrix action are aligned. -/
theorem actual_cubic_conventional_arithmetic_frame (L : Submodule ℤ E3) (S : Set OrthoParity)
    (hCard : Nat.card (LatticeIsometry L) = 48)
    (hCenter : CubicConventionalCentering L S) :
    ∃ F : V3 ≃ₗ[ℝ] E3, F '' (cubicIndexedPoint '' cubicDoubledGrid S) = (L : Set E3) ∧
      conjugatedLatticeAction F '' matrixLatticeActions (cpgRealSet 31) = actualLatticeActions L := by
  obtain ⟨F, s, _, hGrid, hMetric⟩ := cubic_conventional_conformal_frame L S hCenter
  have : Finite (LatticeIsometry L) := Nat.finite_of_card_ne_zero (by rw [hCard]; decide)
  refine ⟨F, hGrid, conventional_grid_actions_of_holohedry_order L F _ _ hGrid ?_ ?_ ?_⟩
  · exact cubic_grid_matrix_image S hCenter.1
  · intro A hA x y
    have hOrth := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (cpgRealSet_orthogonal 31 A hA)
    rw [hMetric, hMetric, dotProduct_comm (A *ᵥ y) (A *ᵥ x), ← Matrix.dotProduct_transpose_mulVec,
      Matrix.mulVec_mulVec, hOrth, Matrix.one_mulVec]
  · rw [cpgRealSet, Set.ncard_coe_finset, cpgRealFinset_card, hCard]
    decide +kernel

/-- Actual cubic lattices with specified conventional centre sets are arithmetically
equivalent exactly when their P, I or F centring agrees. -/
theorem actual_cubic_arithmetic_iff_centering (L K : Submodule ℤ E3) (S T : Set OrthoParity)
    (hL : Nat.card (LatticeIsometry L) = 48) (hK : Nat.card (LatticeIsometry K) = 48)
    (hS : CubicConventionalCentering L S) (hT : CubicConventionalCentering K T) :
    ActualLatticeArithmeticEquiv L K ↔ S = T := by
  constructor
  · intro h
    obtain ⟨p, hp, hP⟩ := actual_cubic_conventional_arithmetic_frame L S hL hS
    obtain ⟨q, hq, hQ⟩ := actual_cubic_conventional_arithmetic_frame K T hK hT
    have hN := (actual_lattice_arithmetic_equiv_in_frames L K p q _ _ _ _ hp hq hP hQ).mp h
    obtain ⟨A, hA, hGrid, hConj⟩ := (linear_lattice_arithmetic_equiv_matrix_iff _ _ _ _).mp hN
    apply cubic_arithmetic_centering_eq S T hS.1 hT.1 A hA hConj
    have he := congrArg (fun U : Set V3 => (fun x : V3 => (x 0, x 1, x 2)) '' U) hGrid
    simp only [Set.image_image] at he
    change cubicMatrixPoint A '' cubicDoubledGrid S = (fun p : ℝ × ℝ × ℝ => p) '' cubicDoubledGrid T at he
    rwa [Set.image_id'] at he
  · rintro rfl
    exact cubic_same_centering_arithmetic_equiv L K S hS hT

end Coelestis.SolidState
