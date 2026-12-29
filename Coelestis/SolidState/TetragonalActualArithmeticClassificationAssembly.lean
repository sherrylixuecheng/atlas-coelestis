import Coelestis.SolidState.ConventionalFrameHolohedryAssembly
import Coelestis.SolidState.TetragonalConventionalCellAssembly
import Coelestis.SolidState.AxialArithmeticCenteringAssembly
import Coelestis.SolidState.PrimitiveTetragonalHolohedry

/-!
# Actual tetragonal arithmetic classification (SS-11)

A square basal conventional pair and its perpendicular axis give normalized
lattice coordinates for every actual order-sixteen lattice. Independent
coordinate signs and the exchange of the basal coordinates preserve both
possible grids and the actual metric. Their sixteen lifts exhaust the
holohedry, aligning the full `4/mmm` table in precisely the frame used to
describe centring. The axial projection invariant separates P and I.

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

/-- Primitive tetragonal centring when false and body centring when true. -/
def tetragonalArithmeticOffsets (body : Bool) : Set Parity :=
  if body then {0, ![1, 1, 1]} else {0}

/-- An actual normalized tetragonal lattice and its complete `4/mmm` action. -/
def ActualTetragonalArithmeticModel (L : Submodule ℤ E3) (body : Bool) : Prop :=
  ∃ F : V3 ≃ₗ[ℝ] E3, F '' orthoNormalizedGrid (tetragonalArithmeticOffsets body) = (L : Set E3) ∧
    conjugatedLatticeAction F '' matrixLatticeActions (cpgRealSet 14) = actualLatticeActions L

private lemma tetragonal_table_eq :
    cpgRealSet 14 = Set.range (fun s => cpgCast (primitiveTetragonalMatrix s)) := by
  have hHex : cpgIsHex 14 = false := by decide +kernel
  have hEmbed (R : Z3) : cpgEmbed (cpgIsHex 14) R = cpgCast R := by simp [cpgEmbed, hHex, cpgBasis]
  have hAll : (cpgElems 14).all (fun R =>
      decide (∃ s : Bool × (Fin 3 → Bool), primitiveTetragonalMatrix s = R)) = true := by
    decide +kernel
  have hSigns : ∀ s : Bool × (Fin 3 → Bool), primitiveTetragonalMatrix s ∈ cpgElems 14 := by
    decide +kernel
  rw [cpgRealSet, cpgRealFinset, Finset.coe_image]
  ext R
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨s, hs⟩ := of_decide_eq_true (List.all_eq_true.mp hAll Q (List.mem_toFinset.mp hQ))
    exact ⟨s, (congrArg cpgCast hs).trans (hEmbed Q).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨primitiveTetragonalMatrix s, List.mem_toFinset.mpr (hSigns s), hEmbed _⟩

private def basalPermutation (b : Bool) : Equiv.Perm (Fin 3) :=
  if b then Equiv.swap 0 1 else Equiv.refl _

private lemma tetragonal_matrix_action (p : Bool × (Fin 3 → Bool)) (x : V3) :
    cpgCast (primitiveTetragonalMatrix p) *ᵥ x = orthoSign p.2 x ∘ (basalPermutation p.1).symm := by
  rcases p with ⟨b, s⟩
  funext i
  cases b <;> fin_cases i <;>
    norm_num [primitiveTetragonalMatrix, tetragonalAxisSign, cpgCast_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, orthoSign, basalPermutation, Equiv.swap_apply_def]

private lemma tetragonal_offset_permutation (b : Bool) (σ : Equiv.Perm (Fin 3)) :
    (fun x : Parity => x ∘ σ.symm) '' tetragonalArithmeticOffsets b = tetragonalArithmeticOffsets b := by
  have h0 : ((0 : Parity) ∘ σ.symm) = 0 := rfl
  have h1 : (![1,1,1] : Parity) = fun _ => 1 := by
    funext i
    fin_cases i <;> rfl
  have hOne : ((![1,1,1] : Parity) ∘ σ.symm) = ![1,1,1] := by rw [h1]; rfl
  cases b <;> simp [tetragonalArithmeticOffsets, Set.image_insert_eq, Set.image_singleton, h0, hOne]

private lemma tetragonal_grid_matrix_image (b : Bool) (p : Bool × (Fin 3 → Bool)) :
    (fun x : V3 => cpgCast (primitiveTetragonalMatrix p) *ᵥ x) ''
      orthoNormalizedGrid (tetragonalArithmeticOffsets b) =
        orthoNormalizedGrid (tetragonalArithmeticOffsets b) := by
  calc
    _ = (fun x : V3 => x ∘ (basalPermutation p.1).symm) ''
        (orthoSign p.2 '' orthoNormalizedGrid (tetragonalArithmeticOffsets b)) := by
      simp only [Set.image_image, tetragonal_matrix_action]
    _ = _ := by
      rw [normalized_half_grid_sign_image, normalized_half_grid_permutation_image,
        tetragonal_offset_permutation]

private lemma tetragonal_frame_of_vectors (p q w : E3) (hp : 0 < ⟪p, p⟫)
    (hq : ⟪q, q⟫ = ⟪p, p⟫) (hpq : ⟪p, q⟫ = 0)
    (hw : 0 < ⟪w, w⟫) (hpw : ⟪p, w⟫ = 0) (hqw : ⟪q, w⟫ = 0) :
    ∃ F : V3 ≃ₗ[ℝ] E3, (∀ x : V3, F x = x 0 • p + x 1 • q + x 2 • w) ∧
      ∀ x y : V3, ⟪F x, F y⟫ = ⟪p, p⟫ * (x 0 * y 0 + x 1 * y 1) + ⟪w, w⟫ * (x 2 * y 2) := by
  let f : V3 →ₗ[ℝ] E3 := (Pi.basisFun ℝ (Fin 3)).constr ℝ ![p, q, w]
  have hf (x : V3) : f x = x 0 • p + x 1 • q + x 2 • w := by
    simp [f, Module.Basis.constr_apply_fintype, Fin.sum_univ_three]
  have hGram (x y : V3) :
      ⟪f x, f y⟫ = ⟪p, p⟫ * (x 0 * y 0 + x 1 * y 1) + ⟪w, w⟫ * (x 2 * y 2) := by
    have hqp : ⟪q, p⟫ = 0 := (real_inner_comm p q).trans hpq
    have hwp : ⟪w, p⟫ = 0 := (real_inner_comm p w).trans hpw
    have hwq : ⟪w, q⟫ = 0 := (real_inner_comm q w).trans hqw
    have hNorm : ‖q‖ ^ 2 = ‖p‖ ^ 2 := by simpa only [real_inner_self_eq_norm_sq] using hq
    rw [hf, hf]
    simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hNorm,
      hpq, hqp, hpw, hwp, hqw, hwq]
    ring
  have hInj : Function.Injective f := by
    intro v u h
    apply sub_eq_zero.mp
    let x := v - u
    have hx : f x = 0 := by simp [x, h]
    have h₀ := hGram x (Pi.single 0 1)
    have h₁ := hGram x (Pi.single 1 1)
    have h₂ := hGram x (Pi.single 2 1)
    simp only [hx, inner_zero_left] at h₀ h₁ h₂
    norm_num [Pi.single_apply] at h₀ h₁ h₂
    have hP0 : p ≠ 0 := by intro he; subst p; simp at hp
    have hW0 : w ≠ 0 := by intro he; subst w; simp at hw
    have h₀' : x 0 = 0 := h₀.resolve_left hP0
    have h₁' : x 1 = 0 := h₁.resolve_left hP0
    have h₂' : x 2 = 0 := h₂.resolve_left hW0
    funext i
    fin_cases i
    · exact h₀'
    · exact h₁'
    · exact h₂'
  let F := f.linearEquivOfInjective hInj (by simp)
  exact ⟨F, hf, hGram⟩

private lemma tetragonal_metric_action (F : V3 ≃ₗ[ℝ] E3) (A C : ℝ)
    (hGram : ∀ x y : V3, ⟪F x, F y⟫ = A * (x 0 * y 0 + x 1 * y 1) + C * (x 2 * y 2))
    (p : Bool × (Fin 3 → Bool)) (x y : V3) :
    ⟪F (cpgCast (primitiveTetragonalMatrix p) *ᵥ x),
      F (cpgCast (primitiveTetragonalMatrix p) *ᵥ y)⟫ = ⟪F x, F y⟫ := by
  have hSign (s : Fin 3 → Bool) (u v : V3) (i : Fin 3) :
      orthoSign s u i * orthoSign s v i = u i * v i := by
    cases hs : s i <;> simp [orthoSign, hs]
  rw [hGram, hGram, tetragonal_matrix_action, tetragonal_matrix_action]
  simp only [Function.comp_apply, hSign]
  rcases p with ⟨b, s⟩
  cases b <;> simp [basalPermutation, Equiv.swap_apply_def, add_comm]

/-- An exact P or I grid with square basal Gram and order sixteen carries
the full standard tetragonal action in its given coordinates. -/
theorem tetragonal_arithmetic_model_of_conventional_frame (L : Submodule ℤ E3)
    (F : V3 ≃ₗ[ℝ] E3) (body : Bool) (A C : ℝ)
    (hGram : ∀ x y : V3, ⟪F x, F y⟫ = A * (x 0 * y 0 + x 1 * y 1) + C * (x 2 * y 2))
    (hGrid : F '' orthoNormalizedGrid (tetragonalArithmeticOffsets body) = (L : Set E3))
    (hCard : Nat.card (LatticeIsometry L) = 16) :
    ActualTetragonalArithmeticModel L body := by
  have : Finite (LatticeIsometry L) := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨F, hGrid, conventional_grid_actions_of_holohedry_order L F _ _ hGrid ?_ ?_ ?_⟩
  · rw [tetragonal_table_eq]
    rintro _ ⟨z, rfl⟩
    exact tetragonal_grid_matrix_image body z
  · rw [tetragonal_table_eq]
    rintro _ ⟨z, rfl⟩
    exact tetragonal_metric_action F A C hGram z
  · rw [cpgRealSet, Set.ncard_coe_finset, cpgRealFinset_card, hCard]
    decide +kernel

/-- Every actual rank-three order-sixteen lattice has a P or I model in a frame
that aligns the entire `4/mmm` group and its conventional point set. -/
theorem actual_tetragonal_arithmetic_model_of_order16 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 16) :
    ∃ body : Bool, ActualTetragonalArithmeticModel (Submodule.span ℤ (Set.range b)) body := by
  let L := Submodule.span ℤ (Set.range b)
  obtain ⟨p, q, w, S, hp, hq, hpq, hw, hpw, hqw, hS, hPoints⟩ :=
    tetragonal_conventional_cell_of_order16 b hCard
  obtain ⟨F, hF, hGram⟩ := tetragonal_frame_of_vectors p q w hp hq hpq hw hpw hqw
  have hGrid : F '' orthoNormalizedGrid (orthoIndexedResidue '' S) = (L : Set E3) := by
    ext x
    constructor
    · rintro ⟨v, ⟨n, _, ⟨r, hr, rfl⟩, hv⟩, rfl⟩
      apply (hPoints (F v)).mpr
      refine ⟨n 0, n 1, n 2, r, hr, ?_⟩
      rw [hF, hv 0, hv 1, hv 2]; rfl
    · intro hx
      obtain ⟨v, rfl⟩ := F.surjective x
      obtain ⟨i, j, k, r, hr, he⟩ := (hPoints (F v)).mp hx
      let u : V3 := ![(i : ℝ) + orthoHalf r.1, (j : ℝ) + orthoHalf r.2.1,
        (k : ℝ) + orthoHalf r.2.2]
      have huv : F u = F v := by rw [hF u, he]; rfl
      exact ⟨u, ⟨![i, j, k], orthoIndexedResidue r, ⟨r, hr, rfl⟩,
        fun l => by fin_cases l <;> rfl⟩, huv⟩
  have h0 : orthoIndexedResidue (0 : OrthoParity) = 0 := by
    funext i
    fin_cases i <;> rfl
  have hOff : ∃ body, orthoIndexedResidue '' S = tetragonalArithmeticOffsets body := by
    rcases hS with rfl | rfl
    · exact ⟨false, by simp [orthoP, tetragonalArithmeticOffsets, h0]⟩
    · exact ⟨true, by simp [orthoI, tetragonalArithmeticOffsets, orthoIndexedResidue,
        show (![0,0,0] : Parity) = 0 from h0]⟩
  obtain ⟨body, hBody⟩ := hOff
  rw [hBody] at hGrid
  exact ⟨body, tetragonal_arithmetic_model_of_conventional_frame L F body _ _ hGram hGrid hCard⟩

private lemma tetragonal_offsets_axial (b : Bool) : AxialCenteringOffsets (tetragonalArithmeticOffsets b) := by
  cases b
  · exact Or.inl rfl
  · refine Or.inr ⟨![1,1,1], rfl, rfl, ?_⟩
    intro h
    have he := congrFun h 0
    norm_num [Pi.single_apply] at he

private lemma tetragonal_offsets_primitive_iff (b : Bool) :
    tetragonalArithmeticOffsets b = ({0} : Set Parity) ↔ b = false := by
  cases b
  · simp [tetragonalArithmeticOffsets]
  · constructor
    · intro h
      have he : (![1,1,1] : Parity) ∈ tetragonalArithmeticOffsets true := by simp [tetragonalArithmeticOffsets]
      have hz : (![1,1,1] : Parity) = 0 := Set.mem_singleton_iff.mp (h ▸ he)
      have hu := congrFun hz 0
      norm_num at hu
    · simp

/-- Two actual tetragonal lattices with aligned models are arithmetically
equivalent precisely when both are primitive or both are body-centred. -/
theorem actual_tetragonal_arithmetic_iff_model (L K : Submodule ℤ E3) (i j : Bool)
    (hi : ActualTetragonalArithmeticModel L i) (hj : ActualTetragonalArithmeticModel K j) :
    ActualLatticeArithmeticEquiv L K ↔ i = j := by
  obtain ⟨p, hp, hP⟩ := hi
  obtain ⟨q, hq, hQ⟩ := hj
  constructor
  · intro h
    have hN := (actual_lattice_arithmetic_equiv_in_frames L K p q _ _ _ _ hp hq hP hQ).mp h
    obtain ⟨A, hA, hGrid, hConj⟩ := (linear_lattice_arithmetic_equiv_matrix_iff _ _ _ _).mp hN
    have h := axial_arithmetic_centering_primitive_iff 14 (Or.inr rfl) _ _
      (tetragonal_offsets_axial i) (tetragonal_offsets_axial j) A hA hConj hGrid
    rw [tetragonal_offsets_primitive_iff, tetragonal_offsets_primitive_iff] at h
    cases i <;> cases j <;> simp_all
  · rintro rfl
    exact actual_lattice_arithmetic_equiv_of_same_frame_model L K p q _ _ hp hq hP hQ

/-- The primitive/body-centred arithmetic label of an actual order-sixteen lattice
is unique. -/
theorem actual_tetragonal_arithmetic_model_existsUnique (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 16) :
    ∃! k : Bool, ActualTetragonalArithmeticModel (Submodule.span ℤ (Set.range b)) k := by
  let L := Submodule.span ℤ (Set.range b)
  obtain ⟨k, hk⟩ := actual_tetragonal_arithmetic_model_of_order16 b hCard
  refine ⟨k, hk, fun j hj => (actual_tetragonal_arithmetic_iff_model L L j k hj hk).mp ?_⟩
  refine ⟨LinearEquiv.refl ℝ E3, Set.image_id _, ?_⟩
  have hId : conjugatedLatticeAction (LinearEquiv.refl ℝ E3) = id := rfl
  rw [hId, Set.image_id]

end Coelestis.SolidState
