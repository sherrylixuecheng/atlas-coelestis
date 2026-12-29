import Coelestis.SolidState.ConventionalFrameHolohedryAssembly
import Coelestis.SolidState.MonoclinicConventionalCellAssembly
import Coelestis.SolidState.AxialArithmeticCenteringAssembly

/-!
# Actual monoclinic arithmetic classification (SS-11)

The oblique conventional plane and its perpendicular period give coordinates
for every actual order-four lattice. Changing the common basal sign and the
axial sign independently preserves the metric and both possible grids. The
four lifts therefore align the full `2/m` action in the conventional cell
frame. A basal exchange or integer shear identifies the three presentations
of base centring, while axial projection separates the primitive and
base-centred cases.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Parity" => (Fin 3 → Fin 2)
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- The primitive or canonical base-centred monoclinic half-grid offsets. -/
def monoclinicArithmeticOffsets (base : Bool) : Set Parity :=
  if base then {0, ![1, 0, 1]} else {0}

/-- An actual monoclinic lattice with its canonical grid and the full `2/m` action
in one normalized conventional frame. -/
def ActualMonoclinicArithmeticModel (L : Submodule ℤ E3) (base : Bool) : Prop :=
  ∃ F : V3 ≃ₗ[ℝ] E3, F '' orthoNormalizedGrid (monoclinicArithmeticOffsets base) = (L : Set E3) ∧
    conjugatedLatticeAction F '' matrixLatticeActions (cpgRealSet 4) = actualLatticeActions L

private def monoSignMask (s : Bool × Bool) (i : Fin 3) : Bool :=
  if i = 2 then s.2 else s.1

private def monoSignMatrix (s : Bool × Bool) : Z3 :=
  Matrix.diagonal fun i => if monoSignMask s i then -1 else 1

private lemma monoclinic_table_eq :
    cpgRealSet 4 = Set.range (fun s => cpgCast (monoSignMatrix s)) := by
  have hHex : cpgIsHex 4 = false := by decide +kernel
  have hEmbed (R : Z3) : cpgEmbed (cpgIsHex 4) R = cpgCast R := by simp [cpgEmbed, hHex, cpgBasis]
  have hAll : (cpgElems 4).all (fun R =>
      decide (∃ s : Bool × Bool, monoSignMatrix s = R)) = true := by decide +kernel
  have hSigns : ∀ s : Bool × Bool, monoSignMatrix s ∈ cpgElems 4 := by decide +kernel
  rw [cpgRealSet, cpgRealFinset, Finset.coe_image]
  ext R
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨s, hs⟩ := of_decide_eq_true (List.all_eq_true.mp hAll Q (List.mem_toFinset.mp hQ))
    exact ⟨s, (congrArg cpgCast hs).trans (hEmbed Q).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨monoSignMatrix s, List.mem_toFinset.mpr (hSigns s), hEmbed _⟩

private lemma mono_sign_action (s : Bool × Bool) (x : V3) :
    cpgCast (monoSignMatrix s) *ᵥ x = orthoSign (monoSignMask s) x := by
  have h : cpgCast (monoSignMatrix s) = Matrix.diagonal (fun i => if monoSignMask s i then -1 else 1) := by
    ext i j
    by_cases hij : i = j <;> cases hs : monoSignMask s i <;>
      simp [monoSignMatrix, cpgCast_apply, Matrix.diagonal_apply, hij, hs]
  rw [h]
  funext i
  rw [Matrix.mulVec_diagonal]
  cases hs : monoSignMask s i <;> simp [orthoSign, hs]

private lemma monoclinic_table_actions :
    matrixLatticeActions (cpgRealSet 4) = Set.range (fun s => orthoSign (monoSignMask s)) := by
  rw [monoclinic_table_eq]
  ext f
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, funext fun x => (mono_sign_action s x).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨cpgCast (monoSignMatrix s), ⟨s, rfl⟩, funext (mono_sign_action s)⟩

private def basalAxialSplit : V3 ≃ₗ[ℝ] (V2 × ℝ) where
  toFun x := (![x 0, x 1], x 2)
  invFun x := ![x.1 0, x.1 1, x.2]
  left_inv x := funext fun i => by fin_cases i <;> rfl
  right_inv x := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  map_add' x y := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  map_smul' c x := Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl

private noncomputable def obliqueConventionalChange (e : Module.Basis (Fin 2) ℝ V2)
    (c : ℝ) (hc : 0 < c) : V3 ≃ₗ[ℝ] V3 :=
  (basalAxialSplit.trans (e.equivFun.symm.prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ c hc.ne'))).trans basalAxialSplit.symm

private lemma obliqueConventionalChange_apply (e : Module.Basis (Fin 2) ℝ V2)
    (c : ℝ) (hc : 0 < c) (x : V3) :
    obliqueConventionalChange e c hc x =
      ![(e.equivFun.symm ![x 0, x 1]) 0, (e.equivFun.symm ![x 0, x 1]) 1, c * x 2] := rfl

private noncomputable def monoPhysicalFrame (P : M3) (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (e : Module.Basis (Fin 2) ℝ V2) (c : ℝ) (hc : 0 < c) : V3 ≃ₗ[ℝ] E3 :=
  (obliqueConventionalChange e c hc).trans
    (({ Pᵀ.mulVecLin with
        invFun := fun x => P *ᵥ x
        left_inv := fun x => by
          change P *ᵥ (Pᵀ *ᵥ x) = x
          rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP,
            Matrix.one_mulVec]
        right_inv := fun x => by
          change Pᵀ *ᵥ (P *ᵥ x) = x
          rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP,
            Matrix.one_mulVec] } : V3 ≃ₗ[ℝ] V3).trans (cartesian).equivFun.symm)

private lemma monoPhysicalFrame_apply (P : M3) (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (e : Module.Basis (Fin 2) ℝ V2) (c : ℝ) (hc : 0 < c) (x : V3) :
    monoPhysicalFrame P hP e c hc x = monoclinicPlacedPoint P e c (x 0, x 1, x 2) := by
  have hBasal : e.equivFun.symm ![x 0, x 1] = x 0 • e 0 + x 1 • e 1 := by
    rw [e.equivFun_symm_apply, Fin.sum_univ_two]
    rfl
  change (cartesian).equivFun.symm (Pᵀ *ᵥ (obliqueConventionalChange e c hc x)) = _
  rw [obliqueConventionalChange_apply, hBasal]
  rfl

private lemma monoPhysicalFrame_gram (P : M3) (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (e : Module.Basis (Fin 2) ℝ V2) (c : ℝ) (hc : 0 < c) (x y : V3) :
    ⟪monoPhysicalFrame P hP e c hc x, monoPhysicalFrame P hP e c hc y⟫ =
      obliqueConventionalChange e c hc x ⬝ᵥ obliqueConventionalChange e c hc y := by
  have hCoord : (cartesian).equivFun = WithLp.linearEquiv 2 ℝ V3 := by
    rw [OrthonormalBasis.coe_toBasis_repr]
    apply LinearEquiv.ext
    intro z
    funext i
    rfl
  have hOfLp (v : V3) : (monoPhysicalFrame P hP e c hc v).ofLp =
      Pᵀ *ᵥ (obliqueConventionalChange e c hc v) := by
    change ((cartesian).equivFun.symm (Pᵀ *ᵥ (obliqueConventionalChange e c hc v))).ofLp = _
    rw [hCoord]
    rfl
  have hDot (u v : E3) : ⟪u, v⟫ = v.ofLp ⬝ᵥ u.ofLp := by
    simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
  rw [hDot, hOfLp, hOfLp, ← Matrix.dotProduct_transpose_mulVec,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP, Matrix.one_mulVec]

private lemma mono_oblique_commute (e : Module.Basis (Fin 2) ℝ V2) (c : ℝ) (hc : 0 < c)
    (s : Bool × Bool) (x : V3) :
    obliqueConventionalChange e c hc (orthoSign (monoSignMask s) x) =
      orthoSign (monoSignMask s) (obliqueConventionalChange e c hc x) := by
  rcases s with ⟨b, a⟩
  have hPair : (![orthoSign (monoSignMask (b, a)) x 0,
      orthoSign (monoSignMask (b, a)) x 1] : V2) = if b then -![x 0, x 1] else ![x 0, x 1] := by
    funext i
    cases b <;> fin_cases i <;> rfl
  have hImage : e.equivFun.symm ![orthoSign (monoSignMask (b, a)) x 0,
      orthoSign (monoSignMask (b, a)) x 1] =
      if b then -e.equivFun.symm ![x 0, x 1] else e.equivFun.symm ![x 0, x 1] := by
    rw [hPair]
    cases b <;> simp [add_comm]
  rw [obliqueConventionalChange_apply, hImage, obliqueConventionalChange_apply]
  funext i
  fin_cases i <;> cases b <;> cases a <;> simp [orthoSign, monoSignMask]

private lemma mono_sign_metric (P : M3) (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (e : Module.Basis (Fin 2) ℝ V2) (c : ℝ) (hc : 0 < c) (s : Bool × Bool) (x y : V3) :
    ⟪monoPhysicalFrame P hP e c hc (cpgCast (monoSignMatrix s) *ᵥ x),
      monoPhysicalFrame P hP e c hc (cpgCast (monoSignMatrix s) *ᵥ y)⟫ =
    ⟪monoPhysicalFrame P hP e c hc x, monoPhysicalFrame P hP e c hc y⟫ := by
  rw [monoPhysicalFrame_gram, monoPhysicalFrame_gram, mono_sign_action, mono_sign_action,
    mono_oblique_commute, mono_oblique_commute]
  apply Finset.sum_congr rfl
  intro i _
  cases hs : monoSignMask s i <;> simp [orthoSign, hs]

private def monoBasalSwap : V3 ≃ₗ[ℝ] V3 where
  toFun x := ![x 1, x 0, x 2]
  invFun x := ![x 1, x 0, x 2]
  left_inv _ := funext fun i => by fin_cases i <;> rfl
  right_inv _ := funext fun i => by fin_cases i <;> rfl
  map_add' _ _ := funext fun i => by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i => by fin_cases i <;> rfl

private def monoBasalShear : V3 ≃ₗ[ℝ] V3 where
  toFun x := ![x 0, x 1 + x 0, x 2]
  invFun x := ![x 0, x 1 - x 0, x 2]
  left_inv x := funext fun i => by fin_cases i <;> simp
  right_inv x := funext fun i => by fin_cases i <;> simp
  map_add' x y := funext fun i => by
    fin_cases i
    · rfl
    · change (x 1 + y 1) + (x 0 + y 0) = (x 1 + x 0) + (y 1 + y 0)
      ring
    · rfl
  map_smul' a x := funext fun i => by
    fin_cases i
    · rfl
    · change a * x 1 + a * x 0 = a * (x 1 + x 0)
      ring
    · rfl

private lemma mono_swap_grid :
    monoBasalSwap '' orthoNormalizedGrid ({0, ![0,1,1]} : Set Parity) =
      orthoNormalizedGrid (monoclinicArithmeticOffsets true) := by
  have he : (monoBasalSwap : V3 → V3) = fun x => x ∘ (Equiv.swap (0 : Fin 3) 1).symm := by
    funext x i
    fin_cases i <;> simp [monoBasalSwap, Equiv.swap_apply_def]
  have h0 : ((0 : Parity) ∘ (Equiv.swap (0 : Fin 3) 1).symm) = 0 := rfl
  have hC : ((![0,1,1] : Parity) ∘ (Equiv.swap (0 : Fin 3) 1).symm) = ![1,0,1] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [he, normalized_half_grid_permutation_image]
  simp [monoclinicArithmeticOffsets, Set.image_insert_eq, Set.image_singleton, h0, hC]

private lemma mono_shear_grid :
    monoBasalShear '' orthoNormalizedGrid ({0, ![1,1,1]} : Set Parity) =
      orthoNormalizedGrid (monoclinicArithmeticOffsets true) := by
  ext y
  simp only [monoclinicArithmeticOffsets, ite_true]
  constructor
  · rintro ⟨x, ⟨n, u, hu, hx⟩, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · refine ⟨![n 0, n 1 + n 0, n 2], 0, by simp, fun i => ?_⟩
      fin_cases i <;> simp [monoBasalShear, hx, orthoHalf]
    · refine ⟨![n 0, n 1 + n 0 + 1, n 2], ![1,0,1], by simp, fun i => ?_⟩
      fin_cases i <;> norm_num [monoBasalShear, hx, orthoHalf] <;> ring
  · rintro ⟨n, u, hu, hy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    refine ⟨monoBasalShear.symm y, ?_, monoBasalShear.apply_symm_apply y⟩
    rcases hu with rfl | rfl
    · refine ⟨![n 0, n 1 - n 0, n 2], 0, by simp, fun i => ?_⟩
      fin_cases i <;> simp [monoBasalShear, hy, orthoHalf]
    · refine ⟨![n 0, n 1 - n 0 - 1, n 2], ![1,1,1], by simp, fun i => ?_⟩
      fin_cases i <;> norm_num [monoBasalShear, hy, orthoHalf] <;> ring

private lemma mono_reindex_actions (e : V3 ≃ₗ[ℝ] V3)
    (he : ∀ (s : Bool × Bool) (x : V3), e (orthoSign (monoSignMask s) x) =
      orthoSign (monoSignMask s) (e x)) :
    conjugatedLatticeAction e '' matrixLatticeActions (cpgRealSet 4) =
      matrixLatticeActions (cpgRealSet 4) := by
  rw [monoclinic_table_actions]
  have hc (s : Bool × Bool) :
      conjugatedLatticeAction e (orthoSign (monoSignMask s)) = orthoSign (monoSignMask s) := by
    funext x
    change e (orthoSign (monoSignMask s) (e.symm x)) = _
    rw [he, e.apply_symm_apply]
  ext f
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, (hc s).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, hc s⟩

private lemma mono_canonical_reindex (S : Set OrthoParity)
    (hS : S = orthoP ∨ S = {0, (1, 0, 1)} ∨ S = {0, (0, 1, 1)} ∨ S = {0, (1, 1, 1)}) :
    ∃ (base : Bool) (F : V3 ≃ₗ[ℝ] V3),
      F '' orthoNormalizedGrid (orthoIndexedResidue '' S) =
        orthoNormalizedGrid (monoclinicArithmeticOffsets base) ∧
      conjugatedLatticeAction F '' matrixLatticeActions (cpgRealSet 4) = matrixLatticeActions (cpgRealSet 4) := by
  have h0 : orthoIndexedResidue (0 : OrthoParity) = 0 := by funext i; fin_cases i <;> rfl
  have hRefl : ((LinearEquiv.refl ℝ V3) : V3 → V3) = id := rfl
  rcases hS with rfl | rfl | rfl | rfl
  · use false, LinearEquiv.refl ℝ V3
    constructor
    · rw [hRefl, Set.image_id]
      simp [orthoP, monoclinicArithmeticOffsets, h0]
    · exact mono_reindex_actions _ (fun _ _ => rfl)
  · use true, LinearEquiv.refl ℝ V3
    constructor
    · rw [hRefl, Set.image_id]
      simp [monoclinicArithmeticOffsets, Set.image_insert_eq, Set.image_singleton, h0] <;> rfl
    · exact mono_reindex_actions _ (fun _ _ => rfl)
  · use true, monoBasalSwap
    constructor
    · rw [Set.image_insert_eq, Set.image_singleton, h0]
      exact mono_swap_grid
    · refine mono_reindex_actions _ (fun s x => ?_)
      funext i
      fin_cases i <;> rfl
  · use true, monoBasalShear
    constructor
    · rw [Set.image_insert_eq, Set.image_singleton, h0]
      exact mono_shear_grid
    · refine mono_reindex_actions _ (fun s x => ?_)
      funext i
      fin_cases i <;> cases hs : s.1 <;> simp [monoBasalShear, orthoSign, monoSignMask, hs, add_comm]

/-- An actual order-four lattice has a canonical primitive or base-centred model
in which the entire monoclinic point group acts in the same conventional frame. -/
theorem actual_monoclinic_arithmetic_model_of_order4 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 4) :
    ∃ base : Bool, ActualMonoclinicArithmeticModel (Submodule.span ℤ (Set.range b)) base := by
  let L := Submodule.span ℤ (Set.range b)
  obtain ⟨P, e, c, S, hP, hc, hS, hGrid⟩ := monoclinic_conventional_cell_of_order4 b hCard
  let F := monoPhysicalFrame P hP e c hc
  have hF (x : V3) : F x = monoclinicPlacedPoint P e c (x 0, x 1, x 2) :=
    monoPhysicalFrame_apply P hP e c hc x
  have hGrid' : F '' orthoNormalizedGrid (orthoIndexedResidue '' S) = (L : Set E3) := by
    rw [hGrid]
    ext y
    constructor
    · rintro ⟨x, ⟨n, _, ⟨u, hu, rfl⟩, he⟩, rfl⟩
      exact ⟨(x 0, x 1, x 2), ⟨n 0, n 1, n 2, u, hu, he 0, he 1, he 2⟩, (hF x).symm⟩
    · rintro ⟨⟨x, y, z⟩, ⟨i, j, k, u, hu, h0, h1, h2⟩, rfl⟩
      refine ⟨![x, y, z], ⟨![i, j, k], orthoIndexedResidue u, ⟨u, hu, rfl⟩, ?_⟩, ?_⟩
      · intro l
        fin_cases l
        · exact h0
        · exact h1
        · exact h2
      · exact hF _
  have : Finite (LatticeIsometry L) :=
    Nat.finite_of_card_ne_zero (by change Nat.card (LatticeIsometry L) = 4 at hCard; omega)
  have hActions : conjugatedLatticeAction F '' matrixLatticeActions (cpgRealSet 4) =
      actualLatticeActions L := by
    apply conventional_grid_actions_of_holohedry_order L F _ _ hGrid'
    · rw [monoclinic_table_eq]
      rintro _ ⟨s, rfl⟩
      simp only [mono_sign_action, normalized_half_grid_sign_image]
    · rw [monoclinic_table_eq]
      rintro _ ⟨s, rfl⟩
      exact mono_sign_metric P hP e c hc s
    · rw [cpgRealSet, Set.ncard_coe_finset, cpgRealFinset_card, hCard]
      decide +kernel
  obtain ⟨base, a, hA, hAG⟩ := mono_canonical_reindex S hS
  let F' := a.symm.trans F
  refine ⟨base, F', ?_, ?_⟩
  · change F' '' orthoNormalizedGrid (monoclinicArithmeticOffsets base) = (L : Set E3)
    rw [← hA, Set.image_image]
    simp only [F', LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hGrid']
  · have hAct : conjugatedLatticeAction F' ∘ conjugatedLatticeAction a = conjugatedLatticeAction F := by
      funext g x
      simp [F', conjugatedLatticeAction]
    rw [← hAG, Set.image_image]
    change (conjugatedLatticeAction F' ∘ conjugatedLatticeAction a) ''
        matrixLatticeActions (cpgRealSet 4) = actualLatticeActions L
    rw [hAct, hActions]

private lemma monoclinic_offsets_axial (b : Bool) : AxialCenteringOffsets (monoclinicArithmeticOffsets b) := by
  cases b
  · exact Or.inl rfl
  · refine Or.inr ⟨![1,0,1], rfl, rfl, ?_⟩
    intro h
    have he := congrFun h 0
    norm_num [Pi.single_apply] at he

private lemma monoclinic_offsets_primitive_iff (b : Bool) :
    monoclinicArithmeticOffsets b = ({0} : Set Parity) ↔ b = false := by
  cases b
  · simp [monoclinicArithmeticOffsets]
  · constructor
    · intro h
      have he : (![1,0,1] : Parity) ∈ monoclinicArithmeticOffsets true := by simp [monoclinicArithmeticOffsets]
      have hz : (![1,0,1] : Parity) = 0 := Set.mem_singleton_iff.mp (h ▸ he)
      have hu := congrFun hz 0
      norm_num at hu
    · simp

/-- Canonical actual monoclinic models are arithmetically equivalent precisely when
they are both primitive or both base-centred. -/
theorem actual_monoclinic_arithmetic_iff_model (L K : Submodule ℤ E3) (i j : Bool)
    (hi : ActualMonoclinicArithmeticModel L i) (hj : ActualMonoclinicArithmeticModel K j) :
    ActualLatticeArithmeticEquiv L K ↔ i = j := by
  obtain ⟨p, hp, hP⟩ := hi
  obtain ⟨q, hq, hQ⟩ := hj
  constructor
  · intro h
    have hN := (actual_lattice_arithmetic_equiv_in_frames L K p q _ _ _ _ hp hq hP hQ).mp h
    obtain ⟨A, hA, hGrid, hConj⟩ := (linear_lattice_arithmetic_equiv_matrix_iff _ _ _ _).mp hN
    have h := axial_arithmetic_centering_primitive_iff 4 (Or.inl rfl) _ _
      (monoclinic_offsets_axial i) (monoclinic_offsets_axial j) A hA hConj hGrid
    rw [monoclinic_offsets_primitive_iff, monoclinic_offsets_primitive_iff] at h
    cases i <;> cases j <;> simp_all
  · rintro rfl
    exact actual_lattice_arithmetic_equiv_of_same_frame_model L K p q _ _ hp hq hP hQ

/-- The canonical primitive or base-centred label of an actual order-four lattice is unique. -/
theorem actual_monoclinic_arithmetic_model_existsUnique (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 4) :
    ∃! k : Bool, ActualMonoclinicArithmeticModel (Submodule.span ℤ (Set.range b)) k := by
  let L := Submodule.span ℤ (Set.range b)
  obtain ⟨k, hk⟩ := actual_monoclinic_arithmetic_model_of_order4 b hCard
  refine ⟨k, hk, fun j hj => (actual_monoclinic_arithmetic_iff_model L L j k hj hk).mp ?_⟩
  refine ⟨LinearEquiv.refl ℝ E3, Set.image_id _, ?_⟩
  have hId : conjugatedLatticeAction (LinearEquiv.refl ℝ E3) = id := rfl
  rw [hId, Set.image_id]

end Coelestis.SolidState
