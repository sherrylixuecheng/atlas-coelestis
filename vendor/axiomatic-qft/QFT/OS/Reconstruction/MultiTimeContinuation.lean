import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion
import QFT.OS.Reconstruction.ContinuityAndDerivatives

namespace QFT
open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section Phase2Theme6
open Complex Set

section Phase2CutAndInduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def osBuildPoints (m : ℕ) (x_sp : Fin (m + 1) → Fin 3 → ℝ) (t : Fin m → ℝ) (t₀ : ℝ) :
    Fin (m + 1) → Fin 4 → ℝ :=
  fun i => Fin.cons (t₀ + ∑ j : Fin m with j.val < i.val, t j) (x_sp i)

lemma osBuildPoints_zero_coord (m : ℕ) (x_sp : Fin (m + 1) → Fin 3 → ℝ) (t : Fin m → ℝ)
    (t₀ : ℝ) (i : Fin (m + 1)) :
    osBuildPoints m x_sp t t₀ i 0 = t₀ + ∑ j : Fin m with j.val < i.val, t j := rfl

lemma osBuildPoints_spatialPart (m : ℕ) (x_sp : Fin (m + 1) → Fin 3 → ℝ) (t : Fin m → ℝ)
    (t₀ : ℝ) (i : Fin (m + 1)) :
    spatialPart (osBuildPoints m x_sp t t₀ i) = x_sp i := by
  ext μ
  rfl

lemma osBuildPoints_time_diff (m : ℕ) (x_sp : Fin (m + 1) → Fin 3 → ℝ) (t : Fin m → ℝ)
    (t₀ : ℝ) (k : Fin m) :
    osBuildPoints m x_sp t t₀ ⟨k.val + 1, by omega⟩ 0 -
      osBuildPoints m x_sp t t₀ ⟨k.val, by omega⟩ 0 = t k := by
  simp only [osBuildPoints_zero_coord]
  have h_filt : (Finset.univ.filter fun j : Fin m => j.val < k.val + 1) =
      insert k (Finset.univ.filter fun j : Fin m => j.val < k.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hk_not : k ∉ (Finset.univ.filter fun j : Fin m => j.val < k.val) := by
    simp
  rw [h_filt, Finset.sum_insert hk_not]
  ring

lemma osBuildPoints_mem_orderedEuclidN (m : ℕ) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, 0 < t j) (t₀ : ℝ) :
    osBuildPoints m x_sp t t₀ ∈ orderedEuclidN (m + 1) := by
  intro i hi
  have hdiff := osBuildPoints_time_diff m x_sp t t₀ ⟨i.val, by omega⟩
  have hpos := ht ⟨i.val, by omega⟩
  linarith

lemma osBuildPoints_mem_posOrderedEuclidN (m : ℕ) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, 0 < t j) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    osBuildPoints m x_sp t t₀ ∈ posOrderedEuclidN (m + 1) := by
  refine ⟨fun i => ?_, osBuildPoints_mem_orderedEuclidN m x_sp ht t₀⟩
  rw [osBuildPoints_zero_coord]
  have hsum : 0 ≤ ∑ j : Fin m with j.val < i.val, t j :=
    Finset.sum_nonneg fun j _ => (ht j).le
  linarith

lemma osBuildPoints_shift_eq (m : ℕ) (x_sp : Fin (m + 1) → Fin 3 → ℝ) (t : Fin m → ℝ)
    (t₀ a : ℝ) :
    (fun i => osBuildPoints m x_sp t t₀ i + euclidTimeVec a) =
      osBuildPoints m x_sp t (t₀ + a) := by
  ext i μ
  refine Fin.cases ?_ (fun ν => ?_) μ
  · simp only [Pi.add_apply, osBuildPoints_zero_coord, euclidTimeVec, ↓reduceIte]
    ring
  · simp [osBuildPoints, euclidTimeVec]

lemma osBuildPoints_eq_of_ordered {m : ℕ} {x : Fin (m + 1) → Fin 4 → ℝ} :
    osBuildPoints m (fun i => spatialPart (x i))
      (fun k : Fin m => x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0) (x 0 0) = x := by
  ext i μ
  refine Fin.cases ?_ (fun ν => ?_) μ
  · simp only [osBuildPoints_zero_coord]
    rcases i with ⟨k, hk⟩
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hk' : k < m + 1 := by omega
      have h_filt : (Finset.univ.filter fun j : Fin m => j.val < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter fun j : Fin m => j.val < k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have h_not : (⟨k, by omega⟩ : Fin m) ∉ (Finset.univ.filter fun j : Fin m => j.val < k) := by
        simp
      rw [h_filt, Finset.sum_insert h_not]
      have h_prev := ih hk'
      linarith
  · rfl

lemma schwinger_osBuildPoints_shift {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι} (hOS : OSAxioms R S η 𝒮)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, 0 < t j) (t₀ t₁ : ℝ) :
    𝒮 (m + 1) α (osBuildPoints m x_sp t t₁) = 𝒮 (m + 1) α (osBuildPoints m x_sp t t₀) := by
  have h_eq : osBuildPoints m x_sp t t₁ =
      fun i => osBuildPoints m x_sp t t₀ i + euclidTimeVec (t₁ - t₀) := by
    rw [osBuildPoints_shift_eq]
    congr 1; ring
  rw [h_eq]
  exact hOS.os1_translation (m + 1) α (osBuildPoints m x_sp t t₀)
    (osBuildPoints_mem_orderedEuclidN m x_sp ht t₀) (euclidTimeVec (t₁ - t₀))

lemma osConcatPoint_osBuildPoints_eq_shift (L R : ℕ) (hL : 0 < L) (hR : 0 < R)
    (x_sp_L : Fin L → Fin 3 → ℝ) (t_L : Fin (L - 1) → ℝ) (ε_L : ℝ)
    (x_sp_R : Fin R → Fin 3 → ℝ) (t_R : Fin (R - 1) → ℝ) (ε_R : ℝ) :
    let xL : Fin L → Fin 4 → ℝ :=
      osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega)) t_L ε_L ∘ finCongr (by omega)
    let xR : Fin R → Fin 4 → ℝ :=
      osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) t_R ε_R ∘ finCongr (by omega)
    let x_sp_all : Fin (L + R) → Fin 3 → ℝ :=
      Fin.append (x_sp_L ∘ Fin.rev) x_sp_R
    let t_all : Fin (L + R - 1) → ℝ := fun k =>
      if hkL : k.val < L - 1 then t_L ⟨L - 2 - k.val, by omega⟩
      else if hkM : k.val = L - 1 then ε_L + ε_R
      else t_R ⟨k.val - L, by omega⟩
    let t0_all : ℝ := -(ε_L + ∑ j : Fin (L - 1), t_L j)
    osConcatPoint L R xL xR =
      osBuildPoints (L + R - 1) (x_sp_all ∘ finCongr (by omega)) t_all t0_all ∘
        finCongr (by omega) := by
  intro xL xR x_sp_all t_all t0_all
  ext i μ
  refine Fin.cases ?_ (fun ν => ?_) μ
  · simp only [Function.comp_apply, osBuildPoints_zero_coord]
    by_cases hi : i.val < L
    · have hi_eq : i = Fin.castAdd R ⟨i.val, hi⟩ := by ext; rfl
      rw [hi_eq, osConcatPoint_castAdd]
      simp only [euclidTimeReflect, ↓reduceIte, Function.comp_apply, xL,
        osBuildPoints_zero_coord, finCongr_apply, Fin.val_cast, Fin.val_rev]
      have h_split : (∑ j : Fin (L - 1), t_L j) =
          (∑ j : Fin (L - 1) with j.val < L - 1 - i.val, t_L j) +
            (∑ j : Fin (L - 1) with L - 1 - i.val ≤ j.val, t_L j) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (L - 1) => j.val <
          L - 1 - i.val)]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp
      have h_bij : (∑ j : Fin (L + R - 1) with j.val < i.val, t_all j) =
          ∑ j : Fin (L - 1) with L - 1 - i.val ≤ j.val, t_L j := by
        refine Finset.sum_bij (fun (j : Fin (L + R - 1)) hj =>
          (⟨L - 2 - j.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            omega⟩ : Fin (L - 1))) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          omega
        · intro j₁ hj₁ j₂ hj₂ h_eq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          simp only [Fin.mk.injEq] at h_eq
          ext; omega
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨⟨L - 2 - b.val, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · ext; dsimp; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          dsimp only [t_all]
          rw [dite_eq_left (by omega)]
      simp only [Fin.val_castAdd, t0_all] at h_bij ⊢
      have h_f1 : (∑ j : Fin (L - 1) with j.val < L - (i.val + 1), t_L j) =
          ∑ j : Fin (L - 1) with j.val < L - 1 - i.val, t_L j := by
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [h_f1, h_bij, h_split]
      ring
    · have hi_ge : L ≤ i.val := by omega
      have hi_eq : i = Fin.natAdd L ⟨i.val - L, by omega⟩ := by ext; dsimp; omega
      rw [hi_eq, osConcatPoint_natAdd]
      simp only [Function.comp_apply, xR, osBuildPoints_zero_coord, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd, t0_all]
      have h_part : (Finset.univ.filter fun j : Fin (L + R - 1) => j.val < L + (i.val - L)) =
          (Finset.univ.filter fun j : Fin (L + R - 1) => j.val < L - 1) ∪
          insert ⟨L - 1, by omega⟩
            (Finset.univ.filter fun j : Fin (L + R - 1) => L ≤
              j.val ∧ j.val < L + (i.val - L)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Fin.ext_iff]
        omega
      have h_disj1 : Disjoint (Finset.univ.filter fun j : Fin (L + R - 1) => j.val < L - 1)
          (insert ⟨L - 1, by omega⟩
            (Finset.univ.filter fun j : Fin (L + R - 1) => L ≤
              j.val ∧ j.val < L + (i.val - L))) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff] at hj1 hj2
        omega
      have h_not_m : (⟨L - 1, by omega⟩ : Fin (L + R - 1)) ∉
          (Finset.univ.filter fun j : Fin (L + R - 1) => L ≤ j.val ∧ j.val < L + (i.val - L)) := by
        simp; omega
      rw [h_part, Finset.sum_union h_disj1, Finset.sum_insert h_not_m]
      have h_sumL : (∑ j : Fin (L + R - 1) with j.val < L - 1, t_all j) =
          ∑ j : Fin (L - 1), t_L j := by
        refine Finset.sum_bij (fun (j : Fin (L + R - 1)) hj =>
          (⟨L - 2 - j.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            omega⟩ : Fin (L - 1))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h_eq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          simp only [Fin.mk.injEq] at h_eq
          ext; omega
        · intro b _
          refine ⟨⟨L - 2 - b.val, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · ext; dsimp; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          dsimp only [t_all]
          rw [dite_eq_left hj]
      have h_mid : t_all ⟨L - 1, by omega⟩ = ε_L + ε_R := by
        dsimp only [t_all]
        rw [dite_eq_right (by omega), dite_eq_left rfl]
      have h_sumR : (∑ j : Fin (L + R - 1) with L ≤ j.val ∧ j.val < L + (i.val - L), t_all j) =
          ∑ j : Fin (R - 1) with j.val < i.val - L, t_R j := by
        refine Finset.sum_bij (fun (j : Fin (L + R - 1)) hj =>
          (⟨j.val - L, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            omega⟩ : Fin (R - 1))) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          omega
        · intro j₁ hj₁ j₂ hj₂ h_eq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          simp only [Fin.mk.injEq] at h_eq
          ext; omega
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨⟨L + b.val, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · ext; dsimp; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          dsimp only [t_all]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      rw [h_sumL, h_mid, h_sumR]
      ring
  · by_cases hi : i.val < L
    · have hi_eq : i = Fin.castAdd R ⟨i.val, hi⟩ := by ext; rfl
      simp only [Function.comp_apply, osBuildPoints, Fin.cons_succ, finCongr_apply, x_sp_all]
      have h_rhs : Fin.cast (by omega : L + R - 1 + 1 = L + R)
          (Fin.cast (by omega : L + R = L + R - 1 + 1) i) = Fin.castAdd R ⟨i.val, hi⟩ := by
        ext; exact congrArg Fin.val hi_eq
      rw [h_rhs, Fin.append_left]
      conv_lhs => rw [hi_eq]
      rw [osConcatPoint_castAdd]
      simp [euclidTimeReflect, osBuildPoints, xL]
    · have hi_eq : i = Fin.natAdd L ⟨i.val - L, by omega⟩ := by ext; dsimp; omega
      simp only [Function.comp_apply, osBuildPoints, Fin.cons_succ, finCongr_apply, x_sp_all]
      have h_rhs : Fin.cast (by omega : L + R - 1 + 1 = L + R)
          (Fin.cast (by omega : L + R = L + R - 1 + 1) i) = Fin.natAdd L ⟨i.val - L, by omega⟩ := by
        ext; exact congrArg Fin.val hi_eq
      rw [h_rhs, Fin.append_right]
      conv_lhs => rw [hi_eq]
      rw [osConcatPoint_natAdd]
      simp [osBuildPoints, xR]

lemma inner_osLeftState_osContractionSemigroup_osBasis_eq_schwinger
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hcontr : OSContractionCondition hOS.toReflectionPositiveData)
    (m : ℕ) (r : Fin m) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, 0 < t j) {ε : ℝ} (hε : 0 < ε) (hr : 2 * ε < t r) :
    let L : ℕ := r.val + 1
    let R : ℕ := m - r.val
    let α_L : Fin L → ι := fun j => α ⟨r.val - j.val, by omega⟩
    let α_R : Fin R → ι := fun j => α ⟨r.val + 1 + j.val, by omega⟩
    let x_sp_L : Fin L → Fin 3 → ℝ := fun j => x_sp ⟨r.val - j.val, by omega⟩
    let x_sp_R : Fin R → Fin 3 → ℝ := fun j => x_sp ⟨r.val + 1 + j.val, by omega⟩
    let t_L : Fin (L - 1) → ℝ := fun j => t ⟨r.val - 1 - j.val, by omega⟩
    let t_R : Fin (R - 1) → ℝ := fun j => t ⟨r.val + 1 + j.val, by omega⟩
    let xL : posOrderedEuclidN L :=
      ⟨osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega)) t_L ε ∘ finCongr (by omega), by
        have h_mem := osBuildPoints_mem_posOrderedEuclidN (L - 1) (x_sp_L ∘ finCongr (by omega))
          (fun j => ht ⟨r.val - 1 - j.val, by omega⟩) hε
        refine ⟨fun i => h_mem.1 _, fun i hi => h_mem.2 _ (by dsimp; omega)⟩⟩
    let xR : posOrderedEuclidN R :=
      ⟨osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) t_R ε ∘ finCongr (by omega), by
        have h_mem := osBuildPoints_mem_posOrderedEuclidN (R - 1) (x_sp_R ∘ finCongr (by omega))
          (fun j => ht ⟨r.val + 1 + j.val, by omega⟩) hε
        refine ⟨fun i => h_mem.1 _, fun i hi => h_mem.2 _ (by dsimp; omega)⟩⟩
    ⟪osLeftState hOS.toReflectionPositiveData L α_L xL,
      osContractionSemigroupTotal hOS hcontr ((t r - 2 * ε : ℝ) : ℂ)
        (osBasis hOS.toReflectionPositiveData ⟨R, (α_R, xR)⟩)⟫_ℂ =
      𝒮 (m + 1) α (osBuildPoints m x_sp t 0) := by
  intro L R α_L α_R x_sp_L x_sp_R t_L t_R xL xR
  have hs_nonneg : 0 ≤ t r - 2 * ε := by linarith
  have h_semi : osContractionSemigroupTotal hOS hcontr ((t r - 2 * ε : ℝ) : ℂ)
      (osBasis hOS.toReflectionPositiveData ⟨R, (α_R, xR)⟩) =
      osBasis hOS.toReflectionPositiveData
        (osConfigTimeShift (t r - 2 * ε) hs_nonneg ⟨R, (α_R, xR)⟩) := by
    let D := hOS.toReflectionPositiveData
    let htrans : OSTranslationInvariant D.𝒮 := hOS.os1_translation
    let hsmooth : ∀ (n : ℕ) (α : Fin n → ι),
        ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n) := hOS.os0_smooth
    unfold osContractionSemigroupTotal
    rw [canonicalOSHolomorphicSemigroupTotal_real_eq D htrans hcontr hsmooth
      (t r - 2 * ε) hs_nonneg]
    dsimp only [osBasis]
    rw [osContractionSemigroup_toOSHilbert, osTimeShiftLM]
    exact congrArg (toOSHilbert D) (osLiftConfigMap_osBasisPre D _ ⟨R, (α_R, xR)⟩)
  rw [h_semi]
  have h_shift_cfg : osConfigTimeShift (t r - 2 * ε) hs_nonneg ⟨R, (α_R, xR)⟩ =
      ⟨R, (α_R, ⟨osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) t_R (t r - ε) ∘
        finCongr (by omega), by
        have h_mem := osBuildPoints_mem_posOrderedEuclidN (R - 1) (x_sp_R ∘ finCongr (by omega))
          (fun j => ht ⟨r.val + 1 + j.val, by omega⟩) (by linarith : 0 < t r - ε)
        refine ⟨fun i => h_mem.1 _, fun i hi => h_mem.2 _ (by dsimp; omega)⟩⟩)⟩ := by
    dsimp only [osConfigTimeShift]
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    ext i μ
    change (osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) t_R ε (finCongr (by omega) i) +
        euclidTimeVec (t r - 2 * ε)) μ =
        osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) t_R (t r - ε) (finCongr (by omega) i) μ
    have h_sh := osBuildPoints_shift_eq (R - 1) (x_sp_R ∘ finCongr (by omega)) t_R ε (t r - 2 * ε)
    have h_eq : ε + (t r - 2 * ε) = t r - ε := by ring
    rw [h_eq] at h_sh
    exact congrFun (congrFun h_sh (finCongr (by omega) i)) μ
  rw [h_shift_cfg, inner_osLeftState_osBasis]
  have hLR : L + R = m + 1 := by omega
  have h_concat := osConcatPoint_osBuildPoints_eq_shift L R (by omega) (by omega)
    x_sp_L t_L ε x_sp_R t_R (t r - ε)
  dsimp only at h_concat
  rw [h_concat]
  have h_idx : osConcatIdx L R α_L α_R = α ∘ finCongr hLR := by
    ext i
    by_cases hi : i.val < L
    · have hi_eq : i = Fin.castAdd R ⟨i.val, hi⟩ := by ext; rfl
      rw [hi_eq, osConcatIdx_castAdd]
      dsimp only [α_L, Function.comp_apply, finCongr_apply, Fin.rev]
      congr 1; ext; dsimp; omega
    · have hi_eq : i = Fin.natAdd L ⟨i.val - L, by omega⟩ := by ext; dsimp; omega
      rw [hi_eq, osConcatIdx_natAdd]
      dsimp only [α_R, Function.comp_apply, finCongr_apply]
      congr 1
  have h_sp : Fin.append (x_sp_L ∘ Fin.rev) x_sp_R ∘ finCongr (by omega : L + R - 1 + 1 = L + R) =
      x_sp ∘ finCongr (by omega : L + R - 1 + 1 = m + 1) := by
    ext i
    by_cases hi : i.val < L
    · have hi_eq : finCongr (by omega : L + R - 1 + 1 = L + R) i = Fin.castAdd R ⟨i.val, hi⟩ := by
        ext; rfl
      simp only [Function.comp_apply, hi_eq, Fin.append_left]
      dsimp only [x_sp_L, Fin.rev]
      congr 1; ext; dsimp; omega
    · have hi_eq : finCongr (by omega : L + R - 1 + 1 = L + R) i =
          Fin.natAdd L ⟨i.val - L, by omega⟩ := by
        ext; dsimp; omega
      simp only [Function.comp_apply, hi_eq, Fin.append_right]
      dsimp only [x_sp_R]
      congr 1; ext; dsimp; omega
  have h_t : (fun k : Fin (L + R - 1) =>
      if hkL : k.val < L - 1 then t_L ⟨L - 2 - k.val, by omega⟩
      else if hkM : k.val = L - 1 then ε + (t r - ε)
      else t_R ⟨k.val - L, by omega⟩) = t ∘ finCongr (by omega : L + R - 1 = m) := by
    ext k
    by_cases hkL : k.val < L - 1
    · rw [dite_eq_left hkL]
      dsimp only [t_L, Function.comp_apply, finCongr_apply]
      congr 1; ext; dsimp; omega
    · by_cases hkM : k.val = L - 1
      · rw [dite_eq_right hkL, dite_eq_left hkM]
        have hkr : finCongr (by omega : L + R - 1 = m) k = r := by ext; dsimp; omega
        rw [Function.comp_apply, hkr]; ring
      · rw [dite_eq_right hkL, dite_eq_right hkM]
        dsimp only [t_R, Function.comp_apply, finCongr_apply]
        congr 1; ext; dsimp; omega
  rw [h_idx, h_sp, h_t]
  have h_pts : (osBuildPoints (L + R - 1) (x_sp ∘ finCongr (by omega))
        (t ∘ finCongr (by omega)) (-(ε + ∑ j : Fin (L - 1), t_L j)) ∘
        finCongr (by omega : L + R = L + R - 1 + 1)) =
      (osBuildPoints m x_sp t (-(ε + ∑ j : Fin (L - 1), t_L j))) ∘ finCongr hLR := by
    ext i μ
    refine Fin.cases ?_ (fun ν => ?_) μ
    · simp only [Function.comp_apply, osBuildPoints_zero_coord]
      congr 1
      refine Finset.sum_bij (fun (j : Fin (L + R - 1)) _ => finCongr (by omega : L + R - 1 = m) j)
        ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      · intro j₁ _ j₂ _ h; exact (finCongr (by omega : L + R - 1 = m)).injective h
      · intro b hb
        refine ⟨finCongr (by omega : m = L + R - 1) b, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
      · intro j _; rfl
    · rfl
  rw [h_pts]
  change 𝒮 (L + R) (α ∘ finCongr hLR)
      (osBuildPoints m x_sp t (-(ε + ∑ j : Fin (L - 1), t_L j)) ∘ finCongr hLR) =
    𝒮 (m + 1) α (osBuildPoints m x_sp t 0)
  rw [schwinger_congr_n 𝒮 hLR]
  exact schwinger_osBuildPoints_shift hOS m α x_sp ht 0 (-(ε + ∑ j : Fin (L - 1), t_L j))

def osBox {d : ℕ} (θ : ℝ) : Set (Fin d → ℝ) :=
  { y : Fin d → ℝ | ∀ i : Fin d, |y i| < θ }

lemma isOpen_osBox {d : ℕ} (θ : ℝ) : IsOpen (osBox (d := d) θ) := by
  have h_eq : osBox (d := d) θ = ⋂ i : Fin d, { y : Fin d → ℝ | |y i| < θ } := by
    ext y; simp [osBox]
  rw [h_eq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const

lemma convex_osBox {d : ℕ} (θ : ℝ) : Convex ℝ (osBox (d := d) θ) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * y₁ i + b * y₂ i|
      ≤ |a * y₁ i| + |b * y₂ i| := abs_add_le _ _
    _ = a * |y₁ i| + b * |y₂ i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * θ + b * θ := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp only [zero_mul, zero_add] at hab ⊢
          rw [hab, one_mul, one_mul]; exact hy₂ i
        · have h1 : a * |y₁ i| < a * θ := mul_lt_mul_of_pos_left (hy₁ i) ha'
          have h2 : b * |y₂ i| ≤ b * θ := mul_le_mul_of_nonneg_left (hy₂ i).le hb
          linarith
    _ = θ := by rw [← add_mul, hab, one_mul]

lemma osBox_symm {d : ℕ} {θ : ℝ} {y : Fin d → ℝ} (hy : y ∈ osBox θ) : -y ∈ osBox θ := by
  intro i
  simpa [osBox] using hy i

lemma zero_mem_osBox {d : ℕ} {θ : ℝ} (hθ : 0 < θ) : (0 : Fin d → ℝ) ∈ osBox θ := by
  intro i
  simpa [osBox] using hθ

noncomputable def osSubstTimes {m : ℕ} (S : Finset (Fin m)) (t : Fin m → ℝ)
    (u : Fin S.card → ℝ) : Fin m → ℝ :=
  fun j => if h : j ∈ S then u ((S.orderIsoOfFin rfl).symm ⟨j, h⟩) else t j

lemma osSubstTimes_of_notMem {m : ℕ} (S : Finset (Fin m)) (t : Fin m → ℝ)
    (u : Fin S.card → ℝ) {j : Fin m} (hj : j ∉ S) :
    osSubstTimes S t u j = t j :=
  dite_eq_right hj

lemma osSubstTimes_orderEmbOfFin {m : ℕ} (S : Finset (Fin m)) (t : Fin m → ℝ)
    (u : Fin S.card → ℝ) (i : Fin S.card) :
    osSubstTimes S t u (S.orderEmbOfFin rfl i) = u i := by
  dsimp only [osSubstTimes]
  rw [dite_eq_left (S.orderEmbOfFin_mem rfl i)]
  congr 1
  exact (S.orderIsoOfFin rfl).symm_apply_apply i

lemma osSubstTimes_pos {m : ℕ} (S : Finset (Fin m)) {t : Fin m → ℝ}
    (ht : ∀ j ∉ S, 0 < t j) {u : Fin S.card → ℝ} (hu : ∀ i, 0 < u i) :
    ∀ j : Fin m, 0 < osSubstTimes S t u j := by
  intro j
  dsimp only [osSubstTimes]
  split_ifs with h
  · exact hu _
  · exact ht j h

noncomputable def osThetaSeqAvg (prev : ℕ → ℝ) (init : ℝ) : ℕ → ℝ
  | 0 => init
  | p + 1 => (prev p + osThetaSeqAvg prev init p) / 2

noncomputable def osThetaSeq : ℕ → ℕ → ℝ
  | 0 => fun p => Real.pi / 2 - (Real.pi / 4) * (2⁻¹ : ℝ) ^ p
  | 1 => fun p => Real.pi / 2 - (Real.pi / 4) * (2⁻¹ : ℝ) ^ p
  | k + 2 =>
      if k % 2 = 0 then osThetaSeqAvg (osThetaSeq (k + 1)) (Real.pi / (4 * (k + 3) : ℝ))
      else osThetaSeq (k + 1)

lemma osThetaSeq_odd (k p : ℕ) : osThetaSeq (2 * k + 1) p = osThetaSeq (2 * k) p := by
  cases k with
  | zero => rfl
  | succ k =>
    have h_mod : (2 * k + 1) % 2 ≠ 0 := by omega
    change (if (2 * k + 1) % 2 = 0 then _ else osThetaSeq (2 * k + 2)) p = _
    rw [ite_eq_right h_mod]
    have h_eq : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [h_eq]

lemma osThetaSeq_even_zero (k : ℕ) :
    osThetaSeq (2 * k + 2) 0 = Real.pi / (4 * (2 * k + 3) : ℝ) := by
  have h_mod : (2 * k) % 2 = 0 := by omega
  change (if (2 * k) % 2 = 0 then
    osThetaSeqAvg (osThetaSeq (2 * k + 1)) (Real.pi / (4 * ((2 * k : ℕ) + 3) : ℝ)) else _) 0 = _
  rw [ite_eq_left h_mod]
  dsimp [osThetaSeqAvg]
  push_cast
  ring

lemma osThetaSeq_even_succ (k p : ℕ) :
    osThetaSeq (2 * k + 2) (p + 1) =
      (osThetaSeq (2 * k + 1) p + osThetaSeq (2 * k + 2) p) / 2 := by
  have h_mod : (2 * k) % 2 = 0 := by omega
  change (if (2 * k) % 2 = 0 then
    osThetaSeqAvg (osThetaSeq (2 * k + 1)) (Real.pi / (4 * ((2 * k : ℕ) + 3) : ℝ)) else _) (p + 1) =
    (osThetaSeq (2 * k + 1) p + (if (2 * k) % 2 = 0 then
      osThetaSeqAvg (osThetaSeq (2 * k + 1)) (Real.pi / (4 * ((2 * k : ℕ) + 3) : ℝ)) else _) p) / 2
  rw [ite_eq_left h_mod]
  rfl

lemma osThetaSeq_pos (k p : ℕ) : 0 < osThetaSeq k p := by
  induction k generalizing p with
  | zero =>
    dsimp [osThetaSeq]
    have hpow : ((2⁻¹ : ℝ) ^ p) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith [Real.pi_pos]
  | succ k ih =>
    cases k with
    | zero =>
      dsimp [osThetaSeq]
      have hpow : ((2⁻¹ : ℝ) ^ p) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      nlinarith [Real.pi_pos]
    | succ k =>
      dsimp [osThetaSeq]
      split_ifs
      · induction p with
        | zero => dsimp [osThetaSeqAvg]; positivity
        | succ p ihp => dsimp [osThetaSeqAvg]; linarith [ih p, ihp]
      · exact ih p

lemma osThetaSeq_le_zero (k p : ℕ) : osThetaSeq k p ≤ osThetaSeq 0 p := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      dsimp [osThetaSeq]
      split_ifs
      · induction p with
        | zero =>
          dsimp [osThetaSeqAvg]
          have h1 : (12 : ℝ) ≤ 4 * ((k : ℝ) + 3) := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have h2 : Real.pi / (4 * ((k : ℝ) + 3)) ≤ Real.pi / 12 :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h1
          linarith [Real.pi_pos]
        | succ p ihp =>
          dsimp [osThetaSeqAvg]
          have h1 := ih p
          dsimp [osThetaSeq] at h1
          have hmono : osThetaSeq 0 p ≤ osThetaSeq 0 (p + 1) := by
            dsimp [osThetaSeq]
            have hpow : (2⁻¹ : ℝ) ^ (p + 1) ≤ (2⁻¹ : ℝ) ^ p :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ p)
            nlinarith [Real.pi_pos]
          dsimp [osThetaSeq] at hmono
          linarith [h1, ihp, hmono]
      · exact ih p

lemma osThetaSeq_lt_pi_div_two (k p : ℕ) : osThetaSeq k p < Real.pi / 2 := by
  have h1 := osThetaSeq_le_zero k p
  dsimp [osThetaSeq] at h1
  have h2 : 0 < (Real.pi / 4) * (2⁻¹ : ℝ) ^ p := by positivity
  linarith

lemma osThetaSeq_defect_le (k p : ℕ) :
    Real.pi / 2 - osThetaSeq k p ≤ (Real.pi / 2) * ((p + 1 : ℝ) ^ k) * (2⁻¹ : ℝ) ^ p := by
  induction k generalizing p with
  | zero =>
    dsimp [osThetaSeq]
    have hpow : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ p := by positivity
    nlinarith [Real.pi_pos]
  | succ k ih =>
    cases k with
    | zero =>
      dsimp [osThetaSeq]
      have hpow : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ p := by positivity
      have hp1 : (1 : ℝ) ≤ (p + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p]
      simp only [pow_one]
      nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hpow]
    | succ k =>
      dsimp [osThetaSeq]
      split_ifs
      · induction p with
        | zero =>
          dsimp [osThetaSeqAvg]
          have hpos : 0 < Real.pi / (4 * ((k : ℝ) + 3)) := by positivity
          simp only [Nat.cast_zero, zero_add, one_pow, mul_one, pow_zero]
          linarith
        | succ p ihp =>
          dsimp [osThetaSeqAvg]
          have h1 := ih p
          have h2 := ihp
          have h_alg : ((p + 1 : ℝ) ^ (k + 1) + (p + 1 : ℝ) ^ (k + 2)) * (2⁻¹ : ℝ) ^ p / 2 ≤
              ((p + 2 : ℝ) ^ (k + 2)) * (2⁻¹ : ℝ) ^ (p + 1) := by
            have h_pow : (2⁻¹ : ℝ) ^ (p + 1) = (2⁻¹ : ℝ) ^ p / 2 := by
              rw [pow_succ]; ring
            rw [h_pow]
            have h_sum : (p + 1 : ℝ) ^ (k + 1) + (p + 1 : ℝ) ^ (k + 2) =
                (p + 1 : ℝ) ^ (k + 1) * (p + 2 : ℝ) := by
              rw [pow_succ]; ring
            rw [h_sum]
            have h_le : (p + 1 : ℝ) ^ (k + 1) ≤ (p + 2 : ℝ) ^ (k + 1) :=
              pow_le_pow_left₀ (by positivity) (by linarith) (k + 1)
            have h_le2 : (p + 1 : ℝ) ^ (k + 1) * (p + 2 : ℝ) ≤ (p + 2 : ℝ) ^ (k + 2) := by
              rw [pow_succ]
              exact mul_le_mul_of_nonneg_right h_le (by positivity)
            have h2p : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ p / 2 := by positivity
            calc ((p + 1 : ℝ) ^ (k + 1) * (p + 2 : ℝ)) * (2⁻¹ : ℝ) ^ p / 2
                = ((p + 1 : ℝ) ^ (k + 1) * (p + 2 : ℝ)) * ((2⁻¹ : ℝ) ^ p / 2) := by ring
              _ ≤ (p + 2 : ℝ) ^ (k + 2) * ((2⁻¹ : ℝ) ^ p / 2) :=
                  mul_le_mul_of_nonneg_right h_le2 h2p
          have h_cast : ((p + 1 : ℕ) + 1 : ℝ) = (p + 2 : ℝ) := by push_cast; ring
          rw [h_cast]
          have h_pi : 0 ≤ Real.pi / 2 := by positivity
          have h_step : Real.pi / 2 -
              (osThetaSeq (k + 1) p +
                osThetaSeqAvg (osThetaSeq (k + 1)) (Real.pi / (4 * ((k : ℝ) + 3))) p) / 2 ≤
              (Real.pi / 2) * (((p + 1 : ℝ) ^ (k + 1) + (p + 1 : ℝ) ^ (k +
                2)) * (2⁻¹ : ℝ) ^ p / 2) := by
            linarith
          exact h_step.trans (by
            have h_mul := mul_le_mul_of_nonneg_left h_alg h_pi
            linarith)
      · have h1 := ih p
        have h_le : ((p : ℝ) + 1) ^ (k + 1) ≤ ((p : ℝ) + 1) ^ (k + 2) := by
          rw [pow_succ]
          have hge1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
          exact le_mul_of_one_le_right (by positivity) hge1
        have h_fac : 0 ≤ (Real.pi / 2) * (2⁻¹ : ℝ) ^ p := by positivity
        calc Real.pi / 2 - osThetaSeq (k + 1) p
            ≤ (Real.pi / 2) * ((p : ℝ) + 1) ^ (k + 1) * (2⁻¹ : ℝ) ^ p := h1
          _ ≤ (Real.pi / 2) * ((p : ℝ) + 1) ^ (k + 2) * (2⁻¹ : ℝ) ^ p := by
              have h_mul := mul_le_mul_of_nonneg_right h_le h_fac
              linarith

lemma osThetaSeq_cos_ge (k p : ℕ) :
    (2⁻¹ : ℝ) ^ (p + 1) ≤ Real.cos (osThetaSeq k p) := by
  have h1 : osThetaSeq k p ≤ Real.pi / 2 - (Real.pi / 4) * (2⁻¹ : ℝ) ^ p :=
    osThetaSeq_le_zero k p
  have h2 : 0 ≤ osThetaSeq k p := (osThetaSeq_pos k p).le
  have h3 : Real.pi / 2 - (Real.pi / 4) * (2⁻¹ : ℝ) ^ p ≤ Real.pi := by
    have : 0 ≤ (Real.pi / 4) * (2⁻¹ : ℝ) ^ p := by positivity
    linarith [Real.pi_pos]
  have h_anti : Real.cos (Real.pi / 2 - (Real.pi / 4) * (2⁻¹ : ℝ) ^ p) ≤
      Real.cos (osThetaSeq k p) :=
    Real.strictAntiOn_cos.antitoneOn ⟨h2, by linarith⟩ ⟨by linarith, h3⟩ h1
  rw [Real.cos_pi_div_two_sub] at h_anti
  have h_x_nonneg : 0 ≤ (Real.pi / 4) * (2⁻¹ : ℝ) ^ p := by positivity
  have h_x_le : (Real.pi / 4) * (2⁻¹ : ℝ) ^ p ≤ Real.pi / 2 := by
    have hpow : (2⁻¹ : ℝ) ^ p ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith [Real.pi_pos]
  have h_sin : (2 / Real.pi) * ((Real.pi / 4) * (2⁻¹ : ℝ) ^ p) ≤
      Real.sin ((Real.pi / 4) * (2⁻¹ : ℝ) ^ p) :=
    Real.mul_le_sin h_x_nonneg h_x_le
  have h_eq : (2 / Real.pi) * ((Real.pi / 4) * (2⁻¹ : ℝ) ^ p) = (2⁻¹ : ℝ) ^ (p + 1) := by
    rw [pow_succ]
    field_simp [Real.pi_pos.ne']
    ring
  linarith

lemma differentiableOn_conj_comp_star {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU_open : IsOpen U) (hU_symm : ∀ y ∈ U, -y ∈ U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g (TubeDomain U)) :
    DifferentiableOn ℂ (fun w => star (g (fun j => star (w j)))) (TubeDomain U) := by
  have hTU_open : IsOpen (TubeDomain U) := isOpen_TubeDomain hU_open
  have h_star_maps : Set.MapsTo (fun w : Fin d → ℂ => fun j => star (w j))
      (TubeDomain U) (TubeDomain U) := by
    intro w hw
    change (fun j => (star (w j)).im) ∈ U
    have h_eq : (fun j => (star (w j)).im) = -(fun j => (w j).im) := by ext j; simp
    rw [h_eq]; exact hU_symm _ hw
  have h_cont : ContinuousOn (fun w : Fin d → ℂ => star (g (fun j => star (w j))))
      (TubeDomain U) :=
    Complex.continuous_conj.comp_continuousOn
      (hg.continuousOn.comp (continuous_pi fun j =>
        Complex.continuous_conj.comp (continuous_apply j)).continuousOn h_star_maps)
  refine osgood_nd d hTU_open _ h_cont fun w₀ hw₀ m => ?_
  have h_upd_diff : Differentiable ℂ (fun ζ : ℂ => Function.update (fun j => star (w₀ j)) m ζ) :=
    differentiable_pi.mpr fun j => by
      by_cases hjm : j = m
      · subst hjm; simp only [Function.update_self]; exact differentiable_id
      · simp only [Function.update_of_ne hjm]; exact differentiable_const _
  have h_sw₀ : (fun j => star (w₀ j)) ∈ TubeDomain U := h_star_maps hw₀
  have h_g_da : DifferentiableAt ℂ
      (fun ζ => g (Function.update (fun j => star (w₀ j)) m ζ)) (star (w₀ m)) := by
    have h1 := (hg _ h_sw₀).differentiableAt (hTU_open.mem_nhds h_sw₀)
    have h2 : Function.update (fun j => star (w₀ j)) m (star (w₀ m)) = fun j => star (w₀ j) :=
      Function.update_eq_self m (fun j => star (w₀ j))
    rw [← h2] at h1
    exact h1.comp (star (w₀ m)) (h_upd_diff.differentiableAt)
  have h_hd := h_g_da.hasDerivAt
  have h_hd_conj : HasDerivAt (fun ζ => star (g (fun j => star (Function.update w₀ m ζ j))))
      (star (deriv (fun ζ => g (Function.update (fun j => star (w₀ j)) m ζ)) (star (w₀ m))))
      (w₀ m) := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at h_hd ⊢
    have h_c := Complex.continuous_conj.continuousAt.tendsto.comp h_hd
    have h_s : Tendsto (star : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
          (by simp),
         eventually_nhdsWithin_of_forall fun z hz => star_ne_zero.mpr hz⟩
    refine (h_c.comp h_s).congr fun h => ?_
    dsimp only [Function.comp_apply]
    have h_arg1 : (fun j => star (Function.update w₀ m (w₀ m + h) j)) =
        Function.update (fun j => star (w₀ j)) m (star (w₀ m) + star h) := by
      ext j
      by_cases hjm : j = m
      · subst hjm; simp [star_add]
      · simp [Function.update_of_ne hjm]
    have h_arg2 : (fun j => star (Function.update w₀ m (w₀ m) j)) =
        Function.update (fun j => star (w₀ j)) m (star (w₀ m)) := by
      ext j
      by_cases hjm : j = m
      · subst hjm; simp
      · simp [Function.update_of_ne hjm]
    rw [h_arg1, h_arg2]
    simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, Complex.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact h_hd_conj.differentiableAt

lemma holo_eqOn_polydisk_of_real_eq {d : ℕ} {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    {F₁ F₂ : (Fin d → ℂ) → ℂ}
    (hF₁ : DifferentiableOn ℂ F₁ (Set.pi Set.univ fun j => Metric.ball (x₀ j : ℂ) r))
    (hF₂ : DifferentiableOn ℂ F₂ (Set.pi Set.univ fun j => Metric.ball (x₀ j : ℂ) r))
    (h_real : ∀ x : Fin d → ℝ, (∀ j, |x j - x₀ j| < r) →
      F₁ (fun j => (x j : ℂ)) = F₂ (fun j => (x j : ℂ))) :
    ∀ w ∈ Set.pi Set.univ (fun j => Metric.ball (x₀ j : ℂ) r), F₁ w = F₂ w := by
  have h_step : ∀ k : ℕ, k ≤ d →
      ∀ w ∈ Set.pi Set.univ (fun j => Metric.ball (x₀ j : ℂ) r),
        (∀ j : Fin d, k ≤ j.val → (w j).im = 0) → F₁ w = F₂ w := by
    intro k
    induction k with
    | zero =>
      intro _ w hw h_im
      have hw_real : w = fun j => ((w j).re : ℂ) := by
        ext j; apply Complex.ext <;> simp [h_im j (Nat.zero_le _)]
      rw [hw_real]
      refine h_real (fun j => (w j).re) fun j => ?_
      have hj := hw j (Set.mem_univ j)
      rw [Metric.mem_ball, dist_eq_norm] at hj
      have hre : |(w j).re - x₀ j| ≤ ‖w j - (x₀ j : ℂ)‖ := by
        simpa [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (w j - (x₀ j : ℂ))
      exact hre.trans_lt hj
    | succ k ih =>
      intro hkd w hw h_im
      let m : Fin d := ⟨k, by omega⟩
      let g₁ : ℂ → ℂ := fun ζ => F₁ (Function.update w m ζ)
      let g₂ : ℂ → ℂ := fun ζ => F₂ (Function.update w m ζ)
      have h_upd_maps : Set.MapsTo (fun ζ => Function.update w m ζ)
          (Metric.ball (x₀ m : ℂ) r) (Set.pi Set.univ fun j => Metric.ball (x₀ j : ℂ) r) := by
        intro ζ hζ j _
        by_cases hjm : j = m
        · subst hjm; simpa using hζ
        · simpa [Function.update_of_ne hjm] using hw j (Set.mem_univ j)
      have h_upd_diff : Differentiable ℂ (fun ζ => Function.update w m ζ) :=
        differentiable_pi.mpr fun j => by
          by_cases hjm : j = m
          · subst hjm; simp only [Function.update_self]; exact differentiable_id
          · simp only [Function.update_of_ne hjm]; exact differentiable_const _
      have hg₁ : DifferentiableOn ℂ g₁ (Metric.ball (x₀ m : ℂ) r) :=
        hF₁.comp h_upd_diff.differentiableOn h_upd_maps
      have hg₂ : DifferentiableOn ℂ g₂ (Metric.ball (x₀ m : ℂ) r) :=
        hF₂.comp h_upd_diff.differentiableOn h_upd_maps
      have h_freq : ∃ᶠ ζ in 𝓝[≠] (x₀ m : ℂ), g₁ ζ = g₂ ζ := by
        rw [Filter.frequently_iff]
        intro W hW
        rw [mem_nhdsWithin] at hW
        rcases hW with ⟨V, hV_open, hxV, hV_sub⟩
        rcases Metric.isOpen_iff.mp hV_open (x₀ m : ℂ) hxV with ⟨η, hη, h_ball⟩
        let t : ℝ := min (η / 2) (r / 2)
        have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
        have hz_V : ((x₀ m + t : ℝ) : ℂ) ∈ V := h_ball (by
          rw [Metric.mem_ball, dist_eq_norm, Complex.ofReal_add, add_sub_cancel_left,
            Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          exact (min_le_left _ _).trans_lt (by linarith))
        have hz_ne : ((x₀ m + t : ℝ) : ℂ) ≠ (x₀ m : ℂ) := by
          intro h
          have h1 : x₀ m + t = x₀ m := Complex.ofReal_injective h
          linarith
        have hz_ball : ((x₀ m + t : ℝ) : ℂ) ∈ Metric.ball (x₀ m : ℂ) r := by
          rw [Metric.mem_ball, dist_eq_norm, Complex.ofReal_add, add_sub_cancel_left,
            Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          exact (min_le_right _ _).trans_lt (by linarith)
        refine ⟨((x₀ m + t : ℝ) : ℂ), hV_sub ⟨hz_V, hz_ne⟩, ?_⟩
        refine ih (by omega) _ (h_upd_maps hz_ball) fun j hj => ?_
        by_cases hjm : j = m
        · subst hjm; simp
        · simp only [Function.update_of_ne hjm]
          exact h_im j (by have : j.val ≠ k := fun h => hjm (Fin.ext h); omega)
      have h_eqOn := (hg₁.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
        (hg₂.analyticOnNhd Metric.isOpen_ball) (convex_ball (x₀ m : ℂ) r).isPreconnected
        (Metric.mem_ball_self hr) h_freq
      have h_at := h_eqOn (hw m (Set.mem_univ m))
      simpa [g₁, g₂, Function.update_eq_self] using h_at
  intro w hw
  exact h_step d le_rfl w hw fun j hj => absurd hj (not_le_of_gt j.isLt)

lemma os_cut_open_eqOn_of_real_eq {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_zero : (0 : Fin d → ℝ) ∈ U)
    (i_cut : Fin d) (hU_cut : ∀ y ∈ U, |y i_cut| < Real.pi / 2)
    {ε : ℝ} (hε : 0 < ε)
    {F₁ F₂ : (Fin d → ℂ) → ℂ}
    (hF₁ : DifferentiableOn ℂ F₁ { w ∈ TubeDomain U | 2 * ε < (Complex.exp (w i_cut)).re })
    (hF₂ : DifferentiableOn ℂ F₂ { w ∈ TubeDomain U | 2 * ε < (Complex.exp (w i_cut)).re })
    (h_real : ∀ x : Fin d → ℝ, 2 * ε < Real.exp (x i_cut) →
      F₁ (fun j => (x j : ℂ)) = F₂ (fun j => (x j : ℂ))) :
    ∀ w ∈ { w ∈ TubeDomain U | 2 * ε < (Complex.exp (w i_cut)).re }, F₁ w = F₂ w := by
  intro w hw
  let V : Set (Fin d → ℂ) := { z ∈ TubeDomain U | 2 * ε < (Complex.exp (z i_cut)).re }
  have hV_open : IsOpen V :=
    (isOpen_TubeDomain hU_open).inter
      (isOpen_lt continuous_const
        (Complex.continuous_re.comp (Complex.continuous_exp.comp (continuous_apply i_cut))))
  let γ : ℂ → (Fin d → ℂ) := fun ζ j => ((w j).re : ℂ) + ζ * I * ((w j).im : ℂ)
  have hγ_diff : Differentiable ℂ γ :=
    differentiable_pi.mpr fun j =>
      (differentiable_const _).add
        ((differentiable_id.mul (differentiable_const I)).mul (differentiable_const _))
  have hγ_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ (t : ℂ) ∈ V := by
    intro t ht
    refine ⟨?_, ?_⟩
    · change (fun j => (γ (t : ℂ) j).im) ∈ U
      have h_eq : (fun j => (γ (t : ℂ) j).im) =
          (1 - t) • (0 : Fin d → ℝ) + t • (fun j => (w j).im) := by
        ext j; simp [γ]
      rw [h_eq]
      exact hU_conv hU_zero hw.1 (by linarith [ht.2]) ht.1 (by ring)
    · rw [Complex.exp_re]
      have hre_eq : (γ (t : ℂ) i_cut).re = (w i_cut).re := by simp [γ]
      have him_eq : (γ (t : ℂ) i_cut).im = t * (w i_cut).im := by simp [γ]
      rw [hre_eq, him_eq]
      have h_abs_le : |t * (w i_cut).im| ≤ |(w i_cut).im| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2
      have h_lt_pi : |(w i_cut).im| < Real.pi / 2 := hU_cut _ hw.1
      have h_cos_ge : Real.cos (w i_cut).im ≤ Real.cos (t * (w i_cut).im) := by
        rw [← Real.cos_abs (w i_cut).im, ← Real.cos_abs (t * (w i_cut).im)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
          ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩ h_abs_le
      have h_gt : 2 * ε < Real.exp (w i_cut).re * Real.cos (w i_cut).im := by
        rw [← Complex.exp_re]; exact hw.2
      nlinarith [Real.exp_pos (w i_cut).re]
  have h_open_pre : IsOpen (γ ⁻¹' V) := hV_open.preimage hγ_diff.continuous
  have h_Icc_sub : (fun t : ℝ => (t : ℂ)) '' Set.Icc (0 : ℝ) 1 ⊆ γ ⁻¹' V := by
    rintro _ ⟨t, ht, rfl⟩; exact hγ_seg t ht
  have h_comp : IsCompact ((fun t : ℝ => (t : ℂ)) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨η, hη_pos, hη_sub⟩ := h_comp.exists_thickening_subset_open h_open_pre h_Icc_sub
  let S : Set ℂ := { ζ : ℂ | -(η / 2) < ζ.re ∧ ζ.re < 1 + η / 2 ∧ |ζ.im| < η / 2 }
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hS_conv : Convex ℝ S := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith [hz₁.1, hz₂.1]
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith [hz₁.2.1, hz₂.2.1]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have h1 : |a * z₁.im + b * z₂.im| ≤ a * |z₁.im| + b * |z₂.im| := by
        calc |a * z₁.im + b * z₂.im| ≤ |a * z₁.im| + |b * z₂.im| := abs_add_le _ _
          _ = a * |z₁.im| + b * |z₂.im| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hz₂.2.2
      · nlinarith [hz₁.2.2, hz₂.2.2]
  have hγ_maps : Set.MapsTo γ S V := by
    intro ζ hζ
    apply hη_sub
    rw [Metric.mem_thickening_iff]
    let t : ℝ := max 0 (min 1 ζ.re)
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    refine ⟨(t : ℂ), ⟨t, ht_Icc, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have h_re_diff : |ζ.re - t| < η / 2 := by
      dsimp only [t]
      rcases le_total ζ.re 0 with h0 | h0
      · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0, sub_zero, abs_of_nonpos h0]
        linarith [hζ.1]
      · rcases le_total ζ.re 1 with h1 | h1
        · rw [min_eq_right h1, max_eq_right h0, sub_self, abs_zero]; linarith
        · rw [min_eq_left h1, max_eq_right zero_le_one, abs_of_nonneg (by linarith)]
          linarith [hζ.2.1]
    have h_norm : ‖ζ - (t : ℂ)‖ ≤ |ζ.re - t| + |ζ.im| := by
      have h_eq : ζ - (t : ℂ) = ((ζ.re - t : ℝ) : ℂ) + (ζ.im : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [h_eq]
      calc ‖((ζ.re - t : ℝ) : ℂ) + (ζ.im : ℂ) * I‖
          ≤ ‖((ζ.re - t : ℝ) : ℂ)‖ + ‖(ζ.im : ℂ) * I‖ := norm_add_le _ _
        _ = |ζ.re - t| + |ζ.im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [hζ.2.2]
  have hfγ : AnalyticOnNhd ℂ (F₁ ∘ γ) S :=
    (Complex.analyticOnNhd_iff_differentiableOn hS_open).mpr
      (hF₁.comp hγ_diff.differentiableOn hγ_maps)
  have hgγ : AnalyticOnNhd ℂ (F₂ ∘ γ) S :=
    (Complex.analyticOnNhd_iff_differentiableOn hS_open).mpr
      (hF₂.comp hγ_diff.differentiableOn hγ_maps)
  have hw_re_V : γ 0 ∈ V := hγ_seg 0 ⟨le_rfl, zero_le_one⟩
  rcases Metric.isOpen_iff.mp hV_open (γ 0) hw_re_V with ⟨δ, hδ, hδ_sub⟩
  have h_re_gt : Real.log (2 * ε) < (w i_cut).re := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have h0 := hw_re_V.2
    have hγ0 : γ 0 i_cut = ((w i_cut).re : ℂ) := by simp [γ]
    rw [hγ0, ← Complex.ofReal_exp, Complex.ofReal_re] at h0
    exact h0
  let r : ℝ := min (δ / 2) (((w i_cut).re - Real.log (2 * ε)) / 2)
  have hr : 0 < r := lt_min (by positivity) (by linarith)
  have h_poly_sub : Set.pi Set.univ (fun j => Metric.ball ((w j).re : ℂ) r) ⊆ V := by
    intro z hz
    apply hδ_sub
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro j
    have hγ0j : γ 0 j = ((w j).re : ℂ) := by simp [γ]
    rw [hγ0j]
    exact (Metric.mem_ball.mp (hz j (Set.mem_univ j))).trans_le
      ((min_le_left _ _).trans (by linarith))
  have h_eq_poly : ∀ z ∈ Set.pi Set.univ (fun j => Metric.ball ((w j).re : ℂ) r), F₁ z = F₂ z :=
    holo_eqOn_polydisk_of_real_eq hr (hF₁.mono h_poly_sub) (hF₂.mono h_poly_sub) fun x hx => by
      refine h_real x ?_
      have hx' := (abs_lt.mp (hx i_cut)).1
      have hr_le : r ≤ ((w i_cut).re - Real.log (2 * ε)) / 2 := min_le_right _ _
      have h1 : Real.log (2 * ε) < x i_cut := by linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rwa [Real.exp_log (by positivity)] at h2
  have h_ev : (F₁ ∘ γ) =ᶠ[𝓝 (0 : ℂ)] (F₂ ∘ γ) := by
    have h_poly_open : IsOpen (Set.pi Set.univ (fun j => Metric.ball ((w j).re : ℂ) r)) :=
      isOpen_set_pi Set.finite_univ fun j _ => Metric.isOpen_ball
    have h0_in : (0 : ℂ) ∈ γ ⁻¹' Set.pi Set.univ (fun j => Metric.ball ((w j).re : ℂ) r) := by
      intro j _; simp [γ, Metric.mem_ball_self hr]
    exact Filter.eventuallyEq_of_mem ((h_poly_open.preimage hγ_diff.continuous).mem_nhds h0_in)
      fun ζ hζ => h_eq_poly (γ ζ) hζ
  have h0_S : (0 : ℂ) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, Complex.zero_re, Complex.zero_im, abs_zero]
    exact ⟨by linarith, by linarith, half_pos hη_pos⟩
  have h1_S : (1 : ℂ) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, Complex.one_re, Complex.one_im, abs_zero]
    exact ⟨by linarith, by linarith, half_pos hη_pos⟩
  have h_at1 := hfγ.eqOn_of_preconnected_of_eventuallyEq hgγ hS_conv.isPreconnected h0_S h_ev h1_S
  have hγ1 : γ 1 = w := by
    ext j; dsimp [γ]; rw [one_mul, mul_comm I, Complex.re_add_im]
  simpa only [Function.comp_apply, hγ1] using h_at1

def osCutBox {d : ℕ} (i_cut : Fin d) (θ_L θ_cut θ_R : ℝ) : Set (Fin d → ℝ) :=
  { y : Fin d → ℝ |
    (∀ i : Fin d, i.val < i_cut.val → |y i| < θ_L) ∧
    |y i_cut| < θ_cut ∧
    (∀ i : Fin d, i_cut.val < i.val → |y i| < θ_R) }

lemma isOpen_osCutBox {d : ℕ} (i_cut : Fin d) (θ_L θ_cut θ_R : ℝ) :
    IsOpen (osCutBox i_cut θ_L θ_cut θ_R) := by
  have h_eq : osCutBox i_cut θ_L θ_cut θ_R =
      ⋂ i : Fin d, { y : Fin d → ℝ | |y i| <
        if i.val < i_cut.val then θ_L else if i = i_cut then θ_cut else θ_R } := by
    ext y
    simp only [osCutBox, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨hL, hC, hR⟩ i
      split_ifs with h1 h2
      · exact hL i h1
      · subst h2; exact hC
      · exact hR i (by have : i.val ≠ i_cut.val := fun h => h2 (Fin.ext h); omega)
    · intro h
      refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
      · have h' := h i; rwa [ite_eq_left hi] at h'
      · have h' := h i_cut; rwa [ite_eq_right (lt_irrefl _), ite_eq_left rfl] at h'
      · have h' := h i
        have hne : i ≠ i_cut := fun heq => by subst heq; omega
        rwa [ite_eq_right (not_lt.mpr hi.le), ite_eq_right hne] at h'
  rw [h_eq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const

lemma convex_osCutBox {d : ℕ} (i_cut : Fin d) (θ_L θ_cut θ_R : ℝ) :
    Convex ℝ (osCutBox i_cut θ_L θ_cut θ_R) := by
  have h_one : ∀ {a b x y θ : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → |x| < θ → |y| < θ →
      |a * x + b * y| < θ := by
    intro a b x y θ ha hb hab hx hy
    calc |a * x + b * y|
        ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * θ + b * θ := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_mul, zero_add] at hab ⊢
            rw [hab, one_mul, one_mul]; exact hy
          · have h1 : a * |x| < a * θ := mul_lt_mul_of_pos_left hx ha'
            have h2 : b * |y| ≤ b * θ := mul_le_mul_of_nonneg_left hy.le hb
            linarith
      _ = θ := by rw [← add_mul, hab, one_mul]
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨fun i hi => h_one ha hb hab (hy₁.1 i hi) (hy₂.1 i hi),
    h_one ha hb hab hy₁.2.1 hy₂.2.1,
    fun i hi => h_one ha hb hab (hy₁.2.2 i hi) (hy₂.2.2 i hi)⟩

lemma zero_mem_osCutBox {d : ℕ} (i_cut : Fin d) {θ_L θ_cut θ_R : ℝ}
    (hL : 0 < θ_L) (hC : 0 < θ_cut) (hR : 0 < θ_R) :
    (0 : Fin d → ℝ) ∈ osCutBox i_cut θ_L θ_cut θ_R := by
  refine ⟨fun i _ => by simpa using hL, by simpa using hC, fun i _ => by simpa using hR⟩

lemma os_cut_holomorphic_extension
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hcontr : OSContractionCondition hOS.toReflectionPositiveData)
    (M : ℕ) (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (S : Finset (Fin m)) (t : Fin m → ℝ) (ht : ∀ j ∉ S, 0 < t j)
    (i_cut : Fin S.card)
    {θ_L θ_cut θ_R B_L B_R : ℝ}
    (hθL0 : 0 < θ_L) (hθC0 : 0 < θ_cut) (hθCpi : θ_cut < Real.pi / 2)
    (hθR0 : 0 < θ_R) (hBL : 0 ≤ B_L) (hBR : 0 ≤ B_R)
    (K_L : ℝ → (Fin i_cut.val → ℂ) → (Fin i_cut.val → ℂ) → ℂ)
    (K_R : ℝ → (Fin (S.card - 1 - i_cut.val) → ℂ) → (Fin (S.card - 1 - i_cut.val) → ℂ) → ℂ)
    (hKL_holo : ∀ ε : ℝ, 0 < ε →
      DifferentiableOn ℂ (fun p : (Fin i_cut.val → ℂ) × (Fin i_cut.val → ℂ) => K_L ε p.1 p.2)
        (TubeDomain (osBox θ_L) ×ˢ TubeDomain (osBox θ_L)))
    (hKR_holo : ∀ ε : ℝ, 0 < ε →
      DifferentiableOn ℂ
        (fun p : (Fin (S.card - 1 - i_cut.val) → ℂ) × (Fin (S.card - 1 - i_cut.val) → ℂ) =>
          K_R ε p.1 p.2)
        (TubeDomain (osBox θ_R) ×ˢ TubeDomain (osBox θ_R)))
    (hKL_bdd : ∀ ε : ℝ, 0 < ε → ∀ w₁ ∈ TubeDomain (osBox θ_L), ∀ w₂ ∈ TubeDomain (osBox θ_L),
      ‖K_L ε w₁ w₂‖ ≤ B_L * (1 + (2 * ε)⁻¹) ^ M)
    (hKR_bdd : ∀ ε : ℝ, 0 < ε → ∀ w₁ ∈ TubeDomain (osBox θ_R), ∀ w₂ ∈ TubeDomain (osBox θ_R),
      ‖K_R ε w₁ w₂‖ ≤ B_R * (1 + (2 * ε)⁻¹) ^ M)
    (hKL_real : ∀ (ε : ℝ) (hε : 0 < ε) (x₁ x₂ : Fin i_cut.val → ℝ),
      let r : Fin m := S.orderEmbOfFin rfl i_cut
      let L : ℕ := r.val + 1
      let α_L : Fin L → ι := fun j => α ⟨r.val - j.val, by omega⟩
      let x_sp_L : Fin L → Fin 3 → ℝ := fun j => x_sp ⟨r.val - j.val, by omega⟩
      let mkXL : (Fin i_cut.val → ℝ) → posOrderedEuclidN L := fun uL =>
        let u_full : Fin S.card → ℝ := fun i =>
          if hi : i.val < i_cut.val then Real.exp (uL ⟨i.val, hi⟩) else 1
        let t_L : Fin (L - 1) → ℝ := fun j =>
          osSubstTimes S t u_full ⟨r.val - 1 - j.val, by omega⟩
        ⟨osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega)) t_L ε ∘ finCongr (by omega), by
          have h_pos : ∀ j : Fin (L - 1), 0 < t_L j := fun j =>
            osSubstTimes_pos S ht (fun i => by dsimp [u_full]; split_ifs <;> positivity) _
          have h_mem := osBuildPoints_mem_posOrderedEuclidN (L - 1) (x_sp_L ∘ finCongr (by omega))
            h_pos hε
          refine ⟨fun i => h_mem.1 _, fun i hi => h_mem.2 _ (by dsimp; omega)⟩⟩
      let Φ_L : (Fin i_cut.val → ℝ) → OSHilbert hOS.toReflectionPositiveData := fun uL =>
        (∏ j : Fin i_cut.val, logTimeDamp (uL j : ℂ) ^ M) •
          osLeftState hOS.toReflectionPositiveData L α_L (mkXL uL)
      ⟪Φ_L x₁, Φ_L x₂⟫_ℂ = K_L ε (fun j => (x₁ j : ℂ)) (fun j => (x₂ j : ℂ)))
    (hKR_real : ∀ (ε : ℝ) (hε : 0 < ε) (x₁ x₂ : Fin (S.card - 1 - i_cut.val) → ℝ),
      let r : Fin m := S.orderEmbOfFin rfl i_cut
      let R : ℕ := m - r.val
      let α_R : Fin R → ι := fun j => α ⟨r.val + 1 + j.val, by omega⟩
      let x_sp_R : Fin R → Fin 3 → ℝ := fun j => x_sp ⟨r.val + 1 + j.val, by omega⟩
      let mkXR : (Fin (S.card - 1 - i_cut.val) → ℝ) → posOrderedEuclidN R := fun uR =>
        let u_full : Fin S.card → ℝ := fun i =>
          if hi : i_cut.val < i.val then Real.exp (uR ⟨i.val - i_cut.val - 1, by omega⟩) else 1
        let t_R : Fin (R - 1) → ℝ := fun j =>
          osSubstTimes S t u_full ⟨r.val + 1 + j.val, by omega⟩
        ⟨osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) t_R ε ∘ finCongr (by omega), by
          have h_pos : ∀ j : Fin (R - 1), 0 < t_R j := fun j =>
            osSubstTimes_pos S ht (fun i => by dsimp [u_full]; split_ifs <;> positivity) _
          have h_mem := osBuildPoints_mem_posOrderedEuclidN (R - 1) (x_sp_R ∘ finCongr (by omega))
            h_pos hε
          refine ⟨fun i => h_mem.1 _, fun i hi => h_mem.2 _ (by dsimp; omega)⟩⟩
      let Φ_R : (Fin (S.card - 1 - i_cut.val) → ℝ) → OSHilbert hOS.toReflectionPositiveData :=
        fun uR =>
          (∏ j : Fin (S.card - 1 - i_cut.val), logTimeDamp (uR j : ℂ) ^ M) •
            osBasis hOS.toReflectionPositiveData ⟨R, (α_R, mkXR uR)⟩
      ⟪Φ_R x₁, Φ_R x₂⟫_ℂ = K_R ε (fun j => (x₁ j : ℂ)) (fun j => (x₂ j : ℂ))) :
    ∃ F : (Fin S.card → ℂ) → ℂ,
      DifferentiableOn ℂ F (TubeDomain (osCutBox i_cut θ_L θ_cut θ_R)) ∧
      (∀ x : Fin S.card → ℝ,
        F (fun i => (x i : ℂ)) =
          (∏ i : Fin S.card, logTimeDamp (x i : ℂ) ^ M) *
            𝒮 (m + 1) α (osBuildPoints m x_sp (osSubstTimes S t (fun i => Real.exp (x i))) 0)) ∧
      (∀ w ∈ TubeDomain (osCutBox i_cut θ_L θ_cut θ_R),
        ‖F w‖ ≤ Real.sqrt (B_L * B_R) * (4 / Real.cos θ_cut) ^ M) := by
  let U_cut : Set (Fin S.card → ℝ) := osCutBox i_cut θ_L θ_cut θ_R
  have hU_open : IsOpen U_cut := isOpen_osCutBox i_cut θ_L θ_cut θ_R
  have hU_conv : Convex ℝ U_cut := convex_osCutBox i_cut θ_L θ_cut θ_R
  have hU_zero : (0 : Fin S.card → ℝ) ∈ U_cut := zero_mem_osCutBox i_cut hθL0 hθC0 hθR0
  let r : Fin m := S.orderEmbOfFin rfl i_cut
  let L : ℕ := r.val + 1
  let R : ℕ := m - r.val
  let α_L : Fin L → ι := fun j => α ⟨r.val - j.val, by omega⟩
  let α_R : Fin R → ι := fun j => α ⟨r.val + 1 + j.val, by omega⟩
  let x_sp_L : Fin L → Fin 3 → ℝ := fun j => x_sp ⟨r.val - j.val, by omega⟩
  let x_sp_R : Fin R → Fin 3 → ℝ := fun j => x_sp ⟨r.val + 1 + j.val, by omega⟩
  let projL : (Fin S.card → ℂ) → (Fin i_cut.val → ℂ) := fun w j => w ⟨j.val, by omega⟩
  let projR : (Fin S.card → ℂ) → (Fin (S.card - 1 - i_cut.val) → ℂ) :=
    fun w j => w ⟨i_cut.val + 1 + j.val, by omega⟩
  have h_eps_ext : ∀ (ε : ℝ) (hε : 0 < ε),
      ∃ F_ε : (Fin S.card → ℂ) → ℂ,
        DifferentiableOn ℂ F_ε { w ∈ TubeDomain U_cut | 2 * ε < (Complex.exp (w i_cut)).re } ∧
        (∀ x : Fin S.card → ℝ, 2 * ε < Real.exp (x i_cut) →
          F_ε (fun i => (x i : ℂ)) =
            (∏ i : Fin S.card, logTimeDamp (x i : ℂ) ^ M) *
              𝒮 (m + 1) α (osBuildPoints m x_sp (osSubstTimes S t (fun i => Real.exp (x i))) 0)) ∧
        (∀ w ∈ TubeDomain U_cut, 2 * ε < (Complex.exp (w i_cut)).re →
          ‖F_ε w‖ ≤ ‖logTimeDamp (w i_cut)‖ ^ M *
            Real.sqrt (B_L * B_R) * (1 + (2 * ε)⁻¹) ^ M) := by
    intro ε hε
    let mkXL : (Fin i_cut.val → ℝ) → posOrderedEuclidN L := fun uL =>
      let u_full : Fin S.card → ℝ := fun i =>
        if hi : i.val < i_cut.val then Real.exp (uL ⟨i.val, hi⟩) else 1
      let t_L : Fin (L - 1) → ℝ := fun j =>
        osSubstTimes S t u_full ⟨r.val - 1 - j.val, by omega⟩
      ⟨osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega)) t_L ε ∘ finCongr (by omega), by
        have h_pos : ∀ j : Fin (L - 1), 0 < t_L j := fun j =>
          osSubstTimes_pos S ht (fun i => by dsimp [u_full]; split_ifs <;> positivity) _
        have h_mem := osBuildPoints_mem_posOrderedEuclidN (L - 1) (x_sp_L ∘ finCongr (by omega))
          h_pos hε
        refine ⟨fun i => h_mem.1 _, fun i hi => h_mem.2 _ (by dsimp; omega)⟩⟩
    let mkXR : (Fin (S.card - 1 - i_cut.val) → ℝ) → posOrderedEuclidN R := fun uR =>
      let u_full : Fin S.card → ℝ := fun i =>
        if hi : i_cut.val < i.val then Real.exp (uR ⟨i.val - i_cut.val - 1, by omega⟩) else 1
      let t_R : Fin (R - 1) → ℝ := fun j =>
        osSubstTimes S t u_full ⟨r.val + 1 + j.val, by omega⟩
      ⟨osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) t_R ε ∘ finCongr (by omega), by
        have h_pos : ∀ j : Fin (R - 1), 0 < t_R j := fun j =>
          osSubstTimes_pos S ht (fun i => by dsimp [u_full]; split_ifs <;> positivity) _
        have h_mem := osBuildPoints_mem_posOrderedEuclidN (R - 1) (x_sp_R ∘ finCongr (by omega))
          h_pos hε
        refine ⟨fun i => h_mem.1 _, fun i hi => h_mem.2 _ (by dsimp; omega)⟩⟩
    let Φ_L : (Fin i_cut.val → ℝ) → OSHilbert hOS.toReflectionPositiveData := fun uL =>
      (∏ j : Fin i_cut.val, logTimeDamp (uL j : ℂ) ^ M) •
        osLeftState hOS.toReflectionPositiveData L α_L (mkXL uL)
    let Φ_R : (Fin (S.card - 1 - i_cut.val) → ℝ) → OSHilbert hOS.toReflectionPositiveData :=
      fun uR =>
        (∏ j : Fin (S.card - 1 - i_cut.val), logTimeDamp (uR j : ℂ) ^ M) •
          osBasis hOS.toReflectionPositiveData ⟨R, (α_R, mkXR uR)⟩
    obtain ⟨Φ_L_ext, hΦL_cont, hΦL_real, hΦL_inner, _, hΦL_weak⟩ :=
      hilbert_holomorphic_tube_of_kernel (isOpen_osBox θ_L) (convex_osBox θ_L)
        (fun _ h => osBox_symm h) (zero_mem_osBox hθL0) Φ_L (K_L ε)
        (hKL_holo ε hε) (hKL_real ε hε)
    obtain ⟨Φ_R_ext, hΦR_cont, hΦR_real, hΦR_inner, _, hΦR_weak⟩ :=
      hilbert_holomorphic_tube_of_kernel (isOpen_osBox θ_R) (convex_osBox θ_R)
        (fun _ h => osBox_symm h) (zero_mem_osBox hθR0) Φ_R (K_R ε)
        (hKR_holo ε hε) (hKR_real ε hε)
    let V_ε : Set (Fin S.card → ℂ) :=
      { w ∈ TubeDomain U_cut | 2 * ε < (Complex.exp (w i_cut)).re }
    have hV_open : IsOpen V_ε :=
      (isOpen_TubeDomain hU_open).inter
        (isOpen_lt continuous_const
          (Complex.continuous_re.comp (Complex.continuous_exp.comp (continuous_apply i_cut))))
    let F_ε : (Fin S.card → ℂ) → ℂ := fun w =>
      logTimeDamp (w i_cut) ^ M *
        ⟪Φ_L_ext (fun j => star (projL w j)),
          osContractionSemigroupTotal hOS hcontr (Complex.exp (w i_cut) - 2 * (ε : ℂ))
            (Φ_R_ext (projR w))⟫_ℂ
    have h_projL_maps : Set.MapsTo (fun w => fun j => star (projL w j))
        V_ε (TubeDomain (osBox θ_L)) := by
      intro w hw j
      change |(star (w ⟨j.val, by omega⟩)).im| < θ_L
      simpa using hw.1.1 ⟨j.val, by omega⟩ j.isLt
    have h_projR_maps : Set.MapsTo projR V_ε (TubeDomain (osBox θ_R)) := by
      intro w hw j
      exact hw.1.2.2 ⟨i_cut.val + 1 + j.val, by omega⟩ (by dsimp; omega)
    have hF_cont : ContinuousOn F_ε V_ε := by
      have h_damp_cont : ContinuousOn (fun w : Fin S.card → ℂ => logTimeDamp (w i_cut) ^ M) V_ε :=
        (differentiableOn_logTimeDamp.continuousOn.comp
          (g := logTimeDamp) (f := fun w : Fin S.card → ℂ => w i_cut) (s := V_ε)
          (continuous_apply i_cut).continuousOn fun w hw => lt_trans hw.1.2.1 hθCpi).pow M
      have h_L_cont : ContinuousOn (fun w : Fin S.card → ℂ =>
          Φ_L_ext (fun j => star (projL w j))) V_ε :=
        hΦL_cont.comp (continuous_pi fun j =>
          Complex.continuous_conj.comp
            (continuous_apply (⟨j.val, by omega⟩ : Fin S.card))).continuousOn
          h_projL_maps
      have h_R_cont : ContinuousOn (fun w : Fin S.card → ℂ => Φ_R_ext (projR w)) V_ε :=
        hΦR_cont.comp (continuous_pi fun j =>
          continuous_apply (⟨i_cut.val + 1 + j.val, by omega⟩ : Fin S.card)).continuousOn
          h_projR_maps
      have h_semi_cont : ContinuousOn (fun w : Fin S.card → ℂ =>
          osContractionSemigroupTotal hOS hcontr (Complex.exp (w i_cut) - 2 * (ε : ℂ))
            (Φ_R_ext (projR w))) V_ε := by
        let D := hOS.toReflectionPositiveData
        let htrans : OSTranslationInvariant D.𝒮 := hOS.os1_translation
        let hsmooth : ∀ (n : ℕ) (α : Fin n → ι),
            ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n) := hOS.os0_smooth
        have h_unc := continuousOn_canonicalOSHolomorphicSemigroupTotal_uncurry
          D htrans hcontr hsmooth
        unfold osContractionSemigroupTotal
        refine h_unc.comp
          (f := fun w : Fin S.card → ℂ =>
            (Complex.exp (w i_cut) - 2 * (ε : ℂ), Φ_R_ext (projR w)))
          (s := V_ε)
          (((Complex.continuous_exp.comp (continuous_apply i_cut)).sub
            continuous_const).continuousOn.prodMk h_R_cont) fun w hw => ?_
        refine ⟨?_, Set.mem_univ _⟩
        change 0 ≤ (Complex.exp (w i_cut) - 2 * (ε : ℂ)).re
        have hre := hw.2
        simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        linarith
      exact h_damp_cont.mul (h_L_cont.inner h_semi_cont)
    have hF_holo : DifferentiableOn ℂ F_ε V_ε := by
      refine osgood_nd S.card hV_open F_ε hF_cont fun w₀ hw₀ k => ?_
      by_cases hkL : k.val < i_cut.val
      · have h_cut_eq : ∀ ζ : ℂ, Function.update w₀ k ζ i_cut = w₀ i_cut := fun ζ =>
          Function.update_of_ne (fun h => by subst h; omega) _ _
        have h_R_eq : ∀ ζ : ℂ, projR (Function.update w₀ k ζ) = projR w₀ := fun ζ => by
          ext j; dsimp [projR]
          exact Function.update_of_ne (fun h => by
            have := congrArg Fin.val h; dsimp at this; omega) _ _
        let v₀ := osContractionSemigroupTotal hOS hcontr (Complex.exp (w₀ i_cut) - 2 * (ε : ℂ))
          (Φ_R_ext (projR w₀))
        have h_eq : (fun ζ => F_ε (Function.update w₀ k ζ)) =
            fun ζ => logTimeDamp (w₀ i_cut) ^ M *
              star (⟪v₀, Φ_L_ext (fun j => star (projL (Function.update w₀ k ζ) j))⟫_ℂ) := by
          ext ζ; dsimp only [F_ε, v₀]
          rw [h_cut_eq, h_R_eq, Complex.star_def, inner_conj_symm]
        rw [h_eq]
        have h_conj_diff := differentiableOn_conj_comp_star (isOpen_osBox θ_L)
          (fun _ h => osBox_symm h) (hΦL_weak v₀)
        have h_proj_diff : Differentiable ℂ (fun ζ => projL (Function.update w₀ k ζ)) :=
          differentiable_pi.mpr fun j => by
            dsimp only [projL]
            by_cases hjk : (⟨j.val, by omega⟩ : Fin S.card) = k
            · rw [hjk]; simp only [Function.update_self]; exact differentiable_id
            · simp only [Function.update_of_ne hjk]; exact differentiable_const _
        have h_in_box : projL w₀ ∈ TubeDomain (osBox θ_L) := fun j =>
          hw₀.1.1 ⟨j.val, by omega⟩ j.isLt
        have h_da := (h_conj_diff _ h_in_box).differentiableAt
          ((isOpen_TubeDomain (isOpen_osBox θ_L)).mem_nhds h_in_box)
        have h_at : projL (Function.update w₀ k (w₀ k)) = projL w₀ := by
          rw [Function.update_eq_self]
        rw [← h_at] at h_da
        exact (differentiableAt_const _).mul
          (DifferentiableAt.comp
            (g := fun w => star ⟪v₀, Φ_L_ext fun j => star (w j)⟫_ℂ)
            (f := fun ζ => projL (Function.update w₀ k ζ))
            (w₀ k) h_da h_proj_diff.differentiableAt)
      · by_cases hkC : k = i_cut
        · subst hkC
          have h_L_eq : ∀ ζ : ℂ, projL (Function.update w₀ k ζ) = projL w₀ := fun ζ => by
            ext j; dsimp [projL]
            exact Function.update_of_ne (fun h => by
              have := congrArg Fin.val h; dsimp at this; omega) _ _
          have h_R_eq : ∀ ζ : ℂ, projR (Function.update w₀ k ζ) = projR w₀ := fun ζ => by
            ext j; dsimp [projR]
            exact Function.update_of_ne (fun h => by
              have := congrArg Fin.val h; dsimp at this; omega) _ _
          have h_eq : (fun ζ => F_ε (Function.update w₀ k ζ)) =
              fun ζ => logTimeDamp ζ ^ M *
                ⟪Φ_L_ext (fun j => star (projL w₀ j)),
                  osContractionSemigroupTotal hOS hcontr (Complex.exp ζ - 2 * (ε : ℂ))
                    (Φ_R_ext (projR w₀))⟫_ℂ := by
            ext ζ; dsimp only [F_ε]
            rw [Function.update_self, h_L_eq, h_R_eq]
          rw [h_eq]
          have h_damp_da : DifferentiableAt ℂ (fun ζ => logTimeDamp ζ ^ M) (w₀ k) :=
            ((differentiableOn_logTimeDamp _ (lt_trans hw₀.1.2.1 hθCpi)).differentiableAt
              ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
                (lt_trans hw₀.1.2.1 hθCpi))).pow M
          have h_semi_da : DifferentiableAt ℂ
              (fun ζ => osContractionSemigroupTotal hOS hcontr (Complex.exp ζ - 2 * (ε : ℂ)))
              (w₀ k) := by
            have h_re : 0 < (Complex.exp (w₀ k) - 2 * (ε : ℂ)).re := by
              have hre := hw₀.2
              simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
                Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
              linarith
            have h_open_re : IsOpen {z : ℂ | 0 < z.re} :=
              isOpen_lt continuous_const Complex.continuous_re
            have h_da := (differentiableOn_canonicalOSHolomorphicSemigroupTotal
              hOS.toReflectionPositiveData hOS.os1_translation hcontr
              hOS.os0_smooth (Complex.exp (w₀ k) - 2 * (ε : ℂ)) h_re).differentiableAt
              (h_open_re.mem_nhds (x := Complex.exp (w₀ k) - 2 * (ε : ℂ)) h_re)
            exact h_da.comp (w₀ k) (Complex.differentiable_exp.differentiableAt.sub
              (differentiableAt_const _))
          exact h_damp_da.mul ((innerSL ℂ _).differentiableAt.comp _
            (h_semi_da.clm_apply (differentiableAt_const _)))
        · have hkR : i_cut.val < k.val := by
            have hne : k.val ≠ i_cut.val := fun h => hkC (Fin.ext h)
            omega
          have h_cut_eq : ∀ ζ : ℂ, Function.update w₀ k ζ i_cut = w₀ i_cut := fun ζ =>
            Function.update_of_ne (fun h => hkC h.symm) _ _
          have h_L_eq : ∀ ζ : ℂ, projL (Function.update w₀ k ζ) = projL w₀ := fun ζ => by
            ext j; dsimp [projL]
            exact Function.update_of_ne (fun h => by
              have := congrArg Fin.val h; dsimp at this; omega) _ _
          let T₀ := osContractionSemigroupTotal hOS hcontr (Complex.exp (w₀ i_cut) - 2 * (ε : ℂ))
          let l₀ : OSHilbert hOS.toReflectionPositiveData →L[ℂ] ℂ :=
            (innerSL ℂ (Φ_L_ext (fun j => star (projL w₀ j)))).comp T₀
          have h_eq : (fun ζ => F_ε (Function.update w₀ k ζ)) =
              fun ζ => logTimeDamp (w₀ i_cut) ^ M *
                ⟪T₀.adjoint (Φ_L_ext (fun j => star (projL w₀ j))),
                  Φ_R_ext (projR (Function.update w₀ k ζ))⟫_ℂ := by
            ext ζ; dsimp only [F_ε, T₀]
            rw [h_cut_eq, h_L_eq, ContinuousLinearMap.adjoint_inner_left]
          rw [h_eq]
          have h_proj_diff : Differentiable ℂ (fun ζ => projR (Function.update w₀ k ζ)) :=
            differentiable_pi.mpr fun j => by
              dsimp only [projR]
              by_cases hjk : (⟨i_cut.val + 1 + j.val, by omega⟩ : Fin S.card) = k
              · rw [hjk]; simp only [Function.update_self]; exact differentiable_id
              · simp only [Function.update_of_ne hjk]; exact differentiable_const _
          have h_in_box : projR w₀ ∈ TubeDomain (osBox θ_R) := h_projR_maps hw₀
          have h_da := (hΦR_weak (T₀.adjoint (Φ_L_ext (fun j => star (projL w₀ j)))) _
            h_in_box).differentiableAt
            ((isOpen_TubeDomain (isOpen_osBox θ_R)).mem_nhds h_in_box)
          have h_at : projR (Function.update w₀ k (w₀ k)) = projR w₀ := by
            rw [Function.update_eq_self]
          rw [← h_at] at h_da
          exact (differentiableAt_const _).mul
            (DifferentiableAt.comp
              (g := fun w => ⟪T₀.adjoint (Φ_L_ext fun j => star (projL w₀ j)), Φ_R_ext w⟫_ℂ)
              (f := fun ζ => projR (Function.update w₀ k ζ))
              (w₀ k) h_da h_proj_diff.differentiableAt)
    have hF_real : ∀ x : Fin S.card → ℝ, 2 * ε < Real.exp (x i_cut) →
        F_ε (fun i => (x i : ℂ)) =
          (∏ i : Fin S.card, logTimeDamp (x i : ℂ) ^ M) *
            𝒮 (m + 1) α (osBuildPoints m x_sp (osSubstTimes S t (fun i => Real.exp (x i))) 0) := by
      intro x hx
      dsimp only [F_ε]
      have h_L_arg : (fun j => star (projL (fun i => (x i : ℂ)) j)) =
          fun j => ((x ⟨j.val, by omega⟩ : ℝ) : ℂ) := by
        ext j; simp [projL]
      have h_R_arg : projR (fun i => (x i : ℂ)) =
          fun j => ((x ⟨i_cut.val + 1 + j.val, by omega⟩ : ℝ) : ℂ) := rfl
      rw [h_L_arg, h_R_arg, hΦL_real, hΦR_real]
      dsimp only [Φ_L, Φ_R]
      rw [map_smul, inner_smul_left, inner_smul_right]
      have h_conj_L : (starRingEnd ℂ) (∏ j : Fin i_cut.val, logTimeDamp (x ⟨j.val,
        by omega⟩ : ℂ) ^ M) =
          ∏ j : Fin i_cut.val, logTimeDamp (x ⟨j.val, by omega⟩ : ℂ) ^ M := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        congr 1
        dsimp [logTimeDamp]
        rw [map_div₀, map_pow, map_add, map_one, ← Complex.ofReal_exp, Complex.conj_ofReal]
      rw [h_conj_L]
      have h_exp_sub : Complex.exp (x i_cut : ℂ) - 2 * (ε : ℂ) =
          ((Real.exp (x i_cut) - 2 * ε : ℝ) : ℂ) := by
        rw [← Complex.ofReal_exp]; push_cast; ring
      rw [h_exp_sub]
      let t_full : Fin m → ℝ := osSubstTimes S t (fun i => Real.exp (x i))
      have ht_full : ∀ j : Fin m, 0 < t_full j :=
        osSubstTimes_pos S ht (fun i => Real.exp_pos (x i))
      have ht_r : t_full r = Real.exp (x i_cut) := osSubstTimes_orderEmbOfFin S t _ i_cut
      have h_tL_eq : (fun j : Fin (L - 1) =>
          osSubstTimes S t (fun i => if hi : i.val <
            i_cut.val then Real.exp (x ⟨i.val, by omega⟩) else 1)
            ⟨r.val - 1 - j.val, by omega⟩) =
          fun j : Fin (L - 1) => t_full ⟨r.val - 1 - j.val, by omega⟩ := by
        ext j
        dsimp only [t_full, osSubstTimes]
        by_cases hmem : (⟨r.val - 1 - j.val, by omega⟩ : Fin m) ∈ S
        · rw [dite_eq_left hmem, dite_eq_left hmem]
          let idx := (S.orderIsoOfFin rfl).symm ⟨⟨r.val - 1 - j.val, by omega⟩, hmem⟩
          have h_ord : S.orderEmbOfFin rfl idx = ⟨r.val - 1 - j.val, by omega⟩ := by
            have := (S.orderIsoOfFin rfl).apply_symm_apply ⟨⟨r.val - 1 - j.val, by omega⟩, hmem⟩
            exact congrArg Subtype.val this
          have h_lt : idx < i_cut := by
            rw [← (S.orderEmbOfFin rfl).lt_iff_lt, h_ord]
            change r.val - 1 - j.val < r.val
            omega
          change (if hi : idx.val < i_cut.val then Real.exp (x ⟨idx.val, by omega⟩) else 1) =
            Real.exp (x idx)
          rw [dite_eq_left (Fin.lt_def.mp h_lt)]
        · rw [dite_eq_right hmem, dite_eq_right hmem]
      have h_tR_eq : (fun j : Fin (R - 1) =>
          osSubstTimes S t (fun i => if hi : i_cut.val < i.val then
            Real.exp (x ⟨i_cut.val + 1 + (i.val - i_cut.val - 1), by omega⟩) else 1)
            ⟨r.val + 1 + j.val, by omega⟩) =
          fun j : Fin (R - 1) => t_full ⟨r.val + 1 + j.val, by omega⟩ := by
        ext j
        dsimp only [t_full, osSubstTimes]
        by_cases hmem : (⟨r.val + 1 + j.val, by omega⟩ : Fin m) ∈ S
        · rw [dite_eq_left hmem, dite_eq_left hmem]
          let idx := (S.orderIsoOfFin rfl).symm ⟨⟨r.val + 1 + j.val, by omega⟩, hmem⟩
          have h_ord : S.orderEmbOfFin rfl idx = ⟨r.val + 1 + j.val, by omega⟩ := by
            have := (S.orderIsoOfFin rfl).apply_symm_apply ⟨⟨r.val + 1 + j.val, by omega⟩, hmem⟩
            exact congrArg Subtype.val this
          have h_gt : i_cut < idx := by
            rw [← (S.orderEmbOfFin rfl).lt_iff_lt, h_ord]
            change r.val < r.val + 1 + j.val
            omega
          change (if hi : i_cut.val < idx.val then
            Real.exp (x ⟨i_cut.val + 1 + (idx.val - i_cut.val - 1), by omega⟩) else 1) =
            Real.exp (x idx)
          rw [dite_eq_left (Fin.lt_def.mp h_gt)]
          congr 2; ext; dsimp; omega
        · rw [dite_eq_right hmem, dite_eq_right hmem]
      have h_xL_eq : mkXL (fun j => x ⟨j.val, by omega⟩) =
          ⟨osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega))
            (fun j => t_full ⟨r.val - 1 - j.val, by omega⟩) ε ∘ finCongr (by omega), by
            have h_mem := osBuildPoints_mem_posOrderedEuclidN (L - 1)
              (x_sp_L ∘ finCongr (by omega))
              (fun j : Fin (L - 1) => ht_full ⟨r.val - 1 - j.val, by omega⟩) hε
            refine ⟨fun i => h_mem.1 _, fun i hi => h_mem.2 _ (by dsimp; omega)⟩⟩ := by
        refine Subtype.ext ?_
        dsimp only [mkXL]
        rw [h_tL_eq]
      have h_xR_eq : mkXR (fun j => x ⟨i_cut.val + 1 + j.val, by omega⟩) =
          ⟨osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega))
            (fun j => t_full ⟨r.val + 1 + j.val, by omega⟩) ε ∘ finCongr (by omega), by
            have h_mem := osBuildPoints_mem_posOrderedEuclidN (R - 1)
              (x_sp_R ∘ finCongr (by omega))
              (fun j : Fin (R - 1) => ht_full ⟨r.val + 1 + j.val, by omega⟩) hε
            refine ⟨fun i => h_mem.1 (finCongr (by omega) i), fun i hi => ?_⟩
            exact h_mem.2 (finCongr (by omega) i) (by dsimp; omega)⟩ := by
        refine Subtype.ext ?_
        dsimp only [mkXR]
        rw [h_tR_eq]
      rw [h_xL_eq, h_xR_eq, ← ht_r,
        inner_osLeftState_osContractionSemigroup_osBasis_eq_schwinger hOS hcontr m r α x_sp
          ht_full hε (by rwa [ht_r])]
      have h_prod_split : (∏ i : Fin S.card, logTimeDamp (x i : ℂ) ^ M) =
          logTimeDamp (x i_cut : ℂ) ^ M *
            (∏ j : Fin i_cut.val, logTimeDamp (x ⟨j.val, by omega⟩ : ℂ) ^ M) *
            (∏ j : Fin (S.card - 1 - i_cut.val),
              logTimeDamp (x ⟨i_cut.val + 1 + j.val, by omega⟩ : ℂ) ^ M) := by
        have h_u : (Finset.univ : Finset (Fin S.card)) =
            insert i_cut ((Finset.univ.filter fun i : Fin S.card => i.val < i_cut.val) ∪
              (Finset.univ.filter fun i : Fin S.card => i_cut.val < i.val)) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
            true_and, Fin.ext_iff, true_iff]
          omega
        have h_not : i_cut ∉ (Finset.univ.filter fun i : Fin S.card => i.val < i_cut.val) ∪
            (Finset.univ.filter fun i : Fin S.card => i_cut.val < i.val) := by
          simp
        have h_disj : Disjoint (Finset.univ.filter fun i : Fin S.card => i.val < i_cut.val)
            (Finset.univ.filter fun i : Fin S.card => i_cut.val < i.val) := by
          rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
        rw [h_u, Finset.prod_insert h_not, Finset.prod_union h_disj, mul_assoc]
        congr 1
        have h_pL : (∏ i : Fin S.card with i.val < i_cut.val, logTimeDamp (x i : ℂ) ^ M) =
            ∏ j : Fin i_cut.val, logTimeDamp (x ⟨j.val, by omega⟩ : ℂ) ^ M := by
          refine Finset.prod_bij (fun (i : Fin S.card) hi =>
            (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin i_cut.val)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h
            have h1 : i₁.val = i₂.val := congrArg (Fin.val : Fin i_cut.val → ℕ) h
            exact Fin.ext h1
          · intro b _
            refine ⟨⟨b.val, by omega⟩,
              by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact b.isLt,
              by ext; rfl⟩
          · intro i _; rfl
        have h_pR : (∏ i : Fin S.card with i_cut.val < i.val, logTimeDamp (x i : ℂ) ^ M) =
            ∏ j : Fin (S.card - 1 - i_cut.val),
              logTimeDamp (x ⟨i_cut.val + 1 + j.val, by omega⟩ : ℂ) ^ M := by
          refine Finset.prod_bij (fun (i : Fin S.card) hi =>
            (⟨i.val - i_cut.val - 1, by simp at hi; omega⟩ : Fin (S.card - 1 - i_cut.val)))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ h
            simp at hi₁ hi₂
            have h1 := congrArg Fin.val h; dsimp at h1; ext; omega
          · intro b _
            refine ⟨⟨i_cut.val + 1 + b.val, by omega⟩,
              by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
              by ext; dsimp; omega⟩
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have h_idx : i = ⟨i_cut.val + 1 + (i.val - i_cut.val - 1), by omega⟩ := by
              ext; dsimp; omega
            conv_lhs => rw [h_idx]
        rw [h_pL, h_pR]
      rw [h_prod_split]
      ring
    have hF_bdd : ∀ w ∈ TubeDomain U_cut, 2 * ε < (Complex.exp (w i_cut)).re →
        ‖F_ε w‖ ≤ ‖logTimeDamp (w i_cut)‖ ^ M * Real.sqrt (B_L * B_R) * (1 + (2 * ε)⁻¹) ^ M := by
      intro w hw hre
      dsimp only [F_ε]
      rw [norm_mul, norm_pow]
      have h_in_le : ‖⟪Φ_L_ext (fun j => star (projL w j)),
          osContractionSemigroupTotal hOS hcontr (Complex.exp (w i_cut) - 2 * (ε : ℂ))
            (Φ_R_ext (projR w))⟫_ℂ‖ ≤
          ‖Φ_L_ext (fun j => star (projL w j))‖ * ‖Φ_R_ext (projR w)‖ := by
        calc ‖⟪Φ_L_ext (fun j => star (projL w j)),
              osContractionSemigroupTotal hOS hcontr (Complex.exp (w i_cut) - 2 * (ε : ℂ))
                (Φ_R_ext (projR w))⟫_ℂ‖
            ≤ ‖Φ_L_ext (fun j => star (projL w j))‖ *
                ‖osContractionSemigroupTotal hOS hcontr (Complex.exp (w i_cut) - 2 * (ε : ℂ))
                  (Φ_R_ext (projR w))‖ := norm_inner_le_norm _ _
          _ ≤ ‖Φ_L_ext (fun j => star (projL w j))‖ * ‖Φ_R_ext (projR w)‖ :=
              mul_le_mul_of_nonneg_left
                (norm_canonicalOSHolomorphicSemigroupTotal_apply_le _ _ _ _ _ _) (norm_nonneg _)
      have h_L_norm : ‖Φ_L_ext (fun j => star (projL w j))‖ ^ 2 ≤ B_L * (1 + (2 * ε)⁻¹) ^ M := by
        have h_sq : ‖Φ_L_ext (fun j => star (projL w j))‖ ^ 2 =
            ‖⟪Φ_L_ext (fun j => star (projL w j)), Φ_L_ext (fun j => star (projL w j))⟫_ℂ‖ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        rw [h_sq, hΦL_inner _ (h_projL_maps ⟨hw, hre⟩) _ (h_projL_maps ⟨hw, hre⟩)]
        have h_in_L : (fun j => star (star (projL w j))) ∈ TubeDomain (osBox θ_L) := fun j => by
          simpa [projL] using hw.1 ⟨j.val, by omega⟩ j.isLt
        exact hKL_bdd ε hε _ h_in_L _ (h_projL_maps ⟨hw, hre⟩)
      have h_R_norm : ‖Φ_R_ext (projR w)‖ ^ 2 ≤ B_R * (1 + (2 * ε)⁻¹) ^ M := by
        have h_sq : ‖Φ_R_ext (projR w)‖ ^ 2 = ‖⟪Φ_R_ext (projR w), Φ_R_ext (projR w)⟫_ℂ‖ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        rw [h_sq, hΦR_inner _ (h_projR_maps ⟨hw, hre⟩) _ (h_projR_maps ⟨hw, hre⟩)]
        have h_in_Rs : (fun j => star (projR w j)) ∈ TubeDomain (osBox θ_R) := fun j => by
          change |(star (projR w j)).im| < θ_R
          simpa using hw.2.2 ⟨i_cut.val + 1 + j.val, by omega⟩ (by dsimp; omega)
        exact hKR_bdd ε hε _ h_in_Rs _ (h_projR_maps ⟨hw, hre⟩)
      have h_prod_norm : ‖Φ_L_ext (fun j => star (projL w j))‖ * ‖Φ_R_ext (projR w)‖ ≤
          Real.sqrt (B_L * B_R) * (1 + (2 * ε)⁻¹) ^ M := by
        have hL1 := Real.le_sqrt_of_sq_le h_L_norm
        have hR1 := Real.le_sqrt_of_sq_le h_R_norm
        calc ‖Φ_L_ext (fun j => star (projL w j))‖ * ‖Φ_R_ext (projR w)‖
            ≤ Real.sqrt (B_L * (1 + (2 * ε)⁻¹) ^ M) * Real.sqrt (B_R * (1 + (2 * ε)⁻¹) ^ M) :=
              mul_le_mul hL1 hR1 (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = Real.sqrt ((B_L * B_R) * ((1 + (2 * ε)⁻¹) ^ M) ^ 2) := by
              rw [← Real.sqrt_mul (by positivity)]
              congr 1; ring
          _ = Real.sqrt (B_L * B_R) * (1 + (2 * ε)⁻¹) ^ M := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      calc ‖logTimeDamp (w i_cut)‖ ^ M *
            ‖⟪Φ_L_ext (fun j => star (projL w j)),
              osContractionSemigroupTotal hOS hcontr (Complex.exp (w i_cut) - 2 * (ε : ℂ))
                (Φ_R_ext (projR w))⟫_ℂ‖
          ≤ ‖logTimeDamp (w i_cut)‖ ^ M * (Real.sqrt (B_L * B_R) * (1 + (2 * ε)⁻¹) ^ M) :=
            mul_le_mul_of_nonneg_left (h_in_le.trans h_prod_norm) (by positivity)
        _ = ‖logTimeDamp (w i_cut)‖ ^ M * Real.sqrt (B_L * B_R) * (1 + (2 * ε)⁻¹) ^ M := by ring
    exact ⟨F_ε, hF_holo, hF_real, hF_bdd⟩
  classical
  let F_of : (ε : ℝ) → 0 < ε → (Fin S.card → ℂ) → ℂ := fun ε hε =>
    Classical.choose (h_eps_ext ε hε)
  have hF_of_spec : ∀ (ε : ℝ) (hε : 0 < ε),
      DifferentiableOn ℂ (F_of ε hε)
        { w ∈ TubeDomain U_cut | 2 * ε < (Complex.exp (w i_cut)).re } ∧
      (∀ x : Fin S.card → ℝ, 2 * ε < Real.exp (x i_cut) →
        F_of ε hε (fun i => (x i : ℂ)) =
          (∏ i : Fin S.card, logTimeDamp (x i : ℂ) ^ M) *
            𝒮 (m + 1) α (osBuildPoints m x_sp (osSubstTimes S t (fun i => Real.exp (x i))) 0)) ∧
      (∀ w ∈ TubeDomain U_cut, 2 * ε < (Complex.exp (w i_cut)).re →
        ‖F_of ε hε w‖ ≤ ‖logTimeDamp (w i_cut)‖ ^ M *
          Real.sqrt (B_L * B_R) * (1 + (2 * ε)⁻¹) ^ M) :=
    fun ε hε => Classical.choose_spec (h_eps_ext ε hε)
  have h_agree : ∀ (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (w : Fin S.card → ℂ),
      w ∈ TubeDomain U_cut → 2 * ε₁ < (Complex.exp (w i_cut)).re →
      2 * ε₂ < (Complex.exp (w i_cut)).re →
      F_of ε₁ hε₁ w = F_of ε₂ hε₂ w := by
    intro ε₁ ε₂ hε₁ hε₂ w hw h1 h2
    let ε := max ε₁ ε₂
    have hε : 0 < ε := lt_of_lt_of_le hε₁ (le_max_left _ _)
    have h_sub1 : { z ∈ TubeDomain U_cut | 2 * ε < (Complex.exp (z i_cut)).re } ⊆
        { z ∈ TubeDomain U_cut | 2 * ε₁ < (Complex.exp (z i_cut)).re } :=
      fun z hz => ⟨hz.1, lt_of_le_of_lt (by linarith [le_max_left ε₁ ε₂]) hz.2⟩
    have h_sub2 : { z ∈ TubeDomain U_cut | 2 * ε < (Complex.exp (z i_cut)).re } ⊆
        { z ∈ TubeDomain U_cut | 2 * ε₂ < (Complex.exp (z i_cut)).re } :=
      fun z hz => ⟨hz.1, lt_of_le_of_lt (by linarith [le_max_right ε₁ ε₂]) hz.2⟩
    refine os_cut_open_eqOn_of_real_eq hU_open hU_conv hU_zero i_cut
      (fun y hy => lt_trans hy.2.1 hθCpi) hε
      ((hF_of_spec ε₁ hε₁).1.mono h_sub1) ((hF_of_spec ε₂ hε₂).1.mono h_sub2)
      (fun x hx => by
        rw [(hF_of_spec ε₁ hε₁).2.1 x (lt_of_le_of_lt (by linarith [le_max_left ε₁ ε₂]) hx),
            (hF_of_spec ε₂ hε₂).2.1 x (lt_of_le_of_lt (by linarith [le_max_right ε₁ ε₂]) hx)])
      w ⟨hw, by dsimp [ε]; rw [mul_max_of_nonneg _ _ zero_le_two]; exact max_lt h1 h2⟩
  let F : (Fin S.card → ℂ) → ℂ := fun w =>
    if h : 0 < (Complex.exp (w i_cut)).re then
      F_of ((Complex.exp (w i_cut)).re / 4) (by positivity) w
    else 0
  have hF_eq_of : ∀ (ε : ℝ) (hε : 0 < ε) (w : Fin S.card → ℂ),
      w ∈ TubeDomain U_cut → 2 * ε < (Complex.exp (w i_cut)).re →
      F w = F_of ε hε w := by
    intro ε hε w hw hre
    have hpos : 0 < (Complex.exp (w i_cut)).re := lt_trans (by positivity) hre
    dsimp only [F]
    rw [dite_eq_left hpos]
    exact h_agree ((Complex.exp (w i_cut)).re / 4) ε (by positivity) hε w hw (by linarith) hre
  refine ⟨F, ?_, ?_, ?_⟩
  · intro w₀ hw₀
    have hpos : 0 < (Complex.exp (w₀ i_cut)).re :=
      (re_pos_iff_exists_exp _).mpr ⟨w₀ i_cut, lt_trans hw₀.2.1 hθCpi, rfl⟩
    let ε₀ : ℝ := (Complex.exp (w₀ i_cut)).re / 4
    have hε₀ : 0 < ε₀ := by positivity
    let V₀ : Set (Fin S.card → ℂ) :=
      { w ∈ TubeDomain U_cut | 2 * ε₀ < (Complex.exp (w i_cut)).re }
    have hV₀_open : IsOpen V₀ :=
      (isOpen_TubeDomain hU_open).inter
        (isOpen_lt continuous_const
          (Complex.continuous_re.comp (Complex.continuous_exp.comp (continuous_apply i_cut))))
    have hw₀_V₀ : w₀ ∈ V₀ := ⟨hw₀, by dsimp [ε₀]; linarith⟩
    have h_diff_V₀ : DifferentiableOn ℂ F V₀ :=
      (hF_of_spec ε₀ hε₀).1.congr fun w hw => hF_eq_of ε₀ hε₀ w hw.1 hw.2
    exact (h_diff_V₀.differentiableAt (hV₀_open.mem_nhds hw₀_V₀)).differentiableWithinAt
  · intro x
    have hx_in : (fun i => (x i : ℂ)) ∈ TubeDomain U_cut := by
      change (fun i => ((x i : ℂ)).im) ∈ U_cut
      have hz : (fun i : Fin S.card => ((x i : ℂ)).im) = 0 := by ext i; simp
      rw [hz]; exact hU_zero
    have hre : (Complex.exp (x i_cut : ℂ)).re = Real.exp (x i_cut) := by
      rw [← Complex.ofReal_exp, Complex.ofReal_re]
    let ε₀ : ℝ := Real.exp (x i_cut) / 4
    have hε₀ : 0 < ε₀ := by positivity
    rw [hF_eq_of ε₀ hε₀ _ hx_in (by rw [hre]; dsimp [ε₀]; linarith [Real.exp_pos (x i_cut)])]
    exact (hF_of_spec ε₀ hε₀).2.1 x (by dsimp [ε₀]; linarith [Real.exp_pos (x i_cut)])
  · intro w hw
    have hpos : 0 < (Complex.exp (w i_cut)).re :=
      (re_pos_iff_exists_exp _).mpr ⟨w i_cut, lt_trans hw.2.1 hθCpi, rfl⟩
    let ε₀ : ℝ := (Complex.exp (w i_cut)).re / 4
    have hε₀ : 0 < ε₀ := by positivity
    rw [hF_eq_of ε₀ hε₀ w hw (by dsimp [ε₀]; linarith)]
    have h_bd := (hF_of_spec ε₀ hε₀).2.2 w hw (by dsimp [ε₀]; linarith)
    have h_damp_le : ‖logTimeDamp (w i_cut)‖ * (1 + (2 * ε₀)⁻¹) ≤ 4 / Real.cos θ_cut := by
      have h_2eps : (2 * ε₀)⁻¹ = 2 * ((Complex.exp (w i_cut)).re)⁻¹ := by
        dsimp [ε₀]; field_simp [hpos.ne']; ring
      rw [h_2eps]
      have h1 := one_add_exp_re_inv_mul_logTimeDamp_le hθCpi hw.2.1.le
      have h2 : 1 + 2 * ((Complex.exp (w i_cut)).re)⁻¹ ≤
          2 * (1 + ((Complex.exp (w i_cut)).re)⁻¹) := by linarith
      calc ‖logTimeDamp (w i_cut)‖ * (1 + 2 * ((Complex.exp (w i_cut)).re)⁻¹)
          ≤ 2 * (‖logTimeDamp (w i_cut)‖ * (1 + ((Complex.exp (w i_cut)).re)⁻¹)) := by
            nlinarith [norm_nonneg (logTimeDamp (w i_cut))]
        _ ≤ 2 * (2 / Real.cos θ_cut) := by linarith
        _ = 4 / Real.cos θ_cut := by ring
    calc ‖F_of ε₀ hε₀ w‖
        ≤ ‖logTimeDamp (w i_cut)‖ ^ M * Real.sqrt (B_L * B_R) * (1 + (2 * ε₀)⁻¹) ^ M := h_bd
      _ = Real.sqrt (B_L * B_R) * (‖logTimeDamp (w i_cut)‖ * (1 + (2 * ε₀)⁻¹)) ^ M := by
          rw [mul_pow]; ring
      _ ≤ Real.sqrt (B_L * B_R) * (4 / Real.cos θ_cut) ^ M :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h_damp_le M) (Real.sqrt_nonneg _)

lemma two_mul_factorial_mul_le (L R : ℕ) :
    ((2 * L).factorial : ℝ) * ((2 * R).factorial : ℝ) ≤
      (4 : ℝ) ^ (L + R) * (((L + R).factorial : ℝ) ^ 2) := by
  have h_nat : (2 * L).factorial * (2 * R).factorial ≤ 4 ^ (L + R) * (L + R).factorial ^ 2 := by
    have h1 : (2 * L).factorial * (2 * R).factorial ≤ (2 * L + 2 * R).factorial :=
      Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (2 *
        L) (2 * R))
    have h2 : 2 * L + 2 * R = (L + R) + (L + R) := by omega
    rw [h2] at h1
    have h3 : ((L + R) + (L + R)).factorial =
        Nat.choose ((L + R) + (L + R)) (L + R) * (L + R).factorial * (L + R).factorial := by
      have hc := Nat.add_choose_mul_factorial_mul_factorial (L + R) (L + R)
      linarith
    have h4 : Nat.choose ((L + R) + (L + R)) (L + R) ≤ 2 ^ ((L + R) + (L + R)) := by
      calc Nat.choose ((L + R) + (L + R)) (L + R)
          ≤ ∑ k ∈ Finset.range (((L + R) + (L + R)) + 1),
              Nat.choose ((L + R) + (L + R)) k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))
        _ = 2 ^ ((L + R) + (L + R)) := Nat.sum_range_choose _
    have h5 : 2 ^ ((L + R) + (L + R)) = 4 ^ (L + R) := by
      rw [← two_mul, pow_mul]; norm_num
    rw [h5] at h4
    calc (2 * L).factorial * (2 * R).factorial
        ≤ ((L + R) + (L + R)).factorial := h1
      _ = Nat.choose ((L + R) + (L + R)) (L + R) * ((L + R).factorial ^ 2) := by
          rw [h3, sq, mul_assoc]
      _ ≤ 4 ^ (L + R) * ((L + R).factorial ^ 2) :=
          Nat.mul_le_mul_right _ h4
  exact_mod_cast h_nat

lemma inner_osLeftState_osLeftState {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (j : ℕ) (α : Fin j → ι)
    (x y : posOrderedEuclidN j) :
    ⟪osLeftState D j α x, osLeftState D j α y⟫_ℂ =
      ∑ γ : Fin j → ι, (∏ i : Fin j, S.C (α i) (γ i)) *
        D.𝒮 (j + j) (osConcatIdx j j α γ) (osConcatPoint j j x.val y.val) := by
  conv_lhs => rhs; unfold osLeftState
  rw [inner_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [inner_smul_right, inner_osLeftState_osBasis]

lemma inner_osBasis_osBasis_eq {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (j : ℕ) (α : Fin j → ι)
    (x y : posOrderedEuclidN j) :
    ⟪osBasis D ⟨j, (α, x)⟩, osBasis D ⟨j, (α, y)⟩⟫_ℂ =
      ∑ γ : Fin j → ι, (∏ i : Fin j, S.C (α i) (γ i)) *
        D.𝒮 (j + j) (osConcatIdx j j γ α) (osConcatPoint j j x.val y.val) := by
  exact inner_osBasis D ⟨j, (α, x)⟩ ⟨j, (α, y)⟩

lemma fin_card_filter_lt {n : ℕ} (c : Fin n) :
    (Finset.univ.filter fun a : Fin n => a < c).card = c.val := by
  have h_eq : (Finset.univ.filter fun a : Fin n => a <
    c).card = (Finset.univ : Finset (Fin c.val)).card := by
    refine Finset.card_bij (fun (a : Fin n) ha =>
      (⟨a.val, Fin.lt_def.mp (Finset.mem_filter.mp ha).2⟩ : Fin c.val)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin c.val → ℕ) h)
    · intro b _
      refine ⟨⟨b.val, lt_trans b.isLt c.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr b.isLt⟩, by ext; rfl⟩
  simpa using h_eq

lemma orderIsoOfFin_symm_val_eq_card_filter_lt {α : Type*} [LinearOrder α]
    (S : Finset α) {x : α} (hx : x ∈ S) :
    ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩).val = (S.filter fun a => a < x).card := by
  have h_bi : (S.filter fun a => a < x).card =
      (Finset.univ.filter fun a : Fin S.card => a < (S.orderIsoOfFin rfl).symm ⟨x, hx⟩).card := by
    refine Finset.card_bij (fun a ha =>
      (S.orderIsoOfFin rfl).symm ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [← (S.orderIsoOfFin rfl).lt_iff_lt, (S.orderIsoOfFin rfl).apply_symm_apply,
        (S.orderIsoOfFin rfl).apply_symm_apply]
      exact ha.2
    · intro a₁ _ a₂ _ h
      exact congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective h)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨(S.orderIsoOfFin rfl b).val, Finset.mem_filter.mpr ⟨(S.orderIsoOfFin rfl b).2, ?_⟩,
        ?_⟩
      · have hlt := (S.orderIsoOfFin rfl).lt_iff_lt.mpr hb
        rw [(S.orderIsoOfFin rfl).apply_symm_apply] at hlt
        exact hlt
      · exact (S.orderIsoOfFin rfl).symm_apply_apply b
  rw [h_bi, fin_card_filter_lt]

lemma orderIsoOfFin_symm_val_add_card_gt {α : Type*} [LinearOrder α]
    (S : Finset α) {x : α} (hx : x ∈ S) :
    ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩).val + 1 + (S.filter fun a => x < a).card = S.card := by
  rw [orderIsoOfFin_symm_val_eq_card_filter_lt S hx]
  have h_u : S = insert x ((S.filter fun a => a < x) ∪ (S.filter fun a => x < a)) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha
      rcases lt_trichotomy a x with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨ha, hlt⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨ha, hgt⟩)
    · rintro (rfl | ⟨ha, _⟩ | ⟨ha, _⟩) <;> assumption
  have h_not : x ∉ (S.filter fun a => a < x) ∪ (S.filter fun a => x < a) := by simp
  have h_disj : Disjoint (S.filter fun a => a < x) (S.filter fun a => x < a) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have h_c := congrArg Finset.card h_u
  rw [Finset.card_insert_of_notMem h_not, Finset.card_union_of_disjoint h_disj] at h_c
  omega

def OSDampedSubsetBound {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι} (_hOS : OSAxioms Rrep Sstr η 𝒮)
    (M k_lim : ℕ) (θ K_bd B_bd : ℝ) : Prop :=
  ∀ (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (S : Finset (Fin m)) (t : Fin m → ℝ),
    S.card ≤ k_lim → (∀ j ∉ S, 0 < t j) →
    ∃ F : (Fin S.card → ℂ) → ℂ,
      DifferentiableOn ℂ F (TubeDomain (osBox θ)) ∧
      (∀ x : Fin S.card → ℝ,
        F (fun i => (x i : ℂ)) =
          (∏ i : Fin S.card, logTimeDamp (x i : ℂ) ^ M) *
            𝒮 (m + 1) α
              (osBuildPoints m x_sp (osSubstTimes S t (fun i => Real.exp (x i))) 0)) ∧
      (∀ w ∈ TubeDomain (osBox θ),
        ‖F w‖ ≤ K_bd * B_bd ^ (m + 1) * (((m + 1).factorial : ℝ) ^ M) *
          ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M)

def osDoubledLeftS {m : ℕ} (S : Finset (Fin m)) (i_cut : Fin S.card) :
    Finset (Fin (2 * ((S.orderEmbOfFin rfl i_cut).val + 1) - 1)) :=
  let r := S.orderEmbOfFin rfl i_cut
  Finset.univ.filter fun j : Fin (2 * (r.val + 1) - 1) =>
    if h1 : j.val < r.val then (⟨j.val, by omega⟩ : Fin m) ∈ S
    else if h2 : j.val = r.val then False
    else (⟨r.val - 1 - (j.val - (r.val + 1)), by omega⟩ : Fin m) ∈ S

lemma mem_osDoubledLeftS_of_lt {m : ℕ} (S : Finset (Fin m)) (i_cut : Fin S.card)
    (j : Fin (2 * ((S.orderEmbOfFin rfl i_cut).val + 1) - 1))
    (h1 : j.val < (S.orderEmbOfFin rfl i_cut).val) :
    j ∈ osDoubledLeftS S i_cut ↔ (⟨j.val, by omega⟩ : Fin m) ∈ S := by
  simp only [osDoubledLeftS, Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left h1]

lemma notMem_osDoubledLeftS_mid {m : ℕ} (S : Finset (Fin m)) (i_cut : Fin S.card)
    (j : Fin (2 * ((S.orderEmbOfFin rfl i_cut).val + 1) - 1))
    (h2 : j.val = (S.orderEmbOfFin rfl i_cut).val) :
    j ∉ osDoubledLeftS S i_cut := by
  simp only [osDoubledLeftS, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dite_eq_right (by omega), dite_eq_left h2]
  exact not_false

lemma mem_osDoubledLeftS_of_gt {m : ℕ} (S : Finset (Fin m)) (i_cut : Fin S.card)
    (j : Fin (2 * ((S.orderEmbOfFin rfl i_cut).val + 1) - 1))
    (h3 : (S.orderEmbOfFin rfl i_cut).val < j.val) :
    j ∈ osDoubledLeftS S i_cut ↔
      (⟨(S.orderEmbOfFin rfl i_cut).val - 1 - (j.val - ((S.orderEmbOfFin rfl i_cut).val + 1)),
        by omega⟩ : Fin m) ∈ S := by
  simp only [osDoubledLeftS, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

lemma osDoubledLeftS_card {m : ℕ} (S : Finset (Fin m)) (i_cut : Fin S.card) :
    (osDoubledLeftS S i_cut).card = 2 * i_cut.val := by
  let r := S.orderEmbOfFin rfl i_cut
  let L := r.val + 1
  let m2 := 2 * L - 1
  let S2 := osDoubledLeftS S i_cut
  let S2L := S2.filter fun j : Fin m2 => j.val < r.val
  let S2R := S2.filter fun j : Fin m2 => r.val < j.val
  have h_union : S2 = S2L ∪ S2R := by
    ext j
    simp only [S2L, S2R, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy j.val r.val with h1 | h2 | h3
      · exact Or.inl ⟨h, h1⟩
      · exact absurd h (notMem_osDoubledLeftS_mid S i_cut j h2)
      · exact Or.inr ⟨h, h3⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have h_disj : Disjoint S2L S2R := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [S2L, S2R, Finset.mem_filter] at h1 h2; omega
  change S2.card = 2 * i_cut.val
  rw [h_union, Finset.card_union_of_disjoint h_disj]
  have h_cardL : S2L.card = i_cut.val := by
    have h_eq : S2L.card = (Finset.univ : Finset (Fin i_cut.val)).card := by
      refine Finset.card_bij (fun (j : Fin m2) hj =>
        let hj_lt : j.val < r.val := (Finset.mem_filter.mp hj).2
        let hj' : (⟨j.val, by omega⟩ : Fin m) ∈ S :=
          (mem_osDoubledLeftS_of_lt S i_cut j hj_lt).mp (Finset.mem_filter.mp hj).1
        let idx := (S.orderIsoOfFin rfl).symm ⟨⟨j.val, by omega⟩, hj'⟩
        (⟨idx.val, by
          have h_ord : S.orderEmbOfFin rfl idx = ⟨j.val, by omega⟩ :=
            congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
          have h_lt : idx < i_cut := by
            rw [← (S.orderEmbOfFin rfl).lt_iff_lt, h_ord]
            change j.val < r.val; exact hj_lt
          exact Fin.lt_def.mp h_lt⟩ : Fin i_cut.val)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 : ((S.orderIsoOfFin rfl).symm ⟨⟨j₁.val, _⟩, _⟩ : Fin S.card) =
            (S.orderIsoOfFin rfl).symm ⟨⟨j₂.val, _⟩, _⟩ :=
          Fin.ext (congrArg (Fin.val : Fin i_cut.val → ℕ) h)
        have h2 := (S.orderIsoOfFin rfl).symm.injective h1
        exact Fin.ext (congrArg (fun a : S => a.val.val) h2)
      · intro b _
        let e := S.orderEmbOfFin rfl ⟨b.val, by omega⟩
        have he_lt : e.val < r.val := by
          have : (⟨b.val, by omega⟩ : Fin S.card) < i_cut := Fin.lt_def.mpr b.isLt
          exact (S.orderEmbOfFin rfl).lt_iff_lt.mpr this
        refine ⟨⟨e.val, by omega⟩, ?_, ?_⟩
        · simp only [S2L, Finset.mem_filter]
          exact ⟨(mem_osDoubledLeftS_of_lt S i_cut ⟨e.val, by omega⟩ he_lt).mpr
            (S.orderEmbOfFin_mem rfl ⟨b.val, by omega⟩), he_lt⟩
        · ext
          dsimp only
          have h_inv : (S.orderIsoOfFin rfl).symm ⟨e, S.orderEmbOfFin_mem rfl ⟨b.val, by omega⟩⟩ =
              ⟨b.val, by omega⟩ := (S.orderIsoOfFin rfl).symm_apply_apply ⟨b.val, by omega⟩
          exact congrArg Fin.val h_inv
    simpa using h_eq
  have h_cardR : S2R.card = i_cut.val := by
    have h_eq : S2R.card = (Finset.univ : Finset (Fin i_cut.val)).card := by
      refine Finset.card_bij (fun (j : Fin m2) hj =>
        let hj_gt : r.val < j.val := (Finset.mem_filter.mp hj).2
        let hj' : (⟨r.val - 1 - (j.val - (r.val + 1)), by omega⟩ : Fin m) ∈ S :=
          (mem_osDoubledLeftS_of_gt S i_cut j hj_gt).mp (Finset.mem_filter.mp hj).1
        let idx := (S.orderIsoOfFin rfl).symm ⟨⟨r.val - 1 - (j.val - (r.val + 1)), by omega⟩, hj'⟩
        (⟨idx.val, by
          have h_ord : S.orderEmbOfFin rfl idx = ⟨r.val - 1 - (j.val - (r.val + 1)), by omega⟩ :=
            congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
          have h_lt : idx < i_cut := by
            rw [← (S.orderEmbOfFin rfl).lt_iff_lt, h_ord]
            change r.val - 1 - (j.val - (r.val + 1)) < r.val; omega
          exact Fin.lt_def.mp h_lt⟩ : Fin i_cut.val)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ h
        have hj1_gt : r.val < j₁.val := (Finset.mem_filter.mp hj₁).2
        have hj2_gt : r.val < j₂.val := (Finset.mem_filter.mp hj₂).2
        have h1 : ((S.orderIsoOfFin rfl).symm ⟨⟨r.val - 1 - (j₁.val - (r.val + 1)), _⟩,
          _⟩ : Fin S.card) =
            (S.orderIsoOfFin rfl).symm ⟨⟨r.val - 1 - (j₂.val - (r.val + 1)), _⟩, _⟩ :=
          Fin.ext (congrArg (Fin.val : Fin i_cut.val → ℕ) h)
        have h2 := (S.orderIsoOfFin rfl).symm.injective h1
        have h3 : r.val - 1 - (j₁.val - (r.val + 1)) = r.val - 1 - (j₂.val - (r.val + 1)) :=
          congrArg (fun a : S => a.val.val) h2
        ext; omega
      · intro b _
        let e := S.orderEmbOfFin rfl ⟨b.val, by omega⟩
        have he_lt : e.val < r.val := by
          have : (⟨b.val, by omega⟩ : Fin S.card) < i_cut := Fin.lt_def.mpr b.isLt
          exact (S.orderEmbOfFin rfl).lt_iff_lt.mpr this
        refine ⟨⟨L + (r.val - 1 - e.val), by omega⟩, ?_, ?_⟩
        · simp only [S2R, Finset.mem_filter]
          refine ⟨(mem_osDoubledLeftS_of_gt S i_cut ⟨L + (r.val - 1 - e.val),
            by omega⟩ (by dsimp [L]; omega)).mpr ?_,
            by dsimp [L]; omega⟩
          have h_eq_e : (⟨r.val - 1 - (L + (r.val - 1 - e.val) - (r.val + 1)),
            by omega⟩ : Fin m) = e := by
            ext; dsimp [L]; omega
          rw [h_eq_e]
          exact S.orderEmbOfFin_mem rfl ⟨b.val, by omega⟩
        · ext
          dsimp only
          have h_eq_e : (⟨r.val - 1 - (L + (r.val - 1 - e.val) - (r.val + 1)),
            by omega⟩ : Fin m) = e := by
            ext; dsimp [L]; omega
          have h_inv : (S.orderIsoOfFin rfl).symm
              ⟨⟨r.val - 1 - (L + (r.val - 1 - e.val) - (r.val + 1)), by omega⟩, by
                rw [h_eq_e]; exact S.orderEmbOfFin_mem rfl ⟨b.val, by omega⟩⟩ =
              ⟨b.val, by omega⟩ := by
            have h_sub : (⟨⟨r.val - 1 - (L + (r.val - 1 - e.val) - (r.val + 1)), by omega⟩, by
                rw [h_eq_e]; exact S.orderEmbOfFin_mem rfl ⟨b.val, by omega⟩⟩ : S) =
                ⟨e, S.orderEmbOfFin_mem rfl ⟨b.val, by omega⟩⟩ := Subtype.ext h_eq_e
            rw [h_sub]
            exact (S.orderIsoOfFin rfl).symm_apply_apply ⟨b.val, by omega⟩
          exact congrArg Fin.val h_inv
    simpa using h_eq
  omega

def osDoubledLeftT {m : ℕ} (S : Finset (Fin m)) (t : Fin m → ℝ) (i_cut : Fin S.card) (ε : ℝ) :
    Fin (2 * ((S.orderEmbOfFin rfl i_cut).val + 1) - 1) → ℝ :=
  let r := S.orderEmbOfFin rfl i_cut
  fun j =>
    if h1 : j.val < r.val then t ⟨j.val, by omega⟩
    else if h2 : j.val = r.val then 2 * ε
    else t ⟨r.val - 1 - (j.val - (r.val + 1)), by omega⟩

lemma osDoubledLeftT_pos {m : ℕ} (S : Finset (Fin m)) {t : Fin m → ℝ}
    (ht : ∀ j ∉ S, 0 < t j) (i_cut : Fin S.card) {ε : ℝ} (hε : 0 < ε) :
    ∀ j ∉ osDoubledLeftS S i_cut, 0 < osDoubledLeftT S t i_cut ε j := by
  let r := S.orderEmbOfFin rfl i_cut
  intro j hj
  dsimp only [osDoubledLeftT]
  rcases lt_trichotomy j.val r.val with h1 | h2 | h3
  · rw [dite_eq_left h1]
    exact ht _ fun hmem => hj ((mem_osDoubledLeftS_of_lt S i_cut j h1).mpr hmem)
  · rw [dite_eq_right (by omega), dite_eq_left h2]; positivity
  · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    exact ht _ fun hmem => hj ((mem_osDoubledLeftS_of_gt S i_cut j h3).mpr hmem)

lemma osDoubledLeft_prod_compl {m : ℕ} (M : ℕ) (S : Finset (Fin m)) (t : Fin m → ℝ)
    (i_cut : Fin S.card) (ε : ℝ) :
    (∏ j ∈ (osDoubledLeftS S i_cut)ᶜ, (1 + (osDoubledLeftT S t i_cut ε j)⁻¹) ^ M) =
      (1 + (2 * ε)⁻¹) ^ M *
        (∏ j ∈ Sᶜ.filter (fun j : Fin m => j.val < (S.orderEmbOfFin rfl i_cut).val),
          (1 + (t j)⁻¹) ^ M) ^ 2 := by
  let r := S.orderEmbOfFin rfl i_cut
  let m2 := 2 * (r.val + 1) - 1
  let S2 := osDoubledLeftS S i_cut
  let Cmid : Fin m2 := ⟨r.val, by omega⟩
  have hCmid_mem : Cmid ∈ S2ᶜ := Finset.mem_compl.mpr (notMem_osDoubledLeftS_mid S i_cut Cmid rfl)
  let CL := S2ᶜ.filter fun j : Fin m2 => j.val < r.val
  let CR := S2ᶜ.filter fun j : Fin m2 => r.val < j.val
  have h_part : S2ᶜ = insert Cmid (CL ∪ CR) := by
    ext j
    simp only [CL, CR, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
      Fin.ext_iff, Cmid]
    constructor
    · intro hj
      rcases lt_trichotomy j.val r.val with h1 | h2 | h3
      · exact Or.inr (Or.inl ⟨hj, h1⟩)
      · exact Or.inl h2
      · exact Or.inr (Or.inr ⟨hj, h3⟩)
    · rintro (h2 | ⟨hj, _⟩ | ⟨hj, _⟩)
      · have hj_eq : j = Cmid := Fin.ext h2
        rw [hj_eq]; exact Finset.mem_compl.mp hCmid_mem
      · exact hj
      · exact hj
  have h_not : Cmid ∉ CL ∪ CR := by simp [CL, CR, Cmid]
  have h_disj : Disjoint CL CR := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp [CL, CR] at h1 h2; omega
  change (∏ j ∈ S2ᶜ, (1 + (osDoubledLeftT S t i_cut ε j)⁻¹) ^ M) = _
  rw [h_part, Finset.prod_insert h_not, Finset.prod_union h_disj]
  have h_mid_val : osDoubledLeftT S t i_cut ε Cmid = 2 * ε := by
    dsimp only [osDoubledLeftT, Cmid]
    rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]
  rw [h_mid_val, sq]
  congr 1
  have h_pL : (∏ j ∈ CL, (1 + (osDoubledLeftT S t i_cut ε j)⁻¹) ^ M) =
      ∏ j ∈ Sᶜ.filter (fun j : Fin m => j.val < r.val), (1 + (t j)⁻¹) ^ M := by
    refine Finset.prod_bij (fun (j : Fin m2) hj =>
      (⟨j.val, by simp [CL] at hj; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [CL, Finset.mem_filter, Finset.mem_compl] at hj ⊢
      exact ⟨fun hmem => hj.1 ((mem_osDoubledLeftS_of_lt S i_cut j hj.2).mpr hmem), hj.2⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_compl] at hb
      refine ⟨⟨b.val, by omega⟩, ?_, by ext; rfl⟩
      simp only [CL, Finset.mem_filter, Finset.mem_compl]
      exact ⟨fun hmem => hb.1 ((mem_osDoubledLeftS_of_lt S i_cut ⟨b.val, by omega⟩ hb.2).mp hmem),
        hb.2⟩
    · intro j hj
      simp only [CL, Finset.mem_filter] at hj
      dsimp only [osDoubledLeftT]; rw [dite_eq_left hj.2]
  have h_pR : (∏ j ∈ CR, (1 + (osDoubledLeftT S t i_cut ε j)⁻¹) ^ M) =
      ∏ j ∈ Sᶜ.filter (fun j : Fin m => j.val < r.val), (1 + (t j)⁻¹) ^ M := by
    refine Finset.prod_bij (fun (j : Fin m2) hj =>
      (⟨r.val - 1 - (j.val - (r.val + 1)), by simp [CR] at hj; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [CR, Finset.mem_filter, Finset.mem_compl] at hj ⊢
      exact ⟨fun hmem => hj.1 ((mem_osDoubledLeftS_of_gt S i_cut j hj.2).mpr hmem), by omega⟩
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [CR, Finset.mem_filter] at hj₁ hj₂
      have h1 : r.val - 1 - (j₁.val - (r.val + 1)) = r.val - 1 - (j₂.val - (r.val + 1)) :=
        congrArg (Fin.val : Fin m → ℕ) h
      ext; omega
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_compl] at hb
      refine ⟨⟨(r.val + 1) + (r.val - 1 - b.val), by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [CR, Finset.mem_filter, Finset.mem_compl]
      refine ⟨fun hmem => hb.1 ?_, by omega⟩
      have h_mem' := (mem_osDoubledLeftS_of_gt S i_cut ⟨(r.val + 1) + (r.val - 1 - b.val), by omega⟩
        (by dsimp; omega)).mp hmem
      have h_eq_b : (⟨r.val - 1 - ((r.val + 1) + (r.val - 1 - b.val) - (r.val + 1)),
        by omega⟩ : Fin m) = b := by
        ext; dsimp; omega
      rwa [h_eq_b] at h_mem'
    · intro j hj
      simp only [CR, Finset.mem_filter] at hj
      dsimp only [osDoubledLeftT]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  rw [h_pL, h_pR]

lemma os_doubled_left_kernel_of_hyp
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    {M k_lim : ℕ} {θ K_bd B_bd : ℝ} (hK_nn : 0 ≤ K_bd) (hB_nn : 0 ≤ B_bd)
    (hhyp : OSDampedSubsetBound hOS M k_lim θ K_bd B_bd)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (S : Finset (Fin m)) (t : Fin m → ℝ) (ht : ∀ j ∉ S, 0 < t j)
    (i_cut : Fin S.card) (hcard : 2 * i_cut.val ≤ k_lim) :
    let r : Fin m := S.orderEmbOfFin rfl i_cut
    let L : ℕ := r.val + 1
    let α_L : Fin L → ι := fun j => α ⟨r.val - j.val, by omega⟩
    let x_sp_L : Fin L → Fin 3 → ℝ := fun j => x_sp ⟨r.val - j.val, by omega⟩
    let B_L : ℝ := (osStarRowBound Sstr) ^ L * K_bd * B_bd ^ (2 * L) *
      (((2 * L).factorial : ℝ) ^ M) *
      (∏ j ∈ Sᶜ.filter (fun j : Fin m => j.val < r.val), (1 + (t j)⁻¹) ^ M) ^ 2
    ∃ K_L : ℝ → (Fin i_cut.val → ℂ) → (Fin i_cut.val → ℂ) → ℂ,
      (∀ ε : ℝ, 0 < ε →
        DifferentiableOn ℂ (fun p : (Fin i_cut.val → ℂ) × (Fin i_cut.val → ℂ) => K_L ε p.1 p.2)
          (TubeDomain (osBox θ) ×ˢ TubeDomain (osBox θ))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ w₁ ∈ TubeDomain (osBox θ), ∀ w₂ ∈ TubeDomain (osBox θ),
        ‖K_L ε w₁ w₂‖ ≤ B_L * (1 + (2 * ε)⁻¹) ^ M) ∧
      (∀ (ε : ℝ) (hε : 0 < ε) (x₁ x₂ : Fin i_cut.val → ℝ),
        let mkXL : (Fin i_cut.val → ℝ) → posOrderedEuclidN L := fun uL =>
          let u_full : Fin S.card → ℝ := fun i =>
            if hi : i.val < i_cut.val then Real.exp (uL ⟨i.val, hi⟩) else 1
          let t_L : Fin (L - 1) → ℝ := fun j =>
            osSubstTimes S t u_full ⟨r.val - 1 - j.val, by omega⟩
          ⟨osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega)) t_L ε ∘ finCongr (by omega), by
            have h_pos : ∀ j : Fin (L - 1), 0 < t_L j := fun j =>
              osSubstTimes_pos S ht (fun i => by dsimp [u_full]; split_ifs <;> positivity) _
            have h_mem := osBuildPoints_mem_posOrderedEuclidN (L - 1)
              (x_sp_L ∘ finCongr (by omega)) h_pos hε
            refine ⟨fun i => h_mem.1 _, fun i hi => h_mem.2 _ (by dsimp; omega)⟩⟩
        let Φ_L : (Fin i_cut.val → ℝ) → OSHilbert hOS.toReflectionPositiveData := fun uL =>
          (∏ j : Fin i_cut.val, logTimeDamp (uL j : ℂ) ^ M) •
            osLeftState hOS.toReflectionPositiveData L α_L (mkXL uL)
        ⟪Φ_L x₁, Φ_L x₂⟫_ℂ = K_L ε (fun j => (x₁ j : ℂ)) (fun j => (x₂ j : ℂ))) := by
  intro r L α_L x_sp_L B_L
  let m2 : ℕ := 2 * L - 1
  have hm2 : m2 + 1 = L + L := by omega
  let x_sp_2 : Fin (m2 + 1) → Fin 3 → ℝ :=
    Fin.append (x_sp_L ∘ Fin.rev) x_sp_L ∘ finCongr hm2
  let S2 : Finset (Fin m2) := osDoubledLeftS S i_cut
  have hS2_card : S2.card = 2 * i_cut.val := osDoubledLeftS_card S i_cut
  let t2 : ℝ → Fin m2 → ℝ := osDoubledLeftT S t i_cut
  have ht2_pos : ∀ ε : ℝ, 0 < ε → ∀ j ∉ S2, 0 < t2 ε j :=
    fun _ hε => osDoubledLeftT_pos S ht i_cut hε
  have h_prod_compl : ∀ ε : ℝ,
      (∏ j ∈ S2ᶜ, (1 + (t2 ε j)⁻¹) ^ M) =
        (1 + (2 * ε)⁻¹) ^ M *
          (∏ j ∈ Sᶜ.filter (fun j : Fin m => j.val < r.val), (1 + (t j)⁻¹) ^ M) ^ 2 :=
    osDoubledLeft_prod_compl M S t i_cut
  let comb : (Fin i_cut.val → ℂ) → (Fin i_cut.val → ℂ) → (Fin S2.card → ℂ) :=
    fun w₁ w₂ k =>
      if hk : k.val < i_cut.val then w₁ ⟨k.val, hk⟩
      else w₂ ⟨2 * i_cut.val - 1 - k.val, by omega⟩
  have h_comb_diff : Differentiable ℂ
      (fun p : (Fin i_cut.val → ℂ) × (Fin i_cut.val → ℂ) => comb p.1 p.2) :=
    differentiable_pi.mpr fun k => by
      dsimp only [comb]
      split_ifs with hk
      · exact ((ContinuousLinearMap.proj (R := ℂ) (⟨k.val, hk⟩ : Fin i_cut.val)).comp
          (ContinuousLinearMap.fst ℂ (Fin i_cut.val → ℂ) (Fin i_cut.val → ℂ))).differentiable
      · exact ((ContinuousLinearMap.proj (R := ℂ)
          (⟨2 * i_cut.val - 1 - k.val, by omega⟩ : Fin i_cut.val)).comp
          (ContinuousLinearMap.snd ℂ (Fin i_cut.val → ℂ) (Fin i_cut.val → ℂ))).differentiable
  have h_comb_maps : Set.MapsTo
      (fun p : (Fin i_cut.val → ℂ) × (Fin i_cut.val → ℂ) => comb p.1 p.2)
      (TubeDomain (osBox θ) ×ˢ TubeDomain (osBox θ)) (TubeDomain (osBox θ)) := by
    intro p hp k
    dsimp only [comb]
    split_ifs with hk
    · exact hp.1 ⟨k.val, hk⟩
    · exact hp.2 ⟨2 * i_cut.val - 1 - k.val, by omega⟩
  classical
  let F_γ : (ε : ℝ) → (0 < ε) → (Fin L → ι) → (Fin S2.card → ℂ) → ℂ := fun ε hε γ =>
    Classical.choose (hhyp m2 (osConcatIdx L L α_L γ ∘ finCongr hm2) x_sp_2 S2 (t2 ε)
      (by omega) (ht2_pos ε hε))
  have hF_γ_spec : ∀ (ε : ℝ) (hε : 0 < ε) (γ : Fin L → ι),
      DifferentiableOn ℂ (F_γ ε hε γ) (TubeDomain (osBox θ)) ∧
      (∀ x : Fin S2.card → ℝ,
        F_γ ε hε γ (fun i => (x i : ℂ)) =
          (∏ i : Fin S2.card, logTimeDamp (x i : ℂ) ^ M) *
            𝒮 (m2 + 1) (osConcatIdx L L α_L γ ∘ finCongr hm2)
              (osBuildPoints m2 x_sp_2 (osSubstTimes S2 (t2 ε) (fun i => Real.exp (x i))) 0)) ∧
      (∀ w ∈ TubeDomain (osBox θ),
        ‖F_γ ε hε γ w‖ ≤ K_bd * B_bd ^ (m2 + 1) * (((m2 + 1).factorial : ℝ) ^ M) *
          ∏ j ∈ S2ᶜ, (1 + (t2 ε j)⁻¹) ^ M) :=
    fun ε hε γ => Classical.choose_spec
      (hhyp m2 (osConcatIdx L L α_L γ ∘ finCongr hm2) x_sp_2 S2 (t2 ε) (by omega) (ht2_pos ε hε))
  let K_L : ℝ → (Fin i_cut.val → ℂ) → (Fin i_cut.val → ℂ) → ℂ := fun ε w₁ w₂ =>
    if hε : 0 < ε then
      ∑ γ : Fin L → ι, (∏ i : Fin L, Sstr.C (α_L i) (γ i)) * F_γ ε hε γ (comb w₁ w₂)
    else 0
  refine ⟨K_L, ?_, ?_, ?_⟩
  · intro ε hε
    have h_eq : (fun p : (Fin i_cut.val → ℂ) × (Fin i_cut.val → ℂ) => K_L ε p.1 p.2) =
        fun p => ∑ γ : Fin L → ι, (∏ i : Fin L, Sstr.C (α_L i) (γ i)) *
          F_γ ε hε γ (comb p.1 p.2) := by
      ext p; simp [K_L, hε]
    rw [h_eq]
    refine DifferentiableOn.fun_sum fun γ _ => (differentiableOn_const _).mul ?_
    exact (hF_γ_spec ε hε γ).1.comp h_comb_diff.differentiableOn h_comb_maps
  · intro ε hε w₁ hw₁ w₂ hw₂
    dsimp only [K_L]
    rw [dite_eq_left hε]
    let M_each : ℝ := K_bd * B_bd ^ (2 * L) * (((2 * L).factorial : ℝ) ^ M) *
      ((1 + (2 * ε)⁻¹) ^ M *
        (∏ j ∈ Sᶜ.filter (fun j : Fin m => j.val < r.val), (1 + (t j)⁻¹) ^ M) ^ 2)
    have hM_nn : 0 ≤ M_each := by dsimp [M_each]; positivity
    calc ‖∑ γ : Fin L → ι, (∏ i : Fin L, Sstr.C (α_L i) (γ i)) * F_γ ε hε γ (comb w₁ w₂)‖
        ≤ ∑ γ : Fin L → ι, ‖(∏ i : Fin L, Sstr.C (α_L i) (γ i)) * F_γ ε hε γ (comb w₁ w₂)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ γ : Fin L → ι, (∏ i : Fin L, ‖Sstr.C (α_L i) (γ i)‖) * M_each := by
          refine Finset.sum_le_sum fun γ _ => ?_
          rw [norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          have hbd := (hF_γ_spec ε hε γ).2.2 (comb w₁ w₂) (h_comb_maps (x := (w₁, w₂)) ⟨hw₁, hw₂⟩)
          rw [h_prod_compl ε] at hbd
          have hm2_eq : m2 + 1 = 2 * L := by omega
          simpa [M_each, hm2_eq] using hbd
      _ = (∑ γ : Fin L → ι, ∏ i : Fin L, ‖Sstr.C (α_L i) (γ i)‖) * M_each := by
          rw [← Finset.sum_mul]
      _ ≤ (osStarRowBound Sstr) ^ L * M_each :=
          mul_le_mul_of_nonneg_right (sum_prod_norm_starStructure_le Sstr L α_L) hM_nn
      _ = B_L * (1 + (2 * ε)⁻¹) ^ M := by dsimp [B_L, M_each]; ring
  · intro ε hε x₁ x₂
    dsimp only [K_L]
    rw [dite_eq_left hε]
    rw [inner_smul_left, inner_smul_right, inner_osLeftState_osLeftState]
    have h_conj_x1 : (starRingEnd ℂ) (∏ j : Fin i_cut.val, logTimeDamp (x₁ j : ℂ) ^ M) =
        ∏ j : Fin i_cut.val, logTimeDamp (x₁ j : ℂ) ^ M := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]; congr 1; dsimp [logTimeDamp]
      rw [map_div₀, map_pow, map_add, map_one, ← Complex.ofReal_exp, Complex.conj_ofReal]
    rw [h_conj_x1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    let x_comb : Fin S2.card → ℝ := fun k =>
      if hk : k.val < i_cut.val then x₁ ⟨k.val, hk⟩
      else x₂ ⟨2 * i_cut.val - 1 - k.val, by omega⟩
    have h_comb_real : comb (fun j => (x₁ j : ℂ)) (fun j => (x₂ j : ℂ)) =
        fun k => (x_comb k : ℂ) := by
      ext k; dsimp only [comb, x_comb]; split_ifs <;> rfl
    rw [h_comb_real, (hF_γ_spec ε hε γ).2.1 x_comb]
    have h_prod_damp : (∏ k : Fin S2.card, logTimeDamp (x_comb k : ℂ) ^ M) =
        (∏ j : Fin i_cut.val, logTimeDamp (x₁ j : ℂ) ^ M) *
          (∏ j : Fin i_cut.val, logTimeDamp (x₂ j : ℂ) ^ M) := by
      have h_u : (Finset.univ : Finset (Fin S2.card)) =
          (Finset.univ.filter fun k : Fin S2.card => k.val < i_cut.val) ∪
            (Finset.univ.filter fun k : Fin S2.card => i_cut.val ≤ k.val) := by
        ext k; simp; omega
      have h_disj : Disjoint (Finset.univ.filter fun k : Fin S2.card => k.val < i_cut.val)
          (Finset.univ.filter fun k : Fin S2.card => i_cut.val ≤ k.val) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
      rw [h_u, Finset.prod_union h_disj]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_bij (fun (k : Fin S2.card) hk =>
          (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin i_cut.val)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin i_cut.val → ℕ) h)
        · intro b _
          refine ⟨⟨b.val, by omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact b.isLt,
            by ext; rfl⟩
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          dsimp only [x_comb]; rw [dite_eq_left hk]
      · refine Finset.prod_bij (fun (k : Fin S2.card) hk =>
          (⟨2 * i_cut.val - 1 - k.val, by simp at hk; omega⟩ : Fin i_cut.val)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          have h1 := congrArg (Fin.val : Fin i_cut.val → ℕ) h
          dsimp at h1; ext; omega
        · intro b _
          refine ⟨⟨2 * i_cut.val - 1 - b.val, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            by ext; dsimp; omega⟩
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          dsimp only [x_comb]; rw [dite_eq_right (by omega)]
    rw [h_prod_damp]
    let u_full₁ : Fin S.card → ℝ := fun i =>
      if hi : i.val < i_cut.val then Real.exp (x₁ ⟨i.val, hi⟩) else 1
    let u_full₂ : Fin S.card → ℝ := fun i =>
      if hi : i.val < i_cut.val then Real.exp (x₂ ⟨i.val, hi⟩) else 1
    let tL₁ : Fin (L - 1) → ℝ := fun j => osSubstTimes S t u_full₁ ⟨r.val - 1 - j.val, by omega⟩
    let tL₂ : Fin (L - 1) → ℝ := fun j => osSubstTimes S t u_full₂ ⟨r.val - 1 - j.val, by omega⟩
    have h_t_eq : osSubstTimes S2 (t2 ε) (fun k => Real.exp (x_comb k)) =
        (fun k : Fin (L + L - 1) =>
          if hkL : k.val < L - 1 then tL₁ ⟨L - 2 - k.val, by omega⟩
          else if hkM : k.val = L - 1 then ε + ε
          else tL₂ ⟨k.val - L, by omega⟩) ∘ finCongr (by omega : m2 = L + L - 1) := by
      ext j
      rcases lt_trichotomy j.val r.val with h1 | h2 | h3
      · have h1' : j.val < L - 1 := by dsimp [L]; omega
        simp only [Function.comp_apply, finCongr_apply, Fin.val_cast, dite_eq_left h1', tL₁]
        have h_idx_eq : (⟨r.val - 1 - (L - 2 - j.val), by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := by
          ext; dsimp [L]; omega
        rw [h_idx_eq]
        dsimp only [osSubstTimes]
        by_cases hmem : (⟨j.val, by omega⟩ : Fin m) ∈ S
        · have hj_S2 : j ∈ S2 := (mem_osDoubledLeftS_of_lt S i_cut j h1).mpr hmem
          rw [dite_eq_left hj_S2, dite_eq_left hmem]
          let idx := (S.orderIsoOfFin rfl).symm ⟨⟨j.val, by omega⟩, hmem⟩
          have h_ord : S.orderEmbOfFin rfl idx = ⟨j.val, by omega⟩ :=
            congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
          have h_lt : idx.val < i_cut.val := Fin.lt_def.mp (by
            rw [← (S.orderEmbOfFin rfl).lt_iff_lt, h_ord]; change j.val < r.val; exact h1)
          have h_k2_val : ((S2.orderIsoOfFin rfl).symm ⟨j, hj_S2⟩).val = idx.val := by
            rw [orderIsoOfFin_symm_val_eq_card_filter_lt S2 hj_S2,
              orderIsoOfFin_symm_val_eq_card_filter_lt S hmem]
            refine Finset.card_bij (fun (a : Fin m2) ha =>
              (⟨a.val, by simp at ha; omega⟩ : Fin m)) ?_ ?_ ?_
            · intro a ha
              simp only [Finset.mem_filter] at ha ⊢
              have ha_lt : a.val < r.val := lt_trans (Fin.lt_def.mp ha.2) h1
              exact ⟨(mem_osDoubledLeftS_of_lt S i_cut a ha_lt).mp ha.1,
                Fin.lt_def.mpr (Fin.lt_def.mp ha.2)⟩
            · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
            · intro b hb
              simp only [Finset.mem_filter] at hb
              have hb_lt : b.val < j.val := Fin.lt_def.mp hb.2
              refine ⟨⟨b.val, by omega⟩, ?_, by ext; rfl⟩
              simp only [Finset.mem_filter]
              exact ⟨(mem_osDoubledLeftS_of_lt S i_cut ⟨b.val,
                by omega⟩ (lt_trans hb_lt h1)).mpr hb.1,
                Fin.lt_def.mpr hb_lt⟩
          dsimp only [x_comb, u_full₁]
          rw [dite_eq_left (by omega), dite_eq_left h_lt]
          congr 2; ext; exact h_k2_val
        · have hj_not : j ∉ S2 := fun h => hmem ((mem_osDoubledLeftS_of_lt S i_cut j h1).mp h)
          rw [dite_eq_right hj_not, dite_eq_right hmem]
          dsimp only [t2, osDoubledLeftT]; rw [dite_eq_left h1]
      · have h1' : ¬ j.val < L - 1 := by dsimp [L]; omega
        have h2' : j.val = L - 1 := by dsimp [L]; omega
        simp only [Function.comp_apply, finCongr_apply, Fin.val_cast,
          dite_eq_right h1', dite_eq_left h2']
        have hj_not : j ∉ S2 := notMem_osDoubledLeftS_mid S i_cut j h2
        rw [osSubstTimes_of_notMem _ _ _ hj_not]
        dsimp only [t2, osDoubledLeftT]; rw [dite_eq_right (by omega), dite_eq_left h2]; ring
      · have h1' : ¬ j.val < L - 1 := by dsimp [L]; omega
        have h2' : j.val ≠ L - 1 := by dsimp [L]; omega
        simp only [Function.comp_apply, finCongr_apply, Fin.val_cast,
          dite_eq_right h1', dite_eq_right h2', tL₂]
        dsimp only [osSubstTimes]
        by_cases hmem : (⟨r.val - 1 - (j.val - L), by omega⟩ : Fin m) ∈ S
        · have hj_S2 : j ∈ S2 := (mem_osDoubledLeftS_of_gt S i_cut j h3).mpr hmem
          rw [dite_eq_left hj_S2, dite_eq_left hmem]
          let idx := (S.orderIsoOfFin rfl).symm ⟨⟨r.val - 1 - (j.val - L), by omega⟩, hmem⟩
          have h_ord : S.orderEmbOfFin rfl idx = ⟨r.val - 1 - (j.val - L), by omega⟩ :=
            congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
          have h_lt : idx.val < i_cut.val := Fin.lt_def.mp (by
            rw [← (S.orderEmbOfFin rfl).lt_iff_lt, h_ord]
            change r.val - 1 - (j.val - L) < r.val; dsimp [L]; omega)
          have h_k2_val : ((S2.orderIsoOfFin rfl).symm ⟨j, hj_S2⟩).val =
              2 * i_cut.val - 1 - idx.val := by
            have h_gt_count := orderIsoOfFin_symm_val_add_card_gt S2 hj_S2
            have h_rank_S : idx.val =
                (S.filter fun a => a < ⟨r.val - 1 - (j.val - L), by omega⟩).card :=
              orderIsoOfFin_symm_val_eq_card_filter_lt S hmem
            have h_eq_card : (S2.filter fun a => j < a).card =
                (S.filter fun a => a < ⟨r.val - 1 - (j.val - L), by omega⟩).card := by
              refine Finset.card_bij (fun (a : Fin m2) ha =>
                (⟨r.val - 1 - (a.val - L), by simp at ha; omega⟩ : Fin m)) ?_ ?_ ?_
              · intro a ha
                simp only [Finset.mem_filter] at ha ⊢
                have ha_gt : r.val < a.val := lt_trans h3 (Fin.lt_def.mp ha.2)
                exact ⟨(mem_osDoubledLeftS_of_gt S i_cut a ha_gt).mp ha.1,
                  Fin.lt_def.mpr (by dsimp [L]; have := Fin.lt_def.mp ha.2; omega)⟩
              · intro a₁ ha₁ a₂ ha₂ h
                simp only [Finset.mem_filter] at ha₁ ha₂
                have h1a := Fin.lt_def.mp ha₁.2
                have h2a := Fin.lt_def.mp ha₂.2
                have h_eq := congrArg (Fin.val : Fin m → ℕ) h; dsimp at h_eq; ext; omega
              · intro b hb
                simp only [Finset.mem_filter] at hb
                have hb_lt : b.val < r.val - 1 - (j.val - L) := Fin.lt_def.mp hb.2
                refine ⟨⟨L + (r.val - 1 - b.val), by omega⟩, ?_, by ext; dsimp; omega⟩
                simp only [Finset.mem_filter]
                refine ⟨(mem_osDoubledLeftS_of_gt S i_cut ⟨L + (r.val - 1 - b.val), by omega⟩
                  (by dsimp [L]; omega)).mpr ?_, Fin.lt_def.mpr (by dsimp [L]; omega)⟩
                have h_eq_b : (⟨r.val - 1 - (L + (r.val - 1 - b.val) - (r.val + 1)),
                  by omega⟩ : Fin m) = b := by
                  ext; dsimp [L]; omega
                rw [h_eq_b]; exact hb.1
            have h_bound := ((S2.orderIsoOfFin rfl).symm ⟨j, hj_S2⟩).isLt
            omega
          dsimp only [x_comb, u_full₂]
          rw [dite_eq_right (by omega), dite_eq_left h_lt]
          congr 2; ext; dsimp; omega
        · have hj_not : j ∉ S2 := fun h => hmem ((mem_osDoubledLeftS_of_gt S i_cut j h3).mp h)
          rw [dite_eq_right hj_not, dite_eq_right hmem]
          dsimp only [t2, osDoubledLeftT]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    have h_concat := osConcatPoint_osBuildPoints_eq_shift L L (by omega) (by omega)
      x_sp_L tL₁ ε x_sp_L tL₂ ε
    dsimp only at h_concat
    have h_pos_all : ∀ k : Fin m2, 0 < osSubstTimes S2 (t2 ε) (fun k => Real.exp (x_comb k)) k :=
      osSubstTimes_pos S2 (ht2_pos ε hε) (fun _ => Real.exp_pos _)
    have h_S_eq : 𝒮 (L + L) (osConcatIdx L L α_L γ)
        (osConcatPoint L L
          (osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega)) tL₁ ε ∘ finCongr (by omega))
          (osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega)) tL₂ ε ∘ finCongr (by omega))) =
        𝒮 (m2 + 1) (osConcatIdx L L α_L γ ∘ finCongr hm2)
          (osBuildPoints m2 x_sp_2 (osSubstTimes S2 (t2 ε) (fun k => Real.exp (x_comb k))) 0) := by
      rw [h_concat, ← schwinger_congr_n 𝒮 hm2 (osConcatIdx L L α_L γ)]
      have h_pts_eq : (osBuildPoints (L + L - 1)
          (Fin.append (x_sp_L ∘ Fin.rev) x_sp_L ∘ finCongr (by omega))
          (fun k => if hkL : k.val < L - 1 then tL₁ ⟨L - 2 - k.val, by omega⟩
            else if hkM : k.val = L - 1 then ε + ε
            else tL₂ ⟨k.val - L, by omega⟩)
          (-(ε + ∑ j : Fin (L - 1), tL₁ j)) ∘ finCongr (by omega : L + L = L + L - 1 + 1)) ∘
          finCongr hm2 =
          osBuildPoints m2 x_sp_2 (osSubstTimes S2 (t2 ε) (fun k => Real.exp (x_comb k)))
            (-(ε + ∑ j : Fin (L - 1), tL₁ j)) := by
        ext i μ
        refine Fin.cases ?_ (fun ν => ?_) μ
        · simp only [Function.comp_apply, osBuildPoints_zero_coord, h_t_eq]
          congr 1
          refine Finset.sum_bij (fun (k : Fin (L + L - 1)) _ => finCongr (by omega : L + L - 1 =
            m2) k)
            ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
          · intro k₁ _ k₂ _ h; exact (finCongr (by omega : L + L - 1 = m2)).injective h
          · intro b hb
            refine ⟨finCongr (by omega : m2 = L + L - 1) b,
              by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb,
              by ext; rfl⟩
          · intro k _; simp
        · rfl
      rw [h_pts_eq]
      exact schwinger_osBuildPoints_shift hOS m2 (osConcatIdx L L α_L γ ∘ finCongr hm2) x_sp_2
        h_pos_all 0 (-(ε + ∑ j : Fin (L - 1), tL₁ j))
    have h_S_eq' : hOS.toReflectionPositiveData.𝒮 (L + L) (osConcatIdx L L α_L γ)
        (osConcatPoint L L
          (osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega)) tL₁ ε ∘ finCongr (by omega))
          (osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega)) tL₂ ε ∘ finCongr (by omega))) =
        𝒮 (m2 + 1) (osConcatIdx L L α_L γ ∘ finCongr hm2)
          (osBuildPoints m2 x_sp_2 (osSubstTimes S2 (t2 ε) (fun k => Real.exp (x_comb k))) 0) :=
      h_S_eq
    change (∏ j, logTimeDamp ↑(x₁ j) ^ M) *
      ((∏ j, logTimeDamp ↑(x₂ j) ^ M) *
        ((∏ i, Sstr.C (α_L i) (γ i)) *
          hOS.toReflectionPositiveData.𝒮 (L + L) (osConcatIdx L L α_L γ)
            (osConcatPoint L L
              (osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega)) tL₁ ε ∘ finCongr (by omega))
              (osBuildPoints (L -
                1) (x_sp_L ∘ finCongr (by omega)) tL₂ ε ∘ finCongr (by omega))))) = _
    rw [h_S_eq']
    ring
def osDoubledRightS {m : ℕ} (S : Finset (Fin m)) (i_cut : Fin S.card) :
    Finset (Fin (2 * (m - (S.orderEmbOfFin rfl i_cut).val) - 1)) :=
  let r := S.orderEmbOfFin rfl i_cut
  let R := m - r.val
  Finset.univ.filter fun j : Fin (2 * R - 1) =>
    if h1 : j.val < R - 1 then (⟨r.val + 1 + (R - 2 - j.val), by omega⟩ : Fin m) ∈ S
    else if h2 : j.val = R - 1 then False
    else (⟨r.val + 1 + (j.val - R), by omega⟩ : Fin m) ∈ S

lemma mem_osDoubledRightS_of_lt {m : ℕ} (S : Finset (Fin m)) (i_cut : Fin S.card)
    (j : Fin (2 * (m - (S.orderEmbOfFin rfl i_cut).val) - 1))
    (h1 : j.val < m - (S.orderEmbOfFin rfl i_cut).val - 1) :
    j ∈ osDoubledRightS S i_cut ↔
      (⟨(S.orderEmbOfFin rfl i_cut).val + 1 + (m - (S.orderEmbOfFin rfl i_cut).val - 2 - j.val),
        by omega⟩ : Fin m) ∈ S := by
  simp only [osDoubledRightS, Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left h1]

lemma notMem_osDoubledRightS_mid {m : ℕ} (S : Finset (Fin m)) (i_cut : Fin S.card)
    (j : Fin (2 * (m - (S.orderEmbOfFin rfl i_cut).val) - 1))
    (h2 : j.val = m - (S.orderEmbOfFin rfl i_cut).val - 1) :
    j ∉ osDoubledRightS S i_cut := by
  simp only [osDoubledRightS, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dite_eq_right (by omega), dite_eq_left h2]
  exact not_false

lemma mem_osDoubledRightS_of_gt {m : ℕ} (S : Finset (Fin m)) (i_cut : Fin S.card)
    (j : Fin (2 * (m - (S.orderEmbOfFin rfl i_cut).val) - 1))
    (h3 : m - (S.orderEmbOfFin rfl i_cut).val - 1 < j.val) :
    j ∈ osDoubledRightS S i_cut ↔
      (⟨(S.orderEmbOfFin rfl i_cut).val + 1 + (j.val - (m - (S.orderEmbOfFin rfl i_cut).val)),
        by omega⟩ : Fin m) ∈ S := by
  simp only [osDoubledRightS, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

lemma osDoubledRightS_card {m : ℕ} (S : Finset (Fin m)) (i_cut : Fin S.card) :
    (osDoubledRightS S i_cut).card = 2 * (S.card - 1 - i_cut.val) := by
  let r := S.orderEmbOfFin rfl i_cut
  let R := m - r.val
  let m2 := 2 * R - 1
  let dR := S.card - 1 - i_cut.val
  let S2 := osDoubledRightS S i_cut
  let S2L := S2.filter fun j : Fin m2 => j.val < R - 1
  let S2R := S2.filter fun j : Fin m2 => R - 1 < j.val
  have h_union : S2 = S2L ∪ S2R := by
    ext j
    simp only [S2L, S2R, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy j.val (R - 1) with h1 | h2 | h3
      · exact Or.inl ⟨h, h1⟩
      · exact absurd h (notMem_osDoubledRightS_mid S i_cut j h2)
      · exact Or.inr ⟨h, h3⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have h_disj : Disjoint S2L S2R := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [S2L, S2R, Finset.mem_filter] at h1 h2; omega
  change S2.card = 2 * dR
  rw [h_union, Finset.card_union_of_disjoint h_disj]
  have h_cardL : S2L.card = dR := by
    have h_eq : S2L.card = (Finset.univ : Finset (Fin dR)).card := by
      refine Finset.card_bij (fun (j : Fin m2) hj =>
        let hj_lt : j.val < R - 1 := (Finset.mem_filter.mp hj).2
        let hj' : (⟨r.val + 1 + (R - 2 - j.val), by omega⟩ : Fin m) ∈ S :=
          (mem_osDoubledRightS_of_lt S i_cut j hj_lt).mp (Finset.mem_filter.mp hj).1
        let idx := (S.orderIsoOfFin rfl).symm ⟨⟨r.val + 1 + (R - 2 - j.val), by omega⟩, hj'⟩
        (⟨idx.val - i_cut.val - 1, by
          have h_ord : S.orderEmbOfFin rfl idx = ⟨r.val + 1 + (R - 2 - j.val), by omega⟩ :=
            congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
          have h_gt : i_cut < idx := by
            rw [← (S.orderEmbOfFin rfl).lt_iff_lt, h_ord]
            change r.val < r.val + 1 + (R - 2 - j.val); omega
          have := Fin.lt_def.mp h_gt
          have := idx.isLt
          dsimp [dR]; omega⟩ : Fin dR)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ h
        have hj1_lt : j₁.val < R - 1 := (Finset.mem_filter.mp hj₁).2
        have hj2_lt : j₂.val < R - 1 := (Finset.mem_filter.mp hj₂).2
        have h_gt1 : i_cut.val < ((S.orderIsoOfFin rfl).symm
            ⟨⟨r.val + 1 + (R - 2 - j₁.val), by omega⟩,
              (mem_osDoubledRightS_of_lt S i_cut j₁ hj1_lt).mp (Finset.mem_filter.mp hj₁).1⟩).val :=
          Fin.lt_def.mp (by
            rw [← (S.orderEmbOfFin rfl).lt_iff_lt]
            have h_o : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm
                ⟨⟨r.val + 1 + (R - 2 - j₁.val), by omega⟩,
                  (mem_osDoubledRightS_of_lt S i_cut j₁ hj1_lt).mp (Finset.mem_filter.mp hj₁).1⟩) =
                ⟨r.val + 1 + (R - 2 - j₁.val), by omega⟩ :=
              congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
            change r < (S.orderEmbOfFin rfl _)
            rw [h_o]; change r.val < r.val + 1 + (R - 2 - j₁.val); omega)
        have h_gt2 : i_cut.val < ((S.orderIsoOfFin rfl).symm
            ⟨⟨r.val + 1 + (R - 2 - j₂.val), by omega⟩,
              (mem_osDoubledRightS_of_lt S i_cut j₂ hj2_lt).mp (Finset.mem_filter.mp hj₂).1⟩).val :=
          Fin.lt_def.mp (by
            rw [← (S.orderEmbOfFin rfl).lt_iff_lt]
            have h_o : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm
                ⟨⟨r.val + 1 + (R - 2 - j₂.val), by omega⟩,
                  (mem_osDoubledRightS_of_lt S i_cut j₂ hj2_lt).mp (Finset.mem_filter.mp hj₂).1⟩) =
                ⟨r.val + 1 + (R - 2 - j₂.val), by omega⟩ :=
              congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
            change r < (S.orderEmbOfFin rfl _)
            rw [h_o]; change r.val < r.val + 1 + (R - 2 - j₂.val); omega)
        have hv : _ = _ := congrArg (Fin.val : Fin dR → ℕ) h
        dsimp only at hv
        have h1 : ((S.orderIsoOfFin rfl).symm ⟨⟨r.val + 1 + (R - 2 - j₁.val), _⟩, _⟩ : Fin S.card) =
            (S.orderIsoOfFin rfl).symm ⟨⟨r.val + 1 + (R - 2 - j₂.val), _⟩, _⟩ :=
          Fin.ext (by omega)
        have h2 := (S.orderIsoOfFin rfl).symm.injective h1
        have h3 : r.val + 1 + (R - 2 - j₁.val) = r.val + 1 + (R - 2 - j₂.val) :=
          congrArg (fun a : S => a.val.val) h2
        ext; omega
      · intro b _
        let e := S.orderEmbOfFin rfl ⟨i_cut.val + 1 + b.val, by omega⟩
        have he_gt : r.val < e.val := by
          have : i_cut < (⟨i_cut.val + 1 + b.val, by omega⟩ : Fin S.card) :=
            Fin.lt_def.mpr (by dsimp; omega)
          exact (S.orderEmbOfFin rfl).lt_iff_lt.mpr this
        refine ⟨⟨R - 2 - (e.val - (r.val + 1)), by dsimp [R]; omega⟩, ?_, ?_⟩
        · simp only [S2L, Finset.mem_filter]
          refine ⟨(mem_osDoubledRightS_of_lt S i_cut ⟨R - 2 - (e.val - (r.val + 1)),
            by dsimp [R]; omega⟩
            (by dsimp [R]; omega)).mpr ?_, by dsimp [R]; omega⟩
          have h_eq_e : (⟨r.val + 1 + (R - 2 - (R - 2 - (e.val - (r.val + 1)))),
            by omega⟩ : Fin m) = e := by
            ext; dsimp [R]; omega
          rw [h_eq_e]; exact S.orderEmbOfFin_mem rfl _
        · ext
          dsimp only
          have h_eq_e : (⟨r.val + 1 + (R - 2 - (R - 2 - (e.val - (r.val + 1)))),
            by omega⟩ : Fin m) = e := by
            ext; dsimp [R]; omega
          have h_inv : (S.orderIsoOfFin rfl).symm
              ⟨⟨r.val + 1 + (R - 2 - (R - 2 - (e.val - (r.val + 1)))), by omega⟩, by
                rw [h_eq_e]; exact S.orderEmbOfFin_mem rfl _⟩ =
              ⟨i_cut.val + 1 + b.val, by omega⟩ := by
            have h_sub : (⟨⟨r.val + 1 + (R - 2 - (R - 2 - (e.val - (r.val + 1)))), by omega⟩, by
                rw [h_eq_e]; exact S.orderEmbOfFin_mem rfl _⟩ : S) =
                ⟨e, S.orderEmbOfFin_mem rfl _⟩ := Subtype.ext h_eq_e
            rw [h_sub]
            exact (S.orderIsoOfFin rfl).symm_apply_apply _
          have hv := congrArg Fin.val h_inv
          dsimp only at hv; omega
    simpa using h_eq
  have h_cardR : S2R.card = dR := by
    have h_eq : S2R.card = (Finset.univ : Finset (Fin dR)).card := by
      refine Finset.card_bij (fun (j : Fin m2) hj =>
        let hj_gt : R - 1 < j.val := (Finset.mem_filter.mp hj).2
        let hj' : (⟨r.val + 1 + (j.val - R), by omega⟩ : Fin m) ∈ S :=
          (mem_osDoubledRightS_of_gt S i_cut j hj_gt).mp (Finset.mem_filter.mp hj).1
        let idx := (S.orderIsoOfFin rfl).symm ⟨⟨r.val + 1 + (j.val - R), by omega⟩, hj'⟩
        (⟨idx.val - i_cut.val - 1, by
          have h_ord : S.orderEmbOfFin rfl idx = ⟨r.val + 1 + (j.val - R), by omega⟩ :=
            congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
          have h_gt : i_cut < idx := by
            rw [← (S.orderEmbOfFin rfl).lt_iff_lt, h_ord]
            change r.val < r.val + 1 + (j.val - R); omega
          have := Fin.lt_def.mp h_gt
          have := idx.isLt
          dsimp [dR]; omega⟩ : Fin dR)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ h
        have hj1_gt : R - 1 < j₁.val := (Finset.mem_filter.mp hj₁).2
        have hj2_gt : R - 1 < j₂.val := (Finset.mem_filter.mp hj₂).2
        have h_gt1 : i_cut.val < ((S.orderIsoOfFin rfl).symm
            ⟨⟨r.val + 1 + (j₁.val - R), by omega⟩,
              (mem_osDoubledRightS_of_gt S i_cut j₁ hj1_gt).mp (Finset.mem_filter.mp hj₁).1⟩).val :=
          Fin.lt_def.mp (by
            rw [← (S.orderEmbOfFin rfl).lt_iff_lt]
            have h_o : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm
                ⟨⟨r.val + 1 + (j₁.val - R), by omega⟩,
                  (mem_osDoubledRightS_of_gt S i_cut j₁ hj1_gt).mp (Finset.mem_filter.mp hj₁).1⟩) =
                ⟨r.val + 1 + (j₁.val - R), by omega⟩ :=
              congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
            change r < (S.orderEmbOfFin rfl _)
            rw [h_o]; change r.val < r.val + 1 + (j₁.val - R); omega)
        have h_gt2 : i_cut.val < ((S.orderIsoOfFin rfl).symm
            ⟨⟨r.val + 1 + (j₂.val - R), by omega⟩,
              (mem_osDoubledRightS_of_gt S i_cut j₂ hj2_gt).mp (Finset.mem_filter.mp hj₂).1⟩).val :=
          Fin.lt_def.mp (by
            rw [← (S.orderEmbOfFin rfl).lt_iff_lt]
            have h_o : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm
                ⟨⟨r.val + 1 + (j₂.val - R), by omega⟩,
                  (mem_osDoubledRightS_of_gt S i_cut j₂ hj2_gt).mp (Finset.mem_filter.mp hj₂).1⟩) =
                ⟨r.val + 1 + (j₂.val - R), by omega⟩ :=
              congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
            change r < (S.orderEmbOfFin rfl _)
            rw [h_o]; change r.val < r.val + 1 + (j₂.val - R); omega)
        have hv : _ = _ := congrArg (Fin.val : Fin dR → ℕ) h
        dsimp only at hv
        have h1 : ((S.orderIsoOfFin rfl).symm ⟨⟨r.val + 1 + (j₁.val - R), _⟩, _⟩ : Fin S.card) =
            (S.orderIsoOfFin rfl).symm ⟨⟨r.val + 1 + (j₂.val - R), _⟩, _⟩ :=
          Fin.ext (by omega)
        have h2 := (S.orderIsoOfFin rfl).symm.injective h1
        have h3 : r.val + 1 + (j₁.val - R) = r.val + 1 + (j₂.val - R) :=
          congrArg (fun a : S => a.val.val) h2
        ext; omega
      · intro b _
        let e := S.orderEmbOfFin rfl ⟨i_cut.val + 1 + b.val, by omega⟩
        have he_gt : r.val < e.val := by
          have : i_cut < (⟨i_cut.val + 1 + b.val, by omega⟩ : Fin S.card) :=
            Fin.lt_def.mpr (by dsimp; omega)
          exact (S.orderEmbOfFin rfl).lt_iff_lt.mpr this
        refine ⟨⟨R + (e.val - (r.val + 1)), by dsimp [R]; omega⟩, ?_, ?_⟩
        · simp only [S2R, Finset.mem_filter]
          refine ⟨(mem_osDoubledRightS_of_gt S i_cut ⟨R + (e.val - (r.val + 1)),
            by dsimp [R]; omega⟩
            (by dsimp [R]; omega)).mpr ?_, by dsimp [R]; omega⟩
          have h_eq_e : (⟨r.val + 1 + (R + (e.val - (r.val + 1)) - R), by omega⟩ : Fin m) = e := by
            ext; dsimp [R]; omega
          rw [h_eq_e]; exact S.orderEmbOfFin_mem rfl _
        · ext
          dsimp only
          have h_eq_e : (⟨r.val + 1 + (R + (e.val - (r.val + 1)) - R), by omega⟩ : Fin m) = e := by
            ext; dsimp [R]; omega
          have h_inv : (S.orderIsoOfFin rfl).symm
              ⟨⟨r.val + 1 + (R + (e.val - (r.val + 1)) - R), by omega⟩, by
                rw [h_eq_e]; exact S.orderEmbOfFin_mem rfl _⟩ =
              ⟨i_cut.val + 1 + b.val, by omega⟩ := by
            have h_sub : (⟨⟨r.val + 1 + (R + (e.val - (r.val + 1)) - R), by omega⟩, by
                rw [h_eq_e]; exact S.orderEmbOfFin_mem rfl _⟩ : S) =
                ⟨e, S.orderEmbOfFin_mem rfl _⟩ := Subtype.ext h_eq_e
            rw [h_sub]
            exact (S.orderIsoOfFin rfl).symm_apply_apply _
          have hv := congrArg Fin.val h_inv
          dsimp only at hv; omega
    simpa using h_eq
  omega

def osDoubledRightT {m : ℕ} (S : Finset (Fin m)) (t : Fin m → ℝ) (i_cut : Fin S.card) (ε : ℝ) :
    Fin (2 * (m - (S.orderEmbOfFin rfl i_cut).val) - 1) → ℝ :=
  let r := S.orderEmbOfFin rfl i_cut
  let R := m - r.val
  fun j =>
    if h1 : j.val < R - 1 then t ⟨r.val + 1 + (R - 2 - j.val), by omega⟩
    else if h2 : j.val = R - 1 then 2 * ε
    else t ⟨r.val + 1 + (j.val - R), by omega⟩

lemma osDoubledRightT_pos {m : ℕ} (S : Finset (Fin m)) {t : Fin m → ℝ}
    (ht : ∀ j ∉ S, 0 < t j) (i_cut : Fin S.card) {ε : ℝ} (hε : 0 < ε) :
    ∀ j ∉ osDoubledRightS S i_cut, 0 < osDoubledRightT S t i_cut ε j := by
  let r := S.orderEmbOfFin rfl i_cut
  let R := m - r.val
  intro j hj
  dsimp only [osDoubledRightT]
  rcases lt_trichotomy j.val (R - 1) with h1 | h2 | h3
  · rw [dite_eq_left h1]
    exact ht _ fun hmem => hj ((mem_osDoubledRightS_of_lt S i_cut j h1).mpr hmem)
  · rw [dite_eq_right (by omega), dite_eq_left h2]; positivity
  · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    exact ht _ fun hmem => hj ((mem_osDoubledRightS_of_gt S i_cut j h3).mpr hmem)


end Phase2CutAndInduction

end Phase2Theme6

end QFT
