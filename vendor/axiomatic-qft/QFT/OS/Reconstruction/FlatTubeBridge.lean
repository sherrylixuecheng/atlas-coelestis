import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion
import QFT.OS.Reconstruction.MultiTimeContinuation

namespace QFT
open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section Phase2Theme6
open Complex Set
section Phase2CutAndInduction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma osDoubledRight_prod_compl {m : ℕ} (M : ℕ) (S : Finset (Fin m)) (t : Fin m → ℝ)
    (i_cut : Fin S.card) (ε : ℝ) :
    (∏ j ∈ (osDoubledRightS S i_cut)ᶜ, (1 + (osDoubledRightT S t i_cut ε j)⁻¹) ^ M) =
      (1 + (2 * ε)⁻¹) ^ M *
        (∏ j ∈ Sᶜ.filter (fun j : Fin m => (S.orderEmbOfFin rfl i_cut).val < j.val),
          (1 + (t j)⁻¹) ^ M) ^ 2 := by
  let r := S.orderEmbOfFin rfl i_cut
  let R := m - r.val
  let m2 := 2 * R - 1
  let S2 := osDoubledRightS S i_cut
  let Cmid : Fin m2 := ⟨R - 1, by dsimp [R]; omega⟩
  have hCmid_mem : Cmid ∈ S2ᶜ := Finset.mem_compl.mpr (notMem_osDoubledRightS_mid S i_cut Cmid rfl)
  let CL := S2ᶜ.filter fun j : Fin m2 => j.val < R - 1
  let CR := S2ᶜ.filter fun j : Fin m2 => R - 1 < j.val
  have h_part : S2ᶜ = insert Cmid (CL ∪ CR) := by
    ext j
    simp only [CL, CR, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
      Fin.ext_iff, Cmid]
    constructor
    · intro hj
      rcases lt_trichotomy j.val (R - 1) with h1 | h2 | h3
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
  change (∏ j ∈ S2ᶜ, (1 + (osDoubledRightT S t i_cut ε j)⁻¹) ^ M) = _
  rw [h_part, Finset.prod_insert h_not, Finset.prod_union h_disj]
  have h_mid_val : osDoubledRightT S t i_cut ε Cmid = 2 * ε := by
    dsimp only [osDoubledRightT, Cmid]
    rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]
  rw [h_mid_val, sq]
  congr 1
  have h_pL : (∏ j ∈ CL, (1 + (osDoubledRightT S t i_cut ε j)⁻¹) ^ M) =
      ∏ j ∈ Sᶜ.filter (fun j : Fin m => r.val < j.val), (1 + (t j)⁻¹) ^ M := by
    refine Finset.prod_bij (fun (j : Fin m2) hj =>
      (⟨r.val + 1 + (R - 2 - j.val), by simp [CL] at hj; dsimp [R]; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [CL, Finset.mem_filter, Finset.mem_compl] at hj ⊢
      exact ⟨fun hmem => hj.1 ((mem_osDoubledRightS_of_lt S i_cut j hj.2).mpr hmem), by omega⟩
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [CL, Finset.mem_filter] at hj₁ hj₂
      have h1 : r.val + 1 + (R - 2 - j₁.val) = r.val + 1 + (R - 2 - j₂.val) :=
        congrArg (Fin.val : Fin m → ℕ) h
      ext; omega
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_compl] at hb
      refine ⟨⟨R - 2 - (b.val - (r.val + 1)), by dsimp [R]; omega⟩, ?_, by ext; dsimp [R]; omega⟩
      simp only [CL, Finset.mem_filter, Finset.mem_compl]
      refine ⟨fun hmem => hb.1 ?_, by dsimp [R]; omega⟩
      have h_mem' := (mem_osDoubledRightS_of_lt S i_cut
        ⟨R - 2 - (b.val - (r.val + 1)), by dsimp [R]; omega⟩ (by dsimp [R]; omega)).mp hmem
      have h_eq_b : (⟨r.val + 1 + (R - 2 - (R - 2 - (b.val - (r.val + 1)))), by omega⟩ : Fin m) =
        b := by
        ext; dsimp [R]; omega
      rwa [h_eq_b] at h_mem'
    · intro j hj
      simp only [CL, Finset.mem_filter] at hj
      dsimp only [osDoubledRightT]; rw [dite_eq_left hj.2]
  have h_pR : (∏ j ∈ CR, (1 + (osDoubledRightT S t i_cut ε j)⁻¹) ^ M) =
      ∏ j ∈ Sᶜ.filter (fun j : Fin m => r.val < j.val), (1 + (t j)⁻¹) ^ M := by
    refine Finset.prod_bij (fun (j : Fin m2) hj =>
      (⟨r.val + 1 + (j.val - R), by simp [CR] at hj; dsimp [R]; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [CR, Finset.mem_filter, Finset.mem_compl] at hj ⊢
      exact ⟨fun hmem => hj.1 ((mem_osDoubledRightS_of_gt S i_cut j hj.2).mpr hmem), by omega⟩
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [CR, Finset.mem_filter] at hj₁ hj₂
      have h1 : r.val + 1 + (j₁.val - R) = r.val + 1 + (j₂.val - R) :=
        congrArg (Fin.val : Fin m → ℕ) h
      ext; omega
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_compl] at hb
      refine ⟨⟨R + (b.val - (r.val + 1)), by dsimp [R]; omega⟩, ?_, by ext; dsimp [R]; omega⟩
      simp only [CR, Finset.mem_filter, Finset.mem_compl]
      refine ⟨fun hmem => hb.1 ?_, by dsimp [R]; omega⟩
      have h_mem' := (mem_osDoubledRightS_of_gt S i_cut
        ⟨R + (b.val - (r.val + 1)), by dsimp [R]; omega⟩ (by dsimp [R]; omega)).mp hmem
      have h_eq_b : (⟨r.val + 1 + (R + (b.val - (r.val + 1)) - R), by omega⟩ : Fin m) = b := by
        ext; dsimp [R]; omega
      rwa [h_eq_b] at h_mem'
    · intro j hj
      simp only [CR, Finset.mem_filter] at hj
      dsimp only [osDoubledRightT]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  rw [h_pL, h_pR]

lemma osDoubledRight_t_eq {m : ℕ} (S : Finset (Fin m)) (t : Fin m → ℝ)
    (i_cut : Fin S.card) (ε : ℝ) (x₁ x₂ : Fin (S.card - 1 - i_cut.val) → ℝ) :
    let r := S.orderEmbOfFin rfl i_cut
    let R := m - r.val
    let dR := S.card - 1 - i_cut.val
    let m2 := 2 * R - 1
    let S2 := osDoubledRightS S i_cut
    let t2 := osDoubledRightT S t i_cut ε
    let x_comb : Fin S2.card → ℝ := fun k =>
      if hk : k.val < dR then x₁ ⟨dR - 1 - k.val, by omega⟩
      else x₂ ⟨k.val - dR, by
        have hsc := osDoubledRightS_card S i_cut
        change S2.card = 2 * dR at hsc
        omega⟩
    let u_full₁ : Fin S.card → ℝ := fun i =>
      if hi : i_cut.val < i.val then Real.exp (x₁ ⟨i.val - i_cut.val - 1, by omega⟩) else 1
    let u_full₂ : Fin S.card → ℝ := fun i =>
      if hi : i_cut.val < i.val then Real.exp (x₂ ⟨i.val - i_cut.val - 1, by omega⟩) else 1
    let tR₁ : Fin (R - 1) → ℝ := fun j => osSubstTimes S t u_full₁ ⟨r.val + 1 + j.val, by omega⟩
    let tR₂ : Fin (R - 1) → ℝ := fun j => osSubstTimes S t u_full₂ ⟨r.val + 1 + j.val, by omega⟩
    osSubstTimes S2 t2 (fun k => Real.exp (x_comb k)) =
      (fun k : Fin (R + R - 1) =>
        if hkL : k.val < R - 1 then tR₁ ⟨R - 2 - k.val, by omega⟩
        else if hkM : k.val = R - 1 then ε + ε
        else tR₂ ⟨k.val - R, by omega⟩) ∘ finCongr (by dsimp [m2, R]; omega : m2 = R + R - 1) := by
  intro r R dR m2 S2 t2 x_comb u_full₁ u_full₂ tR₁ tR₂
  have hS2_card : S2.card = 2 * dR := osDoubledRightS_card S i_cut
  ext j
  rcases lt_trichotomy j.val (R - 1) with h1 | h2 | h3
  · simp only [Function.comp_apply, finCongr_apply, Fin.val_cast, dite_eq_left h1, tR₁]
    dsimp only [osSubstTimes]
    by_cases hmem : (⟨r.val + 1 + (R - 2 - j.val), by omega⟩ : Fin m) ∈ S
    · have hj_S2 : j ∈ S2 := (mem_osDoubledRightS_of_lt S i_cut j h1).mpr hmem
      rw [dite_eq_left hj_S2, dite_eq_left hmem]
      let idx := (S.orderIsoOfFin rfl).symm ⟨⟨r.val + 1 + (R - 2 - j.val), by omega⟩, hmem⟩
      have h_ord : S.orderEmbOfFin rfl idx = ⟨r.val + 1 + (R - 2 - j.val), by omega⟩ :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
      have h_gt : i_cut.val < idx.val := Fin.lt_def.mp (by
        rw [← (S.orderEmbOfFin rfl).lt_iff_lt, h_ord]
        change r.val < r.val + 1 + (R - 2 - j.val); omega)
      have h_k2_val : ((S2.orderIsoOfFin rfl).symm ⟨j, hj_S2⟩).val =
          dR - 1 - (idx.val - i_cut.val - 1) := by
        rw [orderIsoOfFin_symm_val_eq_card_filter_lt S2 hj_S2]
        have h_gt_S := orderIsoOfFin_symm_val_add_card_gt S hmem
        have h_eq_card : (S2.filter fun a => a < j).card =
            (S.filter fun a => ⟨r.val + 1 + (R - 2 - j.val), by omega⟩ < a).card := by
          refine Finset.card_bij (fun (a : Fin m2) ha =>
            (⟨r.val + 1 + (R - 2 - a.val), by simp at ha; dsimp [R]; omega⟩ : Fin m)) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter] at ha ⊢
            have ha_lt : a.val < R - 1 := lt_trans (Fin.lt_def.mp ha.2) h1
            exact ⟨(mem_osDoubledRightS_of_lt S i_cut a ha_lt).mp ha.1,
              Fin.lt_def.mpr (by have := Fin.lt_def.mp ha.2; dsimp [R]; omega)⟩
          · intro a₁ ha₁ a₂ ha₂ h
            simp only [Finset.mem_filter] at ha₁ ha₂
            have h1a := Fin.lt_def.mp ha₁.2
            have h2a := Fin.lt_def.mp ha₂.2
            have h_eq := congrArg (Fin.val : Fin m → ℕ) h; dsimp at h_eq; ext; omega
          · intro b hb
            simp only [Finset.mem_filter] at hb
            have hb_gt : r.val + 1 + (R - 2 - j.val) < b.val := Fin.lt_def.mp hb.2
            refine ⟨⟨R - 2 - (b.val - (r.val + 1)), by dsimp [R]; omega⟩, ?_,
              by ext; dsimp [R]; omega⟩
            simp only [Finset.mem_filter]
            refine ⟨(mem_osDoubledRightS_of_lt S i_cut
              ⟨R - 2 - (b.val - (r.val + 1)), by dsimp [R]; omega⟩ (by dsimp [R]; omega)).mpr ?_,
              Fin.lt_def.mpr (by dsimp [R]; omega)⟩
            have h_eq_b : (⟨r.val + 1 + (R - 2 - (R - 2 - (b.val - (r.val + 1)))),
              by omega⟩ : Fin m) = b := by
              ext; dsimp [R]; omega
            rw [h_eq_b]; exact hb.1
        have h_idx_lt := idx.isLt
        dsimp only [idx] at h_gt_S h_gt h_idx_lt ⊢
        dsimp only [dR]; omega
      dsimp only [x_comb, u_full₁]
      rw [dite_eq_left (by have := idx.isLt; dsimp [dR]; omega), dite_eq_left h_gt]
      congr 2; ext; dsimp [dR]; have := idx.isLt; omega
    · have hj_not : j ∉ S2 := fun h => hmem ((mem_osDoubledRightS_of_lt S i_cut j h1).mp h)
      rw [dite_eq_right hj_not, dite_eq_right hmem]
      dsimp only [t2, osDoubledRightT]; rw [dite_eq_left h1]
  · simp only [Function.comp_apply, finCongr_apply, Fin.val_cast,
      dite_eq_right (by omega : ¬ j.val <
      R - 1),
      dite_eq_left h2]
    have hj_not : j ∉ S2 := notMem_osDoubledRightS_mid S i_cut j h2
    rw [osSubstTimes_of_notMem _ _ _ hj_not]
    dsimp only [t2, osDoubledRightT]; rw [dite_eq_right (by omega), dite_eq_left h2]; ring
  · simp only [Function.comp_apply, finCongr_apply, Fin.val_cast,
      dite_eq_right (by omega : ¬ j.val < R - 1), dite_eq_right (by omega : j.val ≠ R - 1), tR₂]
    dsimp only [osSubstTimes]
    by_cases hmem : (⟨r.val + 1 + (j.val - R), by omega⟩ : Fin m) ∈ S
    · have hj_S2 : j ∈ S2 := (mem_osDoubledRightS_of_gt S i_cut j h3).mpr hmem
      rw [dite_eq_left hj_S2, dite_eq_left hmem]
      let idx := (S.orderIsoOfFin rfl).symm ⟨⟨r.val + 1 + (j.val - R), by omega⟩, hmem⟩
      have h_ord : S.orderEmbOfFin rfl idx = ⟨r.val + 1 + (j.val - R), by omega⟩ :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
      have h_gt : i_cut.val < idx.val := Fin.lt_def.mp (by
        rw [← (S.orderEmbOfFin rfl).lt_iff_lt, h_ord]
        change r.val < r.val + 1 + (j.val - R); omega)
      have h_k2_val : ((S2.orderIsoOfFin rfl).symm ⟨j, hj_S2⟩).val =
          dR + (idx.val - i_cut.val - 1) := by
        have h_gt_S2 := orderIsoOfFin_symm_val_add_card_gt S2 hj_S2
        have h_gt_S := orderIsoOfFin_symm_val_add_card_gt S hmem
        have h_eq_card : (S2.filter fun a => j < a).card =
            (S.filter fun a => ⟨r.val + 1 + (j.val - R), by omega⟩ < a).card := by
          refine Finset.card_bij (fun (a : Fin m2) ha =>
            (⟨r.val + 1 + (a.val - R), by simp at ha; dsimp [R]; omega⟩ : Fin m)) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter] at ha ⊢
            have ha_gt : R - 1 < a.val := lt_trans h3 (Fin.lt_def.mp ha.2)
            exact ⟨(mem_osDoubledRightS_of_gt S i_cut a ha_gt).mp ha.1,
              Fin.lt_def.mpr (by have := Fin.lt_def.mp ha.2; dsimp [R]; omega)⟩
          · intro a₁ ha₁ a₂ ha₂ h
            simp only [Finset.mem_filter] at ha₁ ha₂
            have h1a := Fin.lt_def.mp ha₁.2
            have h2a := Fin.lt_def.mp ha₂.2
            have h_eq := congrArg (Fin.val : Fin m → ℕ) h; dsimp at h_eq; ext; omega
          · intro b hb
            simp only [Finset.mem_filter] at hb
            have hb_gt : r.val + 1 + (j.val - R) < b.val := Fin.lt_def.mp hb.2
            refine ⟨⟨R + (b.val - (r.val + 1)), by dsimp [R]; omega⟩, ?_,
              by ext; dsimp [R]; omega⟩
            simp only [Finset.mem_filter]
            refine ⟨(mem_osDoubledRightS_of_gt S i_cut
              ⟨R + (b.val - (r.val + 1)), by dsimp [R]; omega⟩ (by dsimp [R]; omega)).mpr ?_,
              Fin.lt_def.mpr (by dsimp [R]; omega)⟩
            have h_eq_b : (⟨r.val + 1 + (R + (b.val - (r.val + 1)) - R), by omega⟩ : Fin m) =
              b := by
              ext; dsimp [R]; omega
            rw [h_eq_b]; exact hb.1
        have h_idx_lt := idx.isLt
        dsimp only [idx] at h_gt_S h_gt h_idx_lt ⊢
        dsimp only [dR]; omega
      dsimp only [x_comb, u_full₂]
      rw [dite_eq_right (by omega), dite_eq_left h_gt]
      congr 2; ext; dsimp; omega
    · have hj_not : j ∉ S2 := fun h => hmem ((mem_osDoubledRightS_of_gt S i_cut j h3).mp h)
      rw [dite_eq_right hj_not, dite_eq_right hmem]
      dsimp only [t2, osDoubledRightT]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]

lemma os_doubled_right_kernel_of_hyp
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    {M k_lim : ℕ} {θ K_bd B_bd : ℝ} (hK_nn : 0 ≤ K_bd) (hB_nn : 0 ≤ B_bd)
    (hhyp : OSDampedSubsetBound hOS M k_lim θ K_bd B_bd)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (S : Finset (Fin m)) (t : Fin m → ℝ) (ht : ∀ j ∉ S, 0 < t j)
    (i_cut : Fin S.card) (hcard : 2 * (S.card - 1 - i_cut.val) ≤ k_lim) :
    let r : Fin m := S.orderEmbOfFin rfl i_cut
    let R : ℕ := m - r.val
    let α_R : Fin R → ι := fun j => α ⟨r.val + 1 + j.val, by omega⟩
    let x_sp_R : Fin R → Fin 3 → ℝ := fun j => x_sp ⟨r.val + 1 + j.val, by omega⟩
    let B_R : ℝ := (osStarRowBound Sstr) ^ R * K_bd * B_bd ^ (2 * R) *
      (((2 * R).factorial : ℝ) ^ M) *
      (∏ j ∈ Sᶜ.filter (fun j : Fin m => r.val < j.val), (1 + (t j)⁻¹) ^ M) ^ 2
    ∃ K_R : ℝ → (Fin (S.card - 1 - i_cut.val) → ℂ) → (Fin (S.card - 1 - i_cut.val) → ℂ) → ℂ,
      (∀ ε : ℝ, 0 < ε →
        DifferentiableOn ℂ
          (fun p : (Fin (S.card - 1 - i_cut.val) → ℂ) × (Fin (S.card - 1 - i_cut.val) → ℂ) =>
            K_R ε p.1 p.2)
          (TubeDomain (osBox θ) ×ˢ TubeDomain (osBox θ))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ w₁ ∈ TubeDomain (osBox θ), ∀ w₂ ∈ TubeDomain (osBox θ),
        ‖K_R ε w₁ w₂‖ ≤ B_R * (1 + (2 * ε)⁻¹) ^ M) ∧
      (∀ (ε : ℝ) (hε : 0 < ε) (x₁ x₂ : Fin (S.card - 1 - i_cut.val) → ℝ),
        let mkXR : (Fin (S.card - 1 - i_cut.val) → ℝ) → posOrderedEuclidN R := fun uR =>
          let u_full : Fin S.card → ℝ := fun i =>
            if hi : i_cut.val < i.val then Real.exp (uR ⟨i.val - i_cut.val - 1, by omega⟩) else 1
          let t_R : Fin (R - 1) → ℝ := fun j =>
            osSubstTimes S t u_full ⟨r.val + 1 + j.val, by omega⟩
          ⟨osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) t_R ε ∘ finCongr (by omega), by
            have h_pos : ∀ j : Fin (R - 1), 0 < t_R j := fun j =>
              osSubstTimes_pos S ht (fun i => by dsimp [u_full]; split_ifs <;> positivity) _
            have h_mem := osBuildPoints_mem_posOrderedEuclidN (R - 1)
              (x_sp_R ∘ finCongr (by omega)) h_pos hε
            refine ⟨fun i => h_mem.1 (finCongr (by omega) i),
              fun i hi => h_mem.2 (finCongr (by omega) i) (by dsimp; omega)⟩⟩
        let Φ_R : (Fin (S.card - 1 - i_cut.val) → ℝ) → OSHilbert hOS.toReflectionPositiveData :=
          fun uR =>
            (∏ j : Fin (S.card - 1 - i_cut.val), logTimeDamp (uR j : ℂ) ^ M) •
              osBasis hOS.toReflectionPositiveData ⟨R, (α_R, mkXR uR)⟩
        ⟪Φ_R x₁, Φ_R x₂⟫_ℂ = K_R ε (fun j => (x₁ j : ℂ)) (fun j => (x₂ j : ℂ))) := by
  intro r R α_R x_sp_R B_R
  let dR : ℕ := S.card - 1 - i_cut.val
  let m2 : ℕ := 2 * R - 1
  have hm2 : m2 + 1 = R + R := by dsimp [m2, R]; omega
  let x_sp_2 : Fin (m2 + 1) → Fin 3 → ℝ :=
    Fin.append (x_sp_R ∘ Fin.rev) x_sp_R ∘ finCongr hm2
  let S2 : Finset (Fin m2) := osDoubledRightS S i_cut
  have hS2_card : S2.card = 2 * dR := osDoubledRightS_card S i_cut
  let t2 : ℝ → Fin m2 → ℝ := osDoubledRightT S t i_cut
  have ht2_pos : ∀ ε : ℝ, 0 < ε → ∀ j ∉ S2, 0 < t2 ε j :=
    fun _ hε => osDoubledRightT_pos S ht i_cut hε
  have h_prod_compl : ∀ ε : ℝ,
      (∏ j ∈ S2ᶜ, (1 + (t2 ε j)⁻¹) ^ M) =
        (1 + (2 * ε)⁻¹) ^ M *
          (∏ j ∈ Sᶜ.filter (fun j : Fin m => r.val < j.val), (1 + (t j)⁻¹) ^ M) ^ 2 :=
    osDoubledRight_prod_compl M S t i_cut
  let comb : (Fin dR → ℂ) → (Fin dR → ℂ) → (Fin S2.card → ℂ) :=
    fun w₁ w₂ k =>
      if hk : k.val < dR then w₁ ⟨dR - 1 - k.val, by omega⟩
      else w₂ ⟨k.val - dR, by omega⟩
  have h_comb_diff : Differentiable ℂ
      (fun p : (Fin dR → ℂ) × (Fin dR → ℂ) => comb p.1 p.2) :=
    differentiable_pi.mpr fun k => by
      dsimp only [comb]
      split_ifs with hk
      · exact ((ContinuousLinearMap.proj (R := ℂ) (⟨dR - 1 - k.val, by omega⟩ : Fin dR)).comp
          (ContinuousLinearMap.fst ℂ (Fin dR → ℂ) (Fin dR → ℂ))).differentiable
      · exact ((ContinuousLinearMap.proj (R := ℂ) (⟨k.val - dR, by omega⟩ : Fin dR)).comp
          (ContinuousLinearMap.snd ℂ (Fin dR → ℂ) (Fin dR → ℂ))).differentiable
  have h_comb_maps : Set.MapsTo
      (fun p : (Fin dR → ℂ) × (Fin dR → ℂ) => comb p.1 p.2)
      (TubeDomain (osBox θ) ×ˢ TubeDomain (osBox θ)) (TubeDomain (osBox θ)) := by
    intro p hp k
    dsimp only [comb]
    split_ifs with hk
    · exact hp.1 ⟨dR - 1 - k.val, by omega⟩
    · exact hp.2 ⟨k.val - dR, by omega⟩
  classical
  let F_γ : (ε : ℝ) → (0 < ε) → (Fin R → ι) → (Fin S2.card → ℂ) → ℂ := fun ε hε γ =>
    Classical.choose (hhyp m2 (osConcatIdx R R γ α_R ∘ finCongr hm2) x_sp_2 S2 (t2 ε)
      (by omega) (ht2_pos ε hε))
  have hF_γ_spec : ∀ (ε : ℝ) (hε : 0 < ε) (γ : Fin R → ι),
      DifferentiableOn ℂ (F_γ ε hε γ) (TubeDomain (osBox θ)) ∧
      (∀ x : Fin S2.card → ℝ,
        F_γ ε hε γ (fun i => (x i : ℂ)) =
          (∏ i : Fin S2.card, logTimeDamp (x i : ℂ) ^ M) *
            𝒮 (m2 + 1) (osConcatIdx R R γ α_R ∘ finCongr hm2)
              (osBuildPoints m2 x_sp_2 (osSubstTimes S2 (t2 ε) (fun i => Real.exp (x i))) 0)) ∧
      (∀ w ∈ TubeDomain (osBox θ),
        ‖F_γ ε hε γ w‖ ≤ K_bd * B_bd ^ (m2 + 1) * (((m2 + 1).factorial : ℝ) ^ M) *
          ∏ j ∈ S2ᶜ, (1 + (t2 ε j)⁻¹) ^ M) :=
    fun ε hε γ => Classical.choose_spec
      (hhyp m2 (osConcatIdx R R γ α_R ∘ finCongr hm2) x_sp_2 S2 (t2 ε) (by omega) (ht2_pos ε hε))
  let K_R : ℝ → (Fin dR → ℂ) → (Fin dR → ℂ) → ℂ := fun ε w₁ w₂ =>
    if hε : 0 < ε then
      ∑ γ : Fin R → ι, (∏ i : Fin R, Sstr.C (α_R i) (γ i)) * F_γ ε hε γ (comb w₁ w₂)
    else 0
  refine ⟨K_R, ?_, ?_, ?_⟩
  · intro ε hε
    have h_eq : (fun p : (Fin dR → ℂ) × (Fin dR → ℂ) => K_R ε p.1 p.2) =
        fun p => ∑ γ : Fin R → ι, (∏ i : Fin R, Sstr.C (α_R i) (γ i)) *
          F_γ ε hε γ (comb p.1 p.2) := by
      ext p; simp [K_R, hε]
    rw [h_eq]
    refine DifferentiableOn.fun_sum fun γ _ => (differentiableOn_const _).mul ?_
    exact (hF_γ_spec ε hε γ).1.comp h_comb_diff.differentiableOn h_comb_maps
  · intro ε hε w₁ hw₁ w₂ hw₂
    dsimp only [K_R]
    rw [dite_eq_left hε]
    let M_each : ℝ := K_bd * B_bd ^ (2 * R) * (((2 * R).factorial : ℝ) ^ M) *
      ((1 + (2 * ε)⁻¹) ^ M *
        (∏ j ∈ Sᶜ.filter (fun j : Fin m => r.val < j.val), (1 + (t j)⁻¹) ^ M) ^ 2)
    have hM_nn : 0 ≤ M_each := by dsimp [M_each]; positivity
    calc ‖∑ γ : Fin R → ι, (∏ i : Fin R, Sstr.C (α_R i) (γ i)) * F_γ ε hε γ (comb w₁ w₂)‖
        ≤ ∑ γ : Fin R → ι, ‖(∏ i : Fin R, Sstr.C (α_R i) (γ i)) * F_γ ε hε γ (comb w₁ w₂)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ γ : Fin R → ι, (∏ i : Fin R, ‖Sstr.C (α_R i) (γ i)‖) * M_each := by
          refine Finset.sum_le_sum fun γ _ => ?_
          rw [norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          have hbd := (hF_γ_spec ε hε γ).2.2 (comb w₁ w₂) (h_comb_maps (x := (w₁, w₂)) ⟨hw₁, hw₂⟩)
          rw [h_prod_compl ε] at hbd
          have hm2_eq : m2 + 1 = 2 * R := by dsimp [m2, R]; omega
          simpa [M_each, hm2_eq] using hbd
      _ = (∑ γ : Fin R → ι, ∏ i : Fin R, ‖Sstr.C (α_R i) (γ i)‖) * M_each := by
          rw [← Finset.sum_mul]
      _ ≤ (osStarRowBound Sstr) ^ R * M_each :=
          mul_le_mul_of_nonneg_right (sum_prod_norm_starStructure_le Sstr R α_R) hM_nn
      _ = B_R * (1 + (2 * ε)⁻¹) ^ M := by dsimp [B_R, M_each]; ring
  · intro ε hε x₁ x₂
    dsimp only [K_R]
    rw [dite_eq_left hε]
    rw [inner_smul_left, inner_smul_right, inner_osBasis_osBasis_eq]
    have h_conj_x1 : (starRingEnd ℂ) (∏ j : Fin dR, logTimeDamp (x₁ j : ℂ) ^ M) =
        ∏ j : Fin dR, logTimeDamp (x₁ j : ℂ) ^ M := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]; congr 1; dsimp [logTimeDamp]
      rw [map_div₀, map_pow, map_add, map_one, ← Complex.ofReal_exp, Complex.conj_ofReal]
    rw [h_conj_x1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    let x_comb : Fin S2.card → ℝ := fun k =>
      if hk : k.val < dR then x₁ ⟨dR - 1 - k.val, by omega⟩
      else x₂ ⟨k.val - dR, by omega⟩
    have h_comb_real : comb (fun j => (x₁ j : ℂ)) (fun j => (x₂ j : ℂ)) =
        fun k => (x_comb k : ℂ) := by
      ext k; dsimp only [comb, x_comb]; split_ifs <;> rfl
    rw [h_comb_real, (hF_γ_spec ε hε γ).2.1 x_comb]
    have h_prod_damp : (∏ k : Fin S2.card, logTimeDamp (x_comb k : ℂ) ^ M) =
        (∏ j : Fin dR, logTimeDamp (x₁ j : ℂ) ^ M) *
          (∏ j : Fin dR, logTimeDamp (x₂ j : ℂ) ^ M) := by
      have h_u : (Finset.univ : Finset (Fin S2.card)) =
          (Finset.univ.filter fun k : Fin S2.card => k.val < dR) ∪
            (Finset.univ.filter fun k : Fin S2.card => dR ≤ k.val) := by
        ext k; simp; omega
      have h_disj : Disjoint (Finset.univ.filter fun k : Fin S2.card => k.val < dR)
          (Finset.univ.filter fun k : Fin S2.card => dR ≤ k.val) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
      rw [h_u, Finset.prod_union h_disj]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_bij (fun (k : Fin S2.card) hk =>
          (⟨dR - 1 - k.val, by simp at hk; omega⟩ : Fin dR)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          have h1 := congrArg (Fin.val : Fin dR → ℕ) h
          dsimp at h1; ext; omega
        · intro b _
          refine ⟨⟨dR - 1 - b.val, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            by ext; dsimp; omega⟩
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          dsimp only [x_comb]; rw [dite_eq_left hk]
      · refine Finset.prod_bij (fun (k : Fin S2.card) hk =>
          (⟨k.val - dR, by simp at hk; omega⟩ : Fin dR)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          have h1 := congrArg (Fin.val : Fin dR → ℕ) h
          dsimp at h1; ext; omega
        · intro b _
          refine ⟨⟨dR + b.val, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            by ext; dsimp; omega⟩
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          dsimp only [x_comb]; rw [dite_eq_right (by omega)]
    rw [h_prod_damp]
    let u_full₁ : Fin S.card → ℝ := fun i =>
      if hi : i_cut.val < i.val then Real.exp (x₁ ⟨i.val - i_cut.val - 1, by omega⟩) else 1
    let u_full₂ : Fin S.card → ℝ := fun i =>
      if hi : i_cut.val < i.val then Real.exp (x₂ ⟨i.val - i_cut.val - 1, by omega⟩) else 1
    let tR₁ : Fin (R - 1) → ℝ := fun j => osSubstTimes S t u_full₁ ⟨r.val + 1 + j.val, by omega⟩
    let tR₂ : Fin (R - 1) → ℝ := fun j => osSubstTimes S t u_full₂ ⟨r.val + 1 + j.val, by omega⟩
    have h_t_eq := osDoubledRight_t_eq S t i_cut ε x₁ x₂
    dsimp only at h_t_eq
    have h_concat := osConcatPoint_osBuildPoints_eq_shift R R (by dsimp [R]; omega)
      (by dsimp [R]; omega) x_sp_R tR₁ ε x_sp_R tR₂ ε
    dsimp only at h_concat
    have h_pos_all : ∀ k : Fin m2, 0 < osSubstTimes S2 (t2 ε) (fun k => Real.exp (x_comb k)) k :=
      osSubstTimes_pos S2 (ht2_pos ε hε) (fun _ => Real.exp_pos _)
    have h_S_eq : 𝒮 (R + R) (osConcatIdx R R γ α_R)
        (osConcatPoint R R
          (osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) tR₁ ε ∘ finCongr (by omega))
          (osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) tR₂ ε ∘ finCongr (by omega))) =
        𝒮 (m2 + 1) (osConcatIdx R R γ α_R ∘ finCongr hm2)
          (osBuildPoints m2 x_sp_2 (osSubstTimes S2 (t2 ε) (fun k => Real.exp (x_comb k))) 0) := by
      rw [h_concat, ← schwinger_congr_n 𝒮 hm2 (osConcatIdx R R γ α_R)]
      have h_pts_eq : (osBuildPoints (R + R - 1)
          (Fin.append (x_sp_R ∘ Fin.rev) x_sp_R ∘ finCongr (by omega))
          (fun k => if hkL : k.val < R - 1 then tR₁ ⟨R - 2 - k.val, by omega⟩
            else if hkM : k.val = R - 1 then ε + ε
            else tR₂ ⟨k.val - R, by omega⟩)
          (-(ε + ∑ j : Fin (R - 1), tR₁ j)) ∘ finCongr (by omega : R + R = R + R - 1 + 1)) ∘
          finCongr hm2 =
          osBuildPoints m2 x_sp_2 (osSubstTimes S2 (t2 ε) (fun k => Real.exp (x_comb k)))
            (-(ε + ∑ j : Fin (R - 1), tR₁ j)) := by
        ext i μ
        refine Fin.cases ?_ (fun ν => ?_) μ
        · simp only [Function.comp_apply, osBuildPoints_zero_coord]
          congr 1
          refine Finset.sum_bij (fun (k : Fin (R + R - 1)) _ => finCongr (by omega : R + R - 1 =
            m2) k)
            ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
          · intro k₁ _ k₂ _ h; exact (finCongr (by omega : R + R - 1 = m2)).injective h
          · intro b hb
            refine ⟨finCongr (by omega : m2 = R + R - 1) b,
              by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb,
              by ext; rfl⟩
          · intro k _
            exact (congrFun h_t_eq (finCongr (by omega : R + R - 1 = m2) k)).symm
        · rfl
      rw [h_pts_eq]
      exact schwinger_osBuildPoints_shift hOS m2 (osConcatIdx R R γ α_R ∘ finCongr hm2) x_sp_2
        h_pos_all 0 (-(ε + ∑ j : Fin (R - 1), tR₁ j))
    have h_S_eq' : hOS.toReflectionPositiveData.𝒮 (R + R) (osConcatIdx R R γ α_R)
        (osConcatPoint R R
          (osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) tR₁ ε ∘ finCongr (by omega))
          (osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) tR₂ ε ∘ finCongr (by omega))) =
        𝒮 (m2 + 1) (osConcatIdx R R γ α_R ∘ finCongr hm2)
          (osBuildPoints m2 x_sp_2 (osSubstTimes S2 (t2 ε) (fun k => Real.exp (x_comb k))) 0) :=
      h_S_eq
    change (∏ j, logTimeDamp ↑(x₁ j) ^ M) *
      ((∏ j, logTimeDamp ↑(x₂ j) ^ M) *
        ((∏ i, Sstr.C (α_R i) (γ i)) *
          hOS.toReflectionPositiveData.𝒮 (R + R) (osConcatIdx R R γ α_R)
            (osConcatPoint R R
              (osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) tR₁ ε ∘ finCongr (by omega))
              (osBuildPoints (R -
                1) (x_sp_R ∘ finCongr (by omega)) tR₂ ε ∘ finCongr (by omega))))) = _
    rw [h_S_eq']
    ring

lemma continuous_osBasis_of_continuous_points
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι} (hOS : OSAxioms Rrep Sstr η 𝒮)
    {X : Type*} [TopologicalSpace X]
    (L : ℕ) (α : Fin L → ι) (p : X → Fin L → Fin 4 → ℝ)
    (hp_cont : Continuous p) (hp_mem : ∀ x, p x ∈ posOrderedEuclidN L) :
    Continuous (fun x => osBasis hOS.toReflectionPositiveData ⟨L, (α, ⟨p x, hp_mem x⟩)⟩) := by
  let g : X → OSHilbert hOS.toReflectionPositiveData := fun x =>
    osBasis hOS.toReflectionPositiveData ⟨L, (α, ⟨p x, hp_mem x⟩)⟩
  have h_concat_cont : Continuous
      (fun q : X × X => osConcatPoint L L (p q.1) (p q.2)) := by
    refine continuous_pi fun i => continuous_pi fun μ => ?_
    by_cases hi : i.val < L
    · have hi_eq : i = Fin.castAdd L ⟨i.val, hi⟩ := by ext; rfl
      have h_eq : (fun q : X × X => osConcatPoint L L (p q.1) (p q.2) i μ) =
          fun q => euclidTimeReflect (p q.1 (Fin.rev ⟨i.val, hi⟩)) μ := by
        ext q
        conv_lhs => rw [hi_eq]
        rw [osConcatPoint_castAdd]
      rw [h_eq]
      dsimp only [euclidTimeReflect]
      split_ifs
      · exact (((continuous_apply (0 : Fin 4) : Continuous fun v : Fin 4 → ℝ => v 0).comp
          ((continuous_apply (Fin.rev (⟨i.val, hi⟩ : Fin L)) :
            Continuous fun f : Fin L → Fin 4 → ℝ => f (Fin.rev ⟨i.val, hi⟩)))).comp
          (hp_cont.comp continuous_fst)).neg
      · exact ((continuous_apply μ : Continuous fun v : Fin 4 → ℝ => v μ).comp
          ((continuous_apply (Fin.rev (⟨i.val, hi⟩ : Fin L)) :
            Continuous fun f : Fin L → Fin 4 → ℝ => f (Fin.rev ⟨i.val, hi⟩)))).comp
          (hp_cont.comp continuous_fst)
    · have hi_eq : i = Fin.natAdd L ⟨i.val - L, by omega⟩ := by ext; dsimp; omega
      have h_eq : (fun q : X × X => osConcatPoint L L (p q.1) (p q.2) i μ) =
          fun q => p q.2 ⟨i.val - L, by omega⟩ μ := by
        ext q
        conv_lhs => rw [hi_eq]
        rw [osConcatPoint_natAdd]
      rw [h_eq]
      exact ((continuous_apply μ : Continuous fun v : Fin 4 → ℝ => v μ).comp
        ((continuous_apply (⟨i.val - L, by omega⟩ : Fin L) :
          Continuous fun f : Fin L → Fin 4 → ℝ => f ⟨i.val - L, by omega⟩))).comp
        (hp_cont.comp continuous_snd)
  have h_inner_cont : Continuous (fun q : X × X => ⟪g q.1, g q.2⟫_ℂ) := by
    have h_eq : (fun q : X × X => ⟪g q.1, g q.2⟫_ℂ) =
        fun q : X × X => ∑ γ : Fin L → ι, (∏ i : Fin L, Sstr.C (α i) (γ i)) *
          𝒮 (L + L) (osConcatIdx L L γ α) (osConcatPoint L L (p q.1) (p q.2)) := by
      ext q
      dsimp only [g]
      rw [inner_osBasis_osBasis_eq]
      rfl
    rw [h_eq]
    refine continuous_finsetSum Finset.univ fun γ _ => continuous_const.mul ?_
    exact (hOS.os0_smooth (L + L) (osConcatIdx L L γ α)).continuousOn.comp_continuous h_concat_cont
      fun q => osConcatPoint_mem_orderedEuclidN L L (hp_mem q.1) (hp_mem q.2)
  rw [continuous_iff_continuousAt]
  intro x₀
  change ContinuousAt g x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  let φ : X → ℂ := fun x => ⟪g x, g x⟫_ℂ - ⟪g x, g x₀⟫_ℂ - ⟪g x₀, g x⟫_ℂ + ⟪g x₀, g x₀⟫_ℂ
  have hφ_cont : Continuous φ :=
    (((h_inner_cont.comp (continuous_id.prodMk continuous_id)).sub
      (h_inner_cont.comp (continuous_id.prodMk continuous_const))).sub
      (h_inner_cont.comp (continuous_const.prodMk continuous_id))).add continuous_const
  have hφ0 : φ x₀ = 0 := by dsimp [φ]; ring
  have h_ev : ∀ᶠ x in 𝓝 x₀, ‖φ x‖ < ε ^ 2 := by
    have h_ball : Metric.ball (0 : ℂ) (ε ^ 2) ∈ 𝓝 (φ x₀) := by
      rw [hφ0]; exact Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [hφ_cont.continuousAt.tendsto.eventually h_ball] with x hx
    simpa [Metric.mem_ball, dist_zero_right] using hx
  filter_upwards [h_ev] with x hx
  have h_nsq : ‖g x - g x₀‖ ^ 2 = ‖φ x‖ := by
    have h_eq : ⟪g x - g x₀, g x - g x₀⟫_ℂ = φ x := by
      dsimp only [φ]
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    rw [← h_eq, inner_self_eq_norm_sq_to_K]; simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg (g x - g x₀), h_nsq]

lemma continuous_osLeftState_of_continuous_points
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι} (hOS : OSAxioms Rrep Sstr η 𝒮)
    {X : Type*} [TopologicalSpace X]
    (L : ℕ) (α : Fin L → ι) (p : X → Fin L → Fin 4 → ℝ)
    (hp_cont : Continuous p) (hp_mem : ∀ x, p x ∈ posOrderedEuclidN L) :
    Continuous (fun x => osLeftState hOS.toReflectionPositiveData L α ⟨p x, hp_mem x⟩) := by
  unfold osLeftState
  exact continuous_finsetSum Finset.univ fun γ _ =>
    (continuous_const : Continuous fun _ : X => ∏ i : Fin L, Sstr.C (α i) (γ i)).smul
      (continuous_osBasis_of_continuous_points hOS L γ p hp_cont hp_mem)

lemma os_stage0_cut_norm_le
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι} (hOS : OSAxioms Rrep Sstr η 𝒮)
    {C_lg A_lg : ℝ} {M : ℕ} (hC_ge1 : 1 ≤ C_lg) (hA_ge1 : 1 ≤ A_lg)
    (hlg : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ), x ∈ orderedEuclidN n →
      ‖𝒮 n α x‖ ≤ C_lg * A_lg ^ n * ((n.factorial : ℝ) ^ M) *
        ∏ k : Fin (n - 1), (1 + (x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0)⁻¹) ^ M)
    (m : ℕ) (r : Fin m) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (t_all : Fin m → ℝ) (ht_all : ∀ j : Fin m, 0 < t_all j) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let L : ℕ := r.val + 1
    let R : ℕ := m - r.val
    let α_L : Fin L → ι := fun j => α ⟨r.val - j.val, by omega⟩
    let α_R : Fin R → ι := fun j => α ⟨r.val + 1 + j.val, by omega⟩
    let x_sp_L : Fin L → Fin 3 → ℝ := fun j => x_sp ⟨r.val - j.val, by omega⟩
    let x_sp_R : Fin R → Fin 3 → ℝ := fun j => x_sp ⟨r.val + 1 + j.val, by omega⟩
    let pL : Fin L → Fin 4 → ℝ :=
      osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega))
        (fun j => t_all ⟨r.val - 1 - j.val, by omega⟩) ε₀ ∘ finCongr (by omega)
    let pR : Fin R → Fin 4 → ℝ :=
      osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega))
        (fun j => t_all ⟨r.val + 1 + j.val, by omega⟩) ε₀ ∘ finCongr (by omega)
    ∀ (hpL : pL ∈ posOrderedEuclidN L) (hpR : pR ∈ posOrderedEuclidN R),
      ‖osLeftState hOS.toReflectionPositiveData L α_L ⟨pL, hpL⟩‖ *
        ‖osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨pR, hpR⟩)⟩‖ ≤
        C_lg * (osStarRowBound Sstr * A_lg * (2 : ℝ) ^ M) ^ (m + 1) *
          (((m + 1).factorial : ℝ) ^ M) * (1 + (2 * ε₀)⁻¹) ^ M *
          (∏ j ∈ Finset.univ.erase r, (1 + (t_all j)⁻¹) ^ M) := by
  intro L R α_L α_R x_sp_L x_sp_R pL pR hpL hpR
  have h_L_sq : ‖osLeftState hOS.toReflectionPositiveData L α_L ⟨pL, hpL⟩‖ ^ 2 ≤
      (osStarRowBound Sstr) ^ L * C_lg * A_lg ^ (2 * L) * (((2 * L).factorial : ℝ) ^ M) *
        (1 + (2 * ε₀)⁻¹) ^ M *
        (∏ j : Fin (L - 1), (1 + (t_all ⟨j.val, by omega⟩)⁻¹) ^ M) ^ 2 := by
    have h_raw : ‖osLeftState hOS.toReflectionPositiveData L α_L ⟨pL, hpL⟩‖ ^ 2 ≤
        (osStarRowBound Sstr) ^ L *
          (C_lg * A_lg ^ (2 * L) * (((2 * L).factorial : ℝ) ^ M) *
            (1 + (2 * ε₀)⁻¹) ^ M *
            (∏ j : Fin (L - 1), (1 + (t_all ⟨j.val, by omega⟩)⁻¹) ^ M) ^ 2) := by
      refine norm_sq_osLeftState_le hOS.toReflectionPositiveData L α_L _ (by
        have h_pr : 0 ≤ ∏ j : Fin (L - 1), (1 + (t_all ⟨j.val, by omega⟩)⁻¹) ^ M :=
          Finset.prod_nonneg fun j _ => pow_nonneg (by
            have := ht_all ⟨j.val, by omega⟩; positivity) M
        positivity) ?_
      intro γ₁
      let tL := fun j : Fin (L - 1) => t_all ⟨r.val - 1 - j.val, by omega⟩
      have h_concat := osConcatPoint_osBuildPoints_eq_shift L L (by omega) (by omega)
        x_sp_L tL ε₀ x_sp_L tL ε₀
      dsimp only at h_concat
      have h_ord := osConcatPoint_mem_orderedEuclidN L L hpL hpL
      have h_bd := hlg (L + L) (osConcatIdx L L α_L γ₁) _ h_ord
      have h_prod_eq : (∏ k : Fin (L + L - 1),
          (1 + (osConcatPoint L L pL pL ⟨k.val + 1, by omega⟩ 0 -
            osConcatPoint L L pL pL ⟨k.val, by omega⟩ 0)⁻¹) ^ M) =
          (1 + (2 * ε₀)⁻¹) ^ M * (∏ j : Fin (L - 1), (1 + (t_all ⟨j.val,
            by omega⟩)⁻¹) ^ M) ^ 2 := by
        have h_diff : ∀ k : Fin (L + L - 1),
            osConcatPoint L L pL pL ⟨k.val + 1, by omega⟩ 0 -
              osConcatPoint L L pL pL ⟨k.val, by omega⟩ 0 =
            if hkL : k.val < L - 1 then t_all ⟨k.val, by omega⟩
            else if hkM : k.val = L - 1 then 2 * ε₀
            else t_all ⟨r.val - 1 - (k.val - L), by omega⟩ := by
          intro k
          change osConcatPoint L L (osBuildPoints (L -
            1) (x_sp_L ∘ finCongr (by omega)) tL ε₀ ∘ finCongr (by omega))
            (osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega)) tL ε₀ ∘ finCongr (by omega))
            ⟨k.val + 1, by omega⟩ 0 - _ = _
          rw [h_concat]
          have hd := osBuildPoints_time_diff (L + L - 1)
            (Fin.append (x_sp_L ∘ Fin.rev) x_sp_L ∘ finCongr (by omega))
            (fun j : Fin (L + L - 1) =>
              if hjL : j.val < L - 1 then tL ⟨L - 2 - j.val, by omega⟩
              else if hjM : j.val = L - 1 then ε₀ + ε₀
              else tL ⟨j.val - L, by omega⟩)
            (-(ε₀ + ∑ j : Fin (L - 1), tL j)) k
          have h_lhs : (osBuildPoints (L + L - 1) _ _ _ ∘ finCongr (by omega : L + L =
            L + L - 1 + 1))
              ⟨k.val + 1, by omega⟩ 0 -
              (osBuildPoints (L + L - 1) _ _ _ ∘ finCongr (by omega : L + L = L + L - 1 + 1))
              ⟨k.val, by omega⟩ 0 =
              (if hkL : k.val < L - 1 then tL ⟨L - 2 - k.val, by omega⟩
              else if hkM : k.val = L - 1 then ε₀ + ε₀
              else tL ⟨k.val - L, by omega⟩) := hd
          rw [h_lhs]
          split_ifs with h1 h2
          · dsimp only [tL]; congr 1; ext; dsimp [L]; omega
          · ring
          · rfl
        simp_rw [h_diff]
        let Cmid : Fin (L + L - 1) := ⟨L - 1, by omega⟩
        have h_u : (Finset.univ : Finset (Fin (L + L - 1))) =
            insert Cmid ((Finset.univ.filter fun k : Fin (L + L - 1) => k.val < L - 1) ∪
              (Finset.univ.filter fun k : Fin (L + L - 1) => L ≤ k.val)) := by
          ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
            Finset.mem_filter, true_and, Fin.ext_iff, Cmid, true_iff]; omega
        have h_not : Cmid ∉ (Finset.univ.filter fun k : Fin (L + L - 1) => k.val < L - 1) ∪
            (Finset.univ.filter fun k : Fin (L + L - 1) => L ≤ k.val) := by
          simp [Cmid]; omega
        have h_disj : Disjoint (Finset.univ.filter fun k : Fin (L + L - 1) => k.val < L - 1)
            (Finset.univ.filter fun k : Fin (L + L - 1) => L ≤ k.val) := by
          rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
        rw [h_u, Finset.prod_insert h_not, Finset.prod_union h_disj]
        have h_mid : (if hkL : Cmid.val < L - 1 then t_all ⟨Cmid.val, by omega⟩
            else if hkM : Cmid.val = L - 1 then 2 * ε₀
            else t_all ⟨r.val - 1 - (Cmid.val - L), by omega⟩) = 2 * ε₀ := by
          simp [Cmid]
        rw [h_mid, sq]
        congr 1
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_bij (fun (k : Fin (L + L - 1)) hk =>
            (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin (L - 1))) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (L - 1) → ℕ) h)
          · intro b _; refine ⟨⟨b.val, by omega⟩, by simp, by ext; rfl⟩
          · intro k hk; rw [dite_eq_left (Finset.mem_filter.mp hk).2]
        · refine Finset.prod_bij (fun (k : Fin (L + L - 1)) hk =>
            (⟨r.val - 1 - (k.val - L), by simp at hk; dsimp [L]; omega⟩ : Fin (L - 1))) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ hk₁ k₂ hk₂ h
            simp at hk₁ hk₂
            have h1 := congrArg (Fin.val : Fin (L - 1) → ℕ) h; dsimp at h1; ext; omega
          · intro b _; refine ⟨⟨L + (r.val - 1 - b.val), by dsimp [L]; omega⟩,
              by simp, by ext; dsimp [L]; omega⟩
          · intro k hk; simp at hk; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      rw [h_prod_eq] at h_bd
      have h2L : L + L = 2 * L := by omega
      have h_eq : C_lg * A_lg ^ (L + L) * ((L + L).factorial : ℝ) ^ M *
          ((1 + (2 * ε₀)⁻¹) ^ M * (∏ j : Fin (L - 1), (1 + (t_all ⟨j.val, by omega⟩)⁻¹) ^ M) ^ 2) =
          C_lg * A_lg ^ (2 * L) * ((2 * L).factorial : ℝ) ^ M *
            (1 + (2 * ε₀)⁻¹) ^ M * (∏ j : Fin (L - 1), (1 + (t_all ⟨j.val,
              by omega⟩)⁻¹) ^ M) ^ 2 := by
        rw [h2L]; ring
      exact h_bd.trans_eq h_eq
    linarith [h_raw]
  have h_R_sq : ‖osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨pR, hpR⟩)⟩‖ ^ 2 ≤
      (osStarRowBound Sstr) ^ R * C_lg * A_lg ^ (2 * R) * (((2 * R).factorial : ℝ) ^ M) *
        (1 + (2 * ε₀)⁻¹) ^ M *
        (∏ j : Fin (R - 1), (1 + (t_all ⟨r.val + 1 + j.val, by omega⟩)⁻¹) ^ M) ^ 2 := by
    have h_raw : ‖osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨pR, hpR⟩)⟩‖ ^ 2 ≤
        (osStarRowBound Sstr) ^ R *
          (C_lg * A_lg ^ (2 * R) * (((2 * R).factorial : ℝ) ^ M) *
            (1 + (2 * ε₀)⁻¹) ^ M *
            (∏ j : Fin (R - 1), (1 + (t_all ⟨r.val + 1 + j.val, by omega⟩)⁻¹) ^ M) ^ 2) := by
      refine norm_sq_osBasis_le hOS.toReflectionPositiveData R α_R _ (by
        have h_pr : 0 ≤ ∏ j : Fin (R - 1), (1 + (t_all ⟨r.val + 1 + j.val, by omega⟩)⁻¹) ^ M :=
          Finset.prod_nonneg fun j _ =>
            pow_nonneg (by have := ht_all ⟨r.val + 1 + j.val, by omega⟩; positivity) M
        positivity) ?_
      intro γ₁
      let tR := fun j : Fin (R - 1) => t_all ⟨r.val + 1 + j.val, by omega⟩
      have h_concat := osConcatPoint_osBuildPoints_eq_shift R R (by dsimp [R]; omega)
        (by dsimp [R]; omega) x_sp_R tR ε₀ x_sp_R tR ε₀
      dsimp only at h_concat
      have h_ord := osConcatPoint_mem_orderedEuclidN R R hpR hpR
      have h_bd := hlg (R + R) (osConcatIdx R R γ₁ α_R) _ h_ord
      have h_prod_eq : (∏ k : Fin (R + R - 1),
          (1 + (osConcatPoint R R pR pR ⟨k.val + 1, by omega⟩ 0 -
            osConcatPoint R R pR pR ⟨k.val, by omega⟩ 0)⁻¹) ^ M) =
          (1 + (2 * ε₀)⁻¹) ^ M * (∏ j : Fin (R - 1), (1 + (t_all ⟨r.val + 1 + j.val,
            by omega⟩)⁻¹) ^ M) ^ 2 := by
        have h_diff : ∀ k : Fin (R + R - 1),
            osConcatPoint R R pR pR ⟨k.val + 1, by omega⟩ 0 -
              osConcatPoint R R pR pR ⟨k.val, by omega⟩ 0 =
            if hkL : k.val < R - 1 then t_all ⟨r.val + 1 + (R - 2 - k.val), by omega⟩
            else if hkM : k.val = R - 1 then 2 * ε₀
            else t_all ⟨r.val + 1 + (k.val - R), by omega⟩ := by
          intro k
          change osConcatPoint R R (osBuildPoints (R -
            1) (x_sp_R ∘ finCongr (by omega)) tR ε₀ ∘ finCongr (by omega))
            (osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega)) tR ε₀ ∘ finCongr (by omega))
            ⟨k.val + 1, by omega⟩ 0 - _ = _
          rw [h_concat]
          have hd := osBuildPoints_time_diff (R + R - 1)
            (Fin.append (x_sp_R ∘ Fin.rev) x_sp_R ∘ finCongr (by omega))
            (fun j : Fin (R + R - 1) =>
              if hjL : j.val < R - 1 then tR ⟨R - 2 - j.val, by omega⟩
              else if hjM : j.val = R - 1 then ε₀ + ε₀
              else tR ⟨j.val - R, by omega⟩)
            (-(ε₀ + ∑ j : Fin (R - 1), tR j)) k
          have h_lhs : (osBuildPoints (R + R - 1) _ _ _ ∘ finCongr (by omega : R + R =
            R + R - 1 + 1))
              ⟨k.val + 1, by omega⟩ 0 -
              (osBuildPoints (R + R - 1) _ _ _ ∘ finCongr (by omega : R + R = R + R - 1 + 1))
              ⟨k.val, by omega⟩ 0 =
              (if hkL : k.val < R - 1 then tR ⟨R - 2 - k.val, by omega⟩
              else if hkM : k.val = R - 1 then ε₀ + ε₀
              else tR ⟨k.val - R, by omega⟩) := hd
          rw [h_lhs]
          split_ifs with h1 h2
          · rfl
          · ring
          · rfl
        simp_rw [h_diff]
        let Cmid : Fin (R + R - 1) := ⟨R - 1, by dsimp [R]; omega⟩
        have h_u : (Finset.univ : Finset (Fin (R + R - 1))) =
            insert Cmid ((Finset.univ.filter fun k : Fin (R + R - 1) => k.val < R - 1) ∪
              (Finset.univ.filter fun k : Fin (R + R - 1) => R ≤ k.val)) := by
          ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
            Finset.mem_filter, true_and, Fin.ext_iff, Cmid, true_iff]; dsimp [R]; omega
        have h_not : Cmid ∉ (Finset.univ.filter fun k : Fin (R + R - 1) => k.val < R - 1) ∪
            (Finset.univ.filter fun k : Fin (R + R - 1) => R ≤ k.val) := by
          simp [Cmid]; dsimp [R]; omega
        have h_disj : Disjoint (Finset.univ.filter fun k : Fin (R + R - 1) => k.val < R - 1)
            (Finset.univ.filter fun k : Fin (R + R - 1) => R ≤ k.val) := by
          rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
        rw [h_u, Finset.prod_insert h_not, Finset.prod_union h_disj]
        have h_mid : (if hkL : Cmid.val <
          R - 1 then t_all ⟨r.val + 1 + (R - 2 - Cmid.val), by omega⟩
            else if hkM : Cmid.val = R - 1 then 2 * ε₀
            else t_all ⟨r.val + 1 + (Cmid.val - R), by omega⟩) = 2 * ε₀ := by
          simp [Cmid]
        rw [h_mid, sq]
        congr 1
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_bij (fun (k : Fin (R + R - 1)) hk =>
            (⟨R - 2 - k.val, by simp at hk; dsimp [R]; omega⟩ : Fin (R - 1))) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ hk₁ k₂ hk₂ h
            simp at hk₁ hk₂
            have h1 := congrArg (Fin.val : Fin (R - 1) → ℕ) h; dsimp at h1; ext; omega
          · intro b _; refine ⟨⟨R - 2 - b.val, by dsimp [R]; omega⟩,
              by simp; dsimp [R]; omega, by ext; dsimp [R]; omega⟩
          · intro k hk; rw [dite_eq_left (Finset.mem_filter.mp hk).2]
        · refine Finset.prod_bij (fun (k : Fin (R + R - 1)) hk =>
            (⟨k.val - R, by simp at hk; dsimp [R]; omega⟩ : Fin (R - 1))) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ hk₁ k₂ hk₂ h
            simp at hk₁ hk₂
            have h1 := congrArg (Fin.val : Fin (R - 1) → ℕ) h; dsimp at h1; ext; omega
          · intro b _; refine ⟨⟨R + b.val, by dsimp [R]; omega⟩,
              by simp, by ext; dsimp [R]; omega⟩
          · intro k hk; simp at hk; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      rw [h_prod_eq] at h_bd
      have h2R : R + R = 2 * R := by omega
      have h_eq : C_lg * A_lg ^ (R + R) * ((R + R).factorial : ℝ) ^ M *
          ((1 + (2 * ε₀)⁻¹) ^ M * (∏ j : Fin (R - 1), (1 + (t_all ⟨r.val + 1 + j.val,
            by omega⟩)⁻¹) ^ M) ^ 2) =
          C_lg * A_lg ^ (2 * R) * ((2 * R).factorial : ℝ) ^ M *
            (1 + (2 * ε₀)⁻¹) ^ M * (∏ j : Fin (R - 1), (1 + (t_all ⟨r.val + 1 + j.val,
              by omega⟩)⁻¹) ^ M) ^ 2 := by
        rw [h2R]; ring
      exact h_bd.trans_eq h_eq
    linarith [h_raw]
  have hLR : L + R = m + 1 := by dsimp [L, R]; omega
  have h_fact := two_mul_factorial_mul_le L R
  rw [hLR] at h_fact
  have h_factM : (((2 * L).factorial : ℝ) ^ M) * (((2 * R).factorial : ℝ) ^ M) ≤
      ((2 : ℝ) ^ M) ^ (2 * (m + 1)) * ((((m + 1).factorial : ℝ) ^ M) ^ 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) h_fact M
    rw [mul_pow, mul_pow] at h1
    calc ((2 * L).factorial : ℝ) ^ M * ((2 * R).factorial : ℝ) ^ M
        ≤ ((4 : ℝ) ^ (m + 1)) ^ M * (((m + 1).factorial : ℝ) ^ 2) ^ M := h1
      _ = ((2 : ℝ) ^ M) ^ (2 * (m + 1)) * (((m + 1).factorial : ℝ) ^ M) ^ 2 := by
          have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          rw [h4, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          exact congrArg₂ (· * ·) (congrArg _ (by ring)) (congrArg _ (by ring))
  have h_pr_split : (∏ j : Fin (L - 1), (1 + (t_all ⟨j.val, by omega⟩)⁻¹) ^ M) *
      (∏ j : Fin (R - 1), (1 + (t_all ⟨r.val + 1 + j.val, by omega⟩)⁻¹) ^ M) =
      ∏ j ∈ Finset.univ.erase r, (1 + (t_all j)⁻¹) ^ M := by
    have h_u : Finset.univ.erase r =
        (Finset.univ.filter fun j : Fin m => j.val < r.val) ∪
          (Finset.univ.filter fun j : Fin m => r.val < j.val) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]; omega
    have h_disj : Disjoint (Finset.univ.filter fun j : Fin m => j.val < r.val)
        (Finset.univ.filter fun j : Fin m => r.val < j.val) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
    rw [h_u, Finset.prod_union h_disj]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_bij (fun (j : Fin (L - 1)) _ => (⟨j.val, by omega⟩ : Fin m))
        ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [L]; exact j.isLt⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
      · intro b hb; simp at hb; refine ⟨⟨b.val, by dsimp [L]; omega⟩, Finset.mem_univ _,
          by ext; rfl⟩
      · intro j _; rfl
    · refine Finset.prod_bij (fun (j : Fin (R - 1)) _ => (⟨r.val + 1 + j.val, by omega⟩ : Fin m))
        ?_ ?_ ?_ ?_
      · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro j₁ _ j₂ _ h
        have h1 := congrArg (Fin.val : Fin m → ℕ) h; dsimp at h1; ext; omega
      · intro b hb; simp at hb
        refine ⟨⟨b.val - r.val - 1, by dsimp [R]; omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
      · intro j _; rfl
  have h_SR_ge1 := one_le_osStarRowBound Sstr
  have h_SR_sq : (osStarRowBound Sstr) ^ (m + 1) ≤ ((osStarRowBound Sstr) ^ (m + 1)) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_SR_ge1)
  have h_sq_prod : (‖osLeftState hOS.toReflectionPositiveData L α_L ⟨pL, hpL⟩‖ *
      ‖osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨pR, hpR⟩)⟩‖) ^ 2 ≤
      (C_lg * (osStarRowBound Sstr * A_lg * (2 : ℝ) ^ M) ^ (m + 1) *
        (((m + 1).factorial : ℝ) ^ M) * (1 + (2 * ε₀)⁻¹) ^ M *
        (∏ j ∈ Finset.univ.erase r, (1 + (t_all j)⁻¹) ^ M)) ^ 2 := by
    rw [mul_pow]
    have h_m := mul_le_mul h_L_sq h_R_sq (sq_nonneg _) (by
      have h_pr : 0 ≤ ∏ j : Fin (L - 1), (1 + (t_all ⟨j.val, by omega⟩)⁻¹) ^ M :=
        Finset.prod_nonneg fun j _ => pow_nonneg (by have := ht_all ⟨j.val, by omega⟩; positivity) M
      positivity)
    have h_rw_2m : 2 * (m + 1) = 2 * L + 2 * R := by omega
    have h_lhs_rw :
        ((osStarRowBound Sstr) ^ L * C_lg * A_lg ^ (2 * L) * ((2 * L).factorial : ℝ) ^ M *
          (1 + (2 * ε₀)⁻¹) ^ M *
          (∏ j : Fin (L - 1), (1 + (t_all ⟨j.val, by omega⟩)⁻¹) ^ M) ^ 2) *
        ((osStarRowBound Sstr) ^ R * C_lg * A_lg ^ (2 * R) * ((2 * R).factorial : ℝ) ^ M *
          (1 + (2 * ε₀)⁻¹) ^ M *
          (∏ j : Fin (R - 1), (1 + (t_all ⟨r.val + 1 + j.val, by omega⟩)⁻¹) ^ M) ^ 2) =
        C_lg ^ 2 * (osStarRowBound Sstr) ^ (m + 1) * A_lg ^ (2 * (m + 1)) *
          (((2 * L).factorial : ℝ) ^ M * ((2 * R).factorial : ℝ) ^ M) *
          ((1 + (2 * ε₀)⁻¹) ^ M) ^ 2 *
          (∏ j ∈ Finset.univ.erase r, (1 + (t_all j)⁻¹) ^ M) ^ 2 := by
      rw [← h_pr_split, mul_pow, h_rw_2m, ← hLR, pow_add (osStarRowBound Sstr) L R,
        pow_add A_lg (2 * L) (2 * R)]
      ring
    rw [h_lhs_rw] at h_m
    calc ‖osLeftState hOS.toReflectionPositiveData L α_L ⟨pL, hpL⟩‖ ^ 2 *
          ‖osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨pR, hpR⟩)⟩‖ ^ 2
        ≤ C_lg ^ 2 * (osStarRowBound Sstr) ^ (m + 1) * A_lg ^ (2 * (m + 1)) *
            (((2 * L).factorial : ℝ) ^ M * ((2 * R).factorial : ℝ) ^ M) *
            ((1 + (2 * ε₀)⁻¹) ^ M) ^ 2 *
            (∏ j ∈ Finset.univ.erase r, (1 + (t_all j)⁻¹) ^ M) ^ 2 := h_m
      _ ≤ C_lg ^ 2 * ((osStarRowBound Sstr) ^ (m + 1)) ^ 2 * A_lg ^ (2 * (m + 1)) *
            (((2 : ℝ) ^ M) ^ (2 * (m + 1)) * (((m + 1).factorial : ℝ) ^ M) ^ 2) *
            ((1 + (2 * ε₀)⁻¹) ^ M) ^ 2 *
            (∏ j ∈ Finset.univ.erase r, (1 + (t_all j)⁻¹) ^ M) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          refine mul_le_mul ?_ h_factM (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left h_SR_sq (by positivity)
      _ = (C_lg * (osStarRowBound Sstr * A_lg * (2 : ℝ) ^ M) ^ (m + 1) *
            (((m + 1).factorial : ℝ) ^ M) * (1 + (2 * ε₀)⁻¹) ^ M *
            (∏ j ∈ Finset.univ.erase r, (1 + (t_all j)⁻¹) ^ M)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
            ← pow_mul A_lg, ← pow_mul ((2 : ℝ) ^ M), mul_comm (m + 1) 2]
          ring
  have h_rhs_nn : 0 ≤ C_lg * (osStarRowBound Sstr * A_lg * (2 : ℝ) ^ M) ^ (m + 1) *
      (((m + 1).factorial : ℝ) ^ M) * (1 + (2 * ε₀)⁻¹) ^ M *
      (∏ j ∈ Finset.univ.erase r, (1 + (t_all j)⁻¹) ^ M) := by
    have h_pr_nn : 0 ≤ ∏ j ∈ Finset.univ.erase r, (1 + (t_all j)⁻¹) ^ M :=
      Finset.prod_nonneg fun j _ => pow_nonneg (by have := ht_all j; positivity) M
    positivity
  nlinarith [sq_nonneg (‖osLeftState hOS.toReflectionPositiveData L α_L ⟨pL, hpL⟩‖ *
    ‖osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨pR, hpR⟩)⟩‖ -
    (C_lg * (osStarRowBound Sstr * A_lg * (2 : ℝ) ^ M) ^ (m + 1) *
      (((m + 1).factorial : ℝ) ^ M) * (1 + (2 * ε₀)⁻¹) ^ M *
      (∏ j ∈ Finset.univ.erase r, (1 + (t_all j)⁻¹) ^ M)))]

private lemma os_stage0_one_cut
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hcontr : OSContractionCondition hOS.toReflectionPositiveData)
    {C_lg A_lg : ℝ} {M : ℕ} (hC_ge1 : 1 ≤ C_lg) (hA_ge1 : 1 ≤ A_lg)
    (hlg : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ), x ∈ orderedEuclidN n →
      ‖𝒮 n α x‖ ≤ C_lg * A_lg ^ n * ((n.factorial : ℝ) ^ M) *
        ∏ k : Fin (n - 1), (1 + (x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0)⁻¹) ^ M)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (S : Finset (Fin m)) (t : Fin m → ℝ) (ht : ∀ j ∉ S, 0 < t j)
    (i_cut : Fin S.card) :
    let C0 : ℝ := C_lg * (8 : ℝ) ^ M
    let A0 : ℝ := osStarRowBound Sstr * A_lg * (4 : ℝ) ^ M
    let B_all : ℝ := C0 * A0 ^ (m + 1) * (((m + 1).factorial : ℝ) ^ M) *
      ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M
    let f₀ : (Fin S.card → ℝ) → ℂ := fun x =>
      (∏ i : Fin S.card, logTimeDamp (x i : ℂ) ^ M) *
        𝒮 (m + 1) α (osBuildPoints m x_sp (osSubstTimes S t (fun i => Real.exp (x i))) 0)
    ∃ fb : (Fin S.card → ℂ) → ℂ,
      ContinuousOn fb (FlatStrip S.card (Real.pi / 4) i_cut) ∧
      (∀ x : Fin S.card → ℝ, fb (fun j => (x j : ℂ)) = f₀ x) ∧
      (∀ z ∈ FlatStrip S.card (Real.pi / 4) i_cut, ‖fb z‖ ≤ B_all) ∧
      (∀ x : Fin S.card → ℝ,
        DifferentiableOn ℂ (fun w => fb (Function.update (fun j => (x j : ℂ)) i_cut w))
          { w : ℂ | |w.im| < Real.pi / 4 }) := by
  intro C0 A0 B_all f₀
  let r : Fin m := S.orderEmbOfFin rfl i_cut
  let L : ℕ := r.val + 1
  let R : ℕ := m - r.val
  let α_L : Fin L → ι := fun j => α ⟨r.val - j.val, by omega⟩
  let α_R : Fin R → ι := fun j => α ⟨r.val + 1 + j.val, by omega⟩
  let x_sp_L : Fin L → Fin 3 → ℝ := fun j => x_sp ⟨r.val - j.val, by omega⟩
  let x_sp_R : Fin R → Fin 3 → ℝ := fun j => x_sp ⟨r.val + 1 + j.val, by omega⟩
  let mk_t : (Fin S.card → ℂ) → Fin m → ℝ := fun z =>
    osSubstTimes S t (fun i => Real.exp (z i).re)
  have h_mkt_pos : ∀ z : Fin S.card → ℂ, ∀ j : Fin m, 0 < mk_t z j := fun z =>
    osSubstTimes_pos S ht fun i => Real.exp_pos _
  let mk_pL : ℝ → (Fin S.card → ℂ) → Fin L → Fin 4 → ℝ := fun ε z =>
    osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega))
      (fun j => mk_t z ⟨r.val - 1 - j.val, by omega⟩) ε ∘ finCongr (by omega)
  let mk_pR : ℝ → (Fin S.card → ℂ) → Fin R → Fin 4 → ℝ := fun ε z =>
    osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega))
      (fun j => mk_t z ⟨r.val + 1 + j.val, by omega⟩) ε ∘ finCongr (by omega)
  have h_pL_mem : ∀ ε : ℝ, 0 < ε → ∀ z, mk_pL ε z ∈ posOrderedEuclidN L := by
    intro ε hε z
    have hm := osBuildPoints_mem_posOrderedEuclidN (L - 1) (x_sp_L ∘ finCongr (by omega))
      (fun j : Fin (L - 1) => h_mkt_pos z ⟨r.val - 1 - j.val, by omega⟩) hε
    exact ⟨fun i => hm.1 _, fun i hi => hm.2 _ (by dsimp; omega)⟩
  have h_pR_mem : ∀ ε : ℝ, 0 < ε → ∀ z, mk_pR ε z ∈ posOrderedEuclidN R := by
    intro ε hε z
    have hm := osBuildPoints_mem_posOrderedEuclidN (R - 1) (x_sp_R ∘ finCongr (by omega))
      (fun j : Fin (R - 1) => h_mkt_pos z ⟨r.val + 1 + j.val, by omega⟩) hε
    exact ⟨fun i => hm.1 (finCongr (by omega) i),
      fun i hi => hm.2 (finCongr (by omega) i) (by dsimp; omega)⟩
  have h_pL_cont : ∀ ε : ℝ, Continuous (mk_pL ε) := fun ε => by
    refine continuous_pi fun i => continuous_pi fun μ => ?_
    refine Fin.cases ?_ (fun ν => continuous_const) μ
    simp only [mk_pL, Function.comp_apply, osBuildPoints_zero_coord]
    have h_sum : Continuous (fun a : Fin S.card → ℂ =>
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (L - 1) => j.val < (finCongr (by omega : L = L - 1 + 1) i).val),
          mk_t a ⟨r.val - 1 - j.val, by omega⟩) :=
      continuous_finsetSum _ fun j _ => by
        dsimp only [mk_t, osSubstTimes]
        split_ifs
        · exact Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_apply _))
        · exact continuous_const
    exact continuous_const.add h_sum
  have h_pR_cont : ∀ ε : ℝ, Continuous (mk_pR ε) := fun ε => by
    refine continuous_pi fun i => continuous_pi fun μ => ?_
    refine Fin.cases ?_ (fun ν => continuous_const) μ
    simp only [mk_pR, Function.comp_apply, osBuildPoints_zero_coord]
    have h_sum : Continuous (fun a : Fin S.card → ℂ =>
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (R - 1) => j.val < (finCongr (by omega : R = R - 1 + 1) i).val),
          mk_t a ⟨r.val + 1 + j.val, by omega⟩) :=
      continuous_finsetSum _ fun j _ => by
        dsimp only [mk_t, osSubstTimes]
        split_ifs
        · exact Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_apply _))
        · exact continuous_const
    exact continuous_const.add h_sum
  have h_upd_pL : ∀ (z : Fin S.card → ℂ) (e : ℝ) (w : ℂ),
      mk_pL e (Function.update z i_cut w) = mk_pL e z := by
    intro z e w
    ext i μ
    simp only [mk_pL, Function.comp_apply]
    refine Fin.cases ?_ (fun ν => by simp only [osBuildPoints, Fin.cons_succ]) μ
    simp only [osBuildPoints_zero_coord]
    refine congrArg (e + ·) (Finset.sum_congr rfl fun j _ => ?_)
    dsimp only [mk_t, osSubstTimes]
    split_ifs with hmem
    · have hne : (S.orderIsoOfFin rfl).symm ⟨⟨r.val - 1 - j.val, by omega⟩, hmem⟩ ≠ i_cut := by
        intro heq
        have h_o : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨⟨r.val - 1 - j.val,
          by omega⟩, hmem⟩) =
            ⟨r.val - 1 - j.val, by omega⟩ :=
              congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
        rw [heq] at h_o
        have hv := congrArg Fin.val h_o; dsimp at hv; omega
      rw [Function.update_of_ne hne]
    · rfl
  have h_upd_pR : ∀ (z : Fin S.card → ℂ) (e : ℝ) (w : ℂ),
      mk_pR e (Function.update z i_cut w) = mk_pR e z := by
    intro z e w
    ext i μ
    simp only [mk_pR, Function.comp_apply]
    refine Fin.cases ?_ (fun ν => by simp only [osBuildPoints, Fin.cons_succ]) μ
    simp only [osBuildPoints_zero_coord]
    refine congrArg (e + ·) (Finset.sum_congr rfl fun j _ => ?_)
    dsimp only [mk_t, osSubstTimes]
    split_ifs with hmem
    · have hne : (S.orderIsoOfFin rfl).symm ⟨⟨r.val + 1 + j.val, by omega⟩, hmem⟩ ≠ i_cut := by
        intro heq
        have h_o : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨⟨r.val + 1 + j.val,
          by omega⟩, hmem⟩) =
            ⟨r.val + 1 + j.val, by omega⟩ :=
              congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
        rw [heq] at h_o
        have hv := congrArg Fin.val h_o; dsimp at hv; omega
      rw [Function.update_of_ne hne]
    · rfl
  let fb_eps : (ε : ℝ) → (0 < ε) → (Fin S.card → ℂ) → ℂ := fun ε hε z =>
    (∏ i : Fin S.card, logTimeDamp (z i) ^ M) *
      ⟪osLeftState hOS.toReflectionPositiveData L α_L ⟨mk_pL ε z, h_pL_mem ε hε z⟩,
        osContractionSemigroupTotal hOS hcontr (Complex.exp (z i_cut) - 2 * (ε : ℂ))
          (osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨mk_pR ε z, h_pR_mem ε hε z⟩)⟩)⟫_ℂ
  have h_fb_eps_agree : ∀ (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (z : Fin S.card → ℂ),
      |(z i_cut).im| < Real.pi / 4 →
      2 * ε₁ < (Complex.exp (z i_cut)).re → 2 * ε₂ < (Complex.exp (z i_cut)).re →
      fb_eps ε₁ hε₁ z = fb_eps ε₂ hε₂ z := by
    intro ε₁ ε₂ hε₁ hε₂ z him h1 h2
    let ε := max ε₁ ε₂
    have hε : 0 < ε := lt_of_lt_of_le hε₁ (le_max_left _ _)
    let V : Set ℂ := { w : ℂ | |w.im| < Real.pi / 4 ∧ 2 * ε < (Complex.exp w).re }
    let g₁ : ℂ → ℂ := fun w => fb_eps ε₁ hε₁ (Function.update z i_cut w)
    let g₂ : ℂ → ℂ := fun w => fb_eps ε₂ hε₂ (Function.update z i_cut w)
    have h_diff_g : ∀ (e : ℝ) (he : 0 < e), e ≤ ε →
        DifferentiableOn ℂ (fun w => fb_eps e he (Function.update z i_cut w)) V := by
      intro e he hle w hw
      have h_eq : (fun ζ => fb_eps e he (Function.update z i_cut ζ)) =
          fun ζ => (∏ i ∈ Finset.univ.erase i_cut, logTimeDamp (z i) ^ M) *
            (logTimeDamp ζ ^ M *
              ⟪osLeftState hOS.toReflectionPositiveData L α_L ⟨mk_pL e z, h_pL_mem e he z⟩,
                osContractionSemigroupTotal hOS hcontr (Complex.exp ζ - 2 * (e : ℂ))
                  (osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨mk_pR e z,
                    h_pR_mem e he z⟩)⟩)⟫_ℂ) := by
        ext ζ; dsimp only [fb_eps]
        have hL_sub : (⟨mk_pL e (Function.update z i_cut ζ),
          h_pL_mem e he _⟩ : posOrderedEuclidN L) =
            ⟨mk_pL e z, h_pL_mem e he z⟩ := Subtype.ext (h_upd_pL z e ζ)
        have hR_sub : (⟨mk_pR e (Function.update z i_cut ζ),
          h_pR_mem e he _⟩ : posOrderedEuclidN R) =
            ⟨mk_pR e z, h_pR_mem e he z⟩ := Subtype.ext (h_upd_pR z e ζ)
        rw [hL_sub, hR_sub, Function.update_self]
        have h_p : (∏ i : Fin S.card, logTimeDamp (Function.update z i_cut ζ i) ^ M) =
            logTimeDamp ζ ^ M * ∏ i ∈ Finset.univ.erase i_cut, logTimeDamp (z i) ^ M := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i_cut), Function.update_self]
          exact congrArg (logTimeDamp ζ ^ M * ·)
            (Finset.prod_congr rfl fun i hi => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
        rw [h_p]; ring
      rw [h_eq]
      have h_w_pi : |w.im| < Real.pi / 2 := lt_trans hw.1 (by linarith [Real.pi_pos])
      have h_damp_da : DifferentiableAt ℂ (fun ζ => logTimeDamp ζ ^ M) w :=
        ((differentiableOn_logTimeDamp w h_w_pi).differentiableAt
          ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
            h_w_pi)).pow M
      have h_re : 0 < (Complex.exp w - 2 * (e : ℂ)).re := by
        have hre := hw.2
        simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        linarith
      have h_open_re : IsOpen {z : ℂ | 0 < z.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have h_semi_da : DifferentiableAt ℂ
          (fun ζ => osContractionSemigroupTotal hOS hcontr (Complex.exp ζ - 2 * (e : ℂ))) w :=
        DifferentiableAt.comp
          (g := canonicalOSHolomorphicSemigroupTotal hOS.toReflectionPositiveData
            hOS.os1_translation hcontr hOS.os0_smooth)
          (f := fun ζ : ℂ => Complex.exp ζ - 2 * (e : ℂ)) w
          ((differentiableOn_canonicalOSHolomorphicSemigroupTotal
            hOS.toReflectionPositiveData hOS.os1_translation hcontr
            hOS.os0_smooth (Complex.exp w - 2 * (e : ℂ)) h_re).differentiableAt
            (h_open_re.mem_nhds (x := Complex.exp w - 2 * (e : ℂ)) h_re))
          (Complex.differentiable_exp.differentiableAt.sub (differentiableAt_const _))
      exact ((differentiableAt_const _).mul (h_damp_da.mul
        ((innerSL ℂ _).differentiableAt.comp _
          (h_semi_da.clm_apply (differentiableAt_const _))))).differentiableWithinAt
    have h_eq_V : ∀ w ∈ V, g₁ w = g₂ w := by
      let G₁ : (Fin 1 → ℂ) → ℂ := fun u => g₁ (u 0)
      let G₂ : (Fin 1 → ℂ) → ℂ := fun u => g₂ (u 0)
      have hG1 : DifferentiableOn ℂ G₁
          { u ∈ TubeDomain (osBox (Real.pi / 4)) | 2 * ε < (Complex.exp (u 0)).re } :=
        (h_diff_g ε₁ hε₁ (le_max_left _ _)).comp (differentiable_apply 0).differentiableOn
          fun u hu => ⟨hu.1 0, hu.2⟩
      have hG2 : DifferentiableOn ℂ G₂
          { u ∈ TubeDomain (osBox (Real.pi / 4)) | 2 * ε < (Complex.exp (u 0)).re } :=
        (h_diff_g ε₂ hε₂ (le_max_right _ _)).comp (differentiable_apply 0).differentiableOn
          fun u hu => ⟨hu.1 0, hu.2⟩
      have h_real_G : ∀ x : Fin 1 → ℝ, 2 * ε < Real.exp (x 0) →
          G₁ (fun j => (x j : ℂ)) = G₂ (fun j => (x j : ℂ)) := by
        intro x hx
        dsimp only [G₁, G₂, g₁, g₂, fb_eps]
        congr 1
        let t_u : Fin m → ℝ := mk_t (Function.update z i_cut (x 0 : ℂ))
        have ht_u : ∀ j : Fin m, 0 < t_u j := h_mkt_pos _
        have ht_u_r : t_u r = Real.exp (x 0) := by
          dsimp only [t_u, mk_t]
          rw [osSubstTimes_orderEmbOfFin, Function.update_self, Complex.ofReal_re]
        have h_exp_c : ∀ e : ℝ,
          Complex.exp (Function.update z i_cut (x 0 : ℂ) i_cut) - 2 * (e : ℂ) =
            ((t_u r - 2 * e : ℝ) : ℂ) := fun e => by
          rw [Function.update_self, ← Complex.ofReal_exp, ht_u_r]; push_cast; ring
        rw [h_exp_c ε₁, h_exp_c ε₂]
        rw [inner_osLeftState_osContractionSemigroup_osBasis_eq_schwinger hOS hcontr m r α x_sp
          ht_u hε₁
            (by rw [ht_u_r]; linarith [le_max_left ε₁ ε₂]),
          inner_osLeftState_osContractionSemigroup_osBasis_eq_schwinger hOS hcontr m r α x_sp
            ht_u hε₂
            (by rw [ht_u_r]; linarith [le_max_right ε₁ ε₂])]
      intro w hw
      have h_at := os_cut_open_eqOn_of_real_eq (isOpen_osBox (Real.pi / 4))
        (convex_osBox (Real.pi / 4)) (zero_mem_osBox (by positivity)) (0 : Fin 1)
        (fun y hy => lt_trans (hy 0) (by linarith [Real.pi_pos])) hε hG1 hG2 h_real_G
        (fun _ => w) ⟨fun _ => hw.1, hw.2⟩
      exact h_at
    have hz_V : z i_cut ∈ V :=
      ⟨him, by dsimp [ε]; rw [mul_max_of_nonneg _ _ zero_le_two]; exact max_lt h1 h2⟩
    have h_at := h_eq_V (z i_cut) hz_V
    simpa [g₁, g₂, Function.update_eq_self] using h_at
  let fb : (Fin S.card → ℂ) → ℂ := fun z =>
    if h : 0 < (Complex.exp (z i_cut)).re then
      fb_eps ((Complex.exp (z i_cut)).re / 4) (by positivity) z
    else 0
  have hfb_eq_eps : ∀ (ε : ℝ) (hε : 0 < ε) (z : Fin S.card → ℂ),
      |(z i_cut).im| < Real.pi / 4 → 2 * ε < (Complex.exp (z i_cut)).re →
      fb z = fb_eps ε hε z := by
    intro ε hε z him hre
    have hpos : 0 < (Complex.exp (z i_cut)).re := lt_trans (by positivity) hre
    dsimp only [fb]; rw [dite_eq_left hpos]
    exact h_fb_eps_agree _ ε (by positivity) hε z him (by linarith) hre
  refine ⟨fb, ?_, ?_, ?_, ?_⟩
  · intro z₀ hz₀
    have hpos : 0 < (Complex.exp (z₀ i_cut)).re :=
      (re_pos_iff_exists_exp _).mpr ⟨z₀ i_cut, lt_trans hz₀.1 (by linarith [Real.pi_pos]), rfl⟩
    let ε₀ : ℝ := (Complex.exp (z₀ i_cut)).re / 4
    have hε₀ : 0 < ε₀ := by positivity
    let W : Set (Fin S.card → ℂ) :=
      { z | |(z i_cut).im| < Real.pi / 4 ∧ 2 * ε₀ < (Complex.exp (z i_cut)).re }
    have hW_open : IsOpen W :=
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply i_cut)))
        continuous_const).inter
        (isOpen_lt continuous_const
          (Complex.continuous_re.comp (Complex.continuous_exp.comp (continuous_apply i_cut))))
    have hz₀_W : z₀ ∈ W := ⟨hz₀.1, by dsimp [ε₀]; linarith⟩
    have h_c_inter : ContinuousOn fb (FlatStrip S.card (Real.pi / 4) i_cut ∩ W) := by
      have h_damp : ContinuousOn (fun z : Fin S.card → ℂ =>
          ∏ i : Fin S.card, logTimeDamp (z i) ^ M)
          (FlatStrip S.card (Real.pi / 4) i_cut ∩ W) := by
        refine continuousOn_finsetProd Finset.univ fun i _ => ?_
        refine (differentiableOn_logTimeDamp.continuousOn.comp
          (continuous_apply i).continuousOn fun z hz => ?_).pow M
        change |(z i).im| < Real.pi / 2
        by_cases hi : i = i_cut
        · subst hi; exact lt_trans hz.1.1 (by linarith [Real.pi_pos])
        · rw [hz.1.2 i hi, abs_zero]; positivity
      have h_L_c : ContinuousOn (fun z =>
          osLeftState hOS.toReflectionPositiveData L α_L ⟨mk_pL ε₀ z, h_pL_mem ε₀ hε₀ z⟩)
          (FlatStrip S.card (Real.pi / 4) i_cut ∩ W) :=
        (continuous_osLeftState_of_continuous_points hOS L α_L (mk_pL ε₀)
          (h_pL_cont ε₀) (fun z => h_pL_mem ε₀ hε₀ z)).continuousOn
      have h_R_c : ContinuousOn (fun z =>
          osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨mk_pR ε₀ z, h_pR_mem ε₀ hε₀ z⟩)⟩)
          (FlatStrip S.card (Real.pi / 4) i_cut ∩ W) :=
        (continuous_osBasis_of_continuous_points hOS R α_R (mk_pR ε₀)
          (h_pR_cont ε₀) (fun z => h_pR_mem ε₀ hε₀ z)).continuousOn
      have h_semi_c : ContinuousOn (fun z =>
          osContractionSemigroupTotal hOS hcontr (Complex.exp (z i_cut) - 2 * (ε₀ : ℂ))
            (osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨mk_pR ε₀ z, h_pR_mem ε₀ hε₀ z⟩)⟩))
          (FlatStrip S.card (Real.pi / 4) i_cut ∩ W) := by
        let D := hOS.toReflectionPositiveData
        let htrans : OSTranslationInvariant D.𝒮 := hOS.os1_translation
        let hsmooth : ∀ (n : ℕ) (α : Fin n → ι),
            ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n) := hOS.os0_smooth
        have h_unc := continuousOn_canonicalOSHolomorphicSemigroupTotal_uncurry
          D htrans hcontr hsmooth
        unfold osContractionSemigroupTotal
        refine h_unc.comp
          (f := fun z : Fin S.card → ℂ =>
            (Complex.exp (z i_cut) - 2 * (ε₀ : ℂ),
              osBasis D ⟨R, (α_R, ⟨mk_pR ε₀ z, h_pR_mem ε₀ hε₀ z⟩)⟩))
          (s := FlatStrip S.card (Real.pi / 4) i_cut ∩ W)
          (((Complex.continuous_exp.comp (continuous_apply i_cut)).sub
            continuous_const).continuousOn.prodMk h_R_c) fun z hz => ⟨?_, Set.mem_univ _⟩
        change 0 ≤ (Complex.exp (z i_cut) - 2 * (ε₀ : ℂ)).re
        have hre := hz.2.2
        simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        linarith
      exact (h_damp.mul (h_L_c.inner h_semi_c)).congr fun z hz =>
        hfb_eq_eps ε₀ hε₀ z hz.1.1 hz.2.2
    exact (h_c_inter z₀ ⟨hz₀, hz₀_W⟩).mono_of_mem_nhdsWithin
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hW_open.mem_nhds hz₀_W)))
  · intro x
    have hre : (Complex.exp (x i_cut : ℂ)).re = Real.exp (x i_cut) := by
      rw [← Complex.ofReal_exp, Complex.ofReal_re]
    let ε₀ : ℝ := Real.exp (x i_cut) / 4
    have hε₀ : 0 < ε₀ := by positivity
    rw [hfb_eq_eps ε₀ hε₀ (fun j => (x j : ℂ)) (by simp [Real.pi_pos])
      (by rw [hre]; dsimp [ε₀]; linarith [Real.exp_pos (x i_cut)])]
    dsimp only [fb_eps, f₀]
    congr 1
    let t_x : Fin m → ℝ := osSubstTimes S t (fun i => Real.exp (x i))
    have ht_x : ∀ j : Fin m, 0 < t_x j := osSubstTimes_pos S ht fun i => Real.exp_pos (x i)
    have h_mkt_eq : mk_t (fun j => (x j : ℂ)) = t_x := by
      ext j; simp [mk_t, t_x]
    have h_tx_r : t_x r = Real.exp (x i_cut) := osSubstTimes_orderEmbOfFin S t _ i_cut
    have h_exp_c : Complex.exp (x i_cut : ℂ) - 2 * (ε₀ : ℂ) = ((t_x r - 2 * ε₀ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, h_tx_r]
      push_cast; ring
    have h_pL_eq : (⟨mk_pL ε₀ (fun j => (x j : ℂ)), h_pL_mem ε₀ hε₀ _⟩ : posOrderedEuclidN L) =
        ⟨osBuildPoints (L - 1) (x_sp_L ∘ finCongr (by omega))
          (fun j => t_x ⟨r.val - 1 - j.val, by omega⟩) ε₀ ∘ finCongr (by omega), by
          have hm := osBuildPoints_mem_posOrderedEuclidN (L - 1) (x_sp_L ∘ finCongr (by omega))
            (fun j : Fin (L - 1) => ht_x ⟨r.val - 1 - j.val, by omega⟩) hε₀
          exact ⟨fun i => hm.1 _, fun i hi => hm.2 _ (by dsimp; omega)⟩⟩ := by
      refine Subtype.ext ?_; dsimp only [mk_pL]; rw [h_mkt_eq]
    have h_pR_eq : (⟨mk_pR ε₀ (fun j => (x j : ℂ)), h_pR_mem ε₀ hε₀ _⟩ : posOrderedEuclidN R) =
        ⟨osBuildPoints (R - 1) (x_sp_R ∘ finCongr (by omega))
          (fun j => t_x ⟨r.val + 1 + j.val, by omega⟩) ε₀ ∘ finCongr (by omega), by
          have hm := osBuildPoints_mem_posOrderedEuclidN (R - 1) (x_sp_R ∘ finCongr (by omega))
            (fun j : Fin (R - 1) => ht_x ⟨r.val + 1 + j.val, by omega⟩) hε₀
          exact ⟨fun i => hm.1 (finCongr (by omega) i),
            fun i hi => hm.2 (finCongr (by omega) i) (by dsimp; omega)⟩⟩ := by
      refine Subtype.ext ?_; dsimp only [mk_pR]; rw [h_mkt_eq]
    rw [h_exp_c, h_pL_eq, h_pR_eq]
    exact inner_osLeftState_osContractionSemigroup_osBasis_eq_schwinger hOS hcontr m r α x_sp
      ht_x hε₀
      (by rw [h_tx_r]; dsimp [ε₀]; linarith [Real.exp_pos (x i_cut)])
  · intro z hz
    have hpos : 0 < (Complex.exp (z i_cut)).re :=
      (re_pos_iff_exists_exp _).mpr ⟨z i_cut, lt_trans hz.1 (by linarith [Real.pi_pos]), rfl⟩
    let ε₀ : ℝ := (Complex.exp (z i_cut)).re / 4
    have hε₀ : 0 < ε₀ := by positivity
    rw [hfb_eq_eps ε₀ hε₀ z hz.1 (by dsimp [ε₀]; linarith)]
    dsimp only [fb_eps]
    rw [norm_mul, norm_prod]
    have h_in_le : ‖⟪osLeftState hOS.toReflectionPositiveData L α_L ⟨mk_pL ε₀ z,
      h_pL_mem ε₀ hε₀ z⟩,
        osContractionSemigroupTotal hOS hcontr (Complex.exp (z i_cut) - 2 * (ε₀ : ℂ))
          (osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨mk_pR ε₀ z, h_pR_mem ε₀ hε₀ z⟩)⟩)⟫_ℂ‖ ≤
        ‖osLeftState hOS.toReflectionPositiveData L α_L ⟨mk_pL ε₀ z, h_pL_mem ε₀ hε₀ z⟩‖ *
        ‖osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨mk_pR ε₀ z, h_pR_mem ε₀ hε₀ z⟩)⟩‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (norm_canonicalOSHolomorphicSemigroupTotal_apply_le _ _ _ _ _ _) (norm_nonneg _))
    have h_sqrt_le : ‖osLeftState hOS.toReflectionPositiveData L α_L ⟨mk_pL ε₀ z,
      h_pL_mem ε₀ hε₀ z⟩‖ *
        ‖osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨mk_pR ε₀ z, h_pR_mem ε₀ hε₀ z⟩)⟩‖ ≤
        C_lg * (osStarRowBound Sstr * A_lg * (2 : ℝ) ^ M) ^ (m + 1) *
          (((m + 1).factorial : ℝ) ^ M) * (1 + (2 * ε₀)⁻¹) ^ M *
          (∏ j ∈ Finset.univ.erase r, (1 + (mk_t z j)⁻¹) ^ M) :=
      os_stage0_cut_norm_le hOS hC_ge1 hA_ge1 hlg m r α x_sp (mk_t z) (h_mkt_pos z) hε₀
        (h_pL_mem ε₀ hε₀ z) (h_pR_mem ε₀ hε₀ z)
    have h_erase_split : (∏ j ∈ Finset.univ.erase r, (1 + (mk_t z j)⁻¹) ^ M) =
        (∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) *
          ∏ i ∈ Finset.univ.erase i_cut, (1 + (Real.exp (z i).re)⁻¹) ^ M := by
      have h_u : Finset.univ.erase r = Sᶜ ∪ (S.erase r) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_compl]
        by_cases hmem : j ∈ S
        · simp [hmem]
        · have hne : j ≠ r := fun h => hmem (h ▸ S.orderEmbOfFin_mem rfl i_cut)
          simp [hmem, hne]
      have h_disj : Disjoint Sᶜ (S.erase r) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact Finset.mem_compl.mp h1 (Finset.mem_of_mem_erase h2)
      rw [h_u, Finset.prod_union h_disj]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j hj => ?_
        have h_eq : mk_t z j = t j := osSubstTimes_of_notMem S t _ (Finset.mem_compl.mp hj)
        rw [h_eq]
      · refine Finset.prod_bij (fun (j : Fin m) hj =>
          (S.orderIsoOfFin rfl).symm ⟨j, Finset.mem_of_mem_erase hj⟩) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro heq
          have h_o : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨j,
            Finset.mem_of_mem_erase hj⟩) = j :=
            congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
          rw [heq] at h_o
          exact (Finset.mem_erase.mp hj).1 h_o.symm
        · intro j₁ _ j₂ _ h
          exact congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective h)
        · intro b hb
          refine ⟨S.orderEmbOfFin rfl b, Finset.mem_erase.mpr ⟨?_, S.orderEmbOfFin_mem rfl b⟩,
            (S.orderIsoOfFin rfl).symm_apply_apply b⟩
          intro heq
          exact (Finset.mem_erase.mp hb).1 ((S.orderEmbOfFin rfl).injective heq)
        · intro j hj
          have hmem := Finset.mem_of_mem_erase hj
          dsimp only [mk_t, osSubstTimes]
          rw [dite_eq_left hmem]
    have h_damp_cut : ‖logTimeDamp (z i_cut)‖ * (1 + (2 * ε₀)⁻¹) ≤ 8 := by
      have h_2eps : (2 * ε₀)⁻¹ = 2 * ((Complex.exp (z i_cut)).re)⁻¹ := by
        dsimp [ε₀]; field_simp [hpos.ne']; ring
      rw [h_2eps]
      have h1 := one_add_exp_re_inv_mul_logTimeDamp_le (α := Real.pi / 4)
        (by linarith [Real.pi_pos]) hz.1.le
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four]
        have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
      have hdiv : 2 / Real.cos (Real.pi / 4) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith [norm_nonneg (logTimeDamp (z i_cut))]
    have h_damp_rest : (∏ i ∈ Finset.univ.erase i_cut,
          ‖logTimeDamp (z i) ^ M‖ * (1 + (Real.exp (z i).re)⁻¹) ^ M) ≤
        ((2 : ℝ) ^ M) ^ (m + 1) := by
      have h_each : ∀ i ∈ Finset.univ.erase i_cut,
          ‖logTimeDamp (z i) ^ M‖ * (1 + (Real.exp (z i).re)⁻¹) ^ M ≤ (2 : ℝ) ^ M := by
        intro i hi
        have him0 : (z i).im = 0 := hz.2 i (Finset.ne_of_mem_erase hi)
        have hz_eq : z i = ((z i).re : ℂ) := by apply Complex.ext <;> simp [him0]
        rw [norm_pow, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ M
        have h1 := norm_logTimeDamp_mul_le (w := z i) (by rw [him0, abs_zero]; positivity)
        have hnorm_e : ‖Complex.exp (z i)‖ = Real.exp (z i).re := Complex.norm_exp (z i)
        rw [hnorm_e] at h1
        nlinarith [norm_nonneg (logTimeDamp (z i)), Real.exp_pos (z i).re]
      calc (∏ i ∈ Finset.univ.erase i_cut,
        ‖logTimeDamp (z i) ^ M‖ * (1 + (Real.exp (z i).re)⁻¹) ^ M)
          ≤ ∏ _i ∈ Finset.univ.erase i_cut, (2 : ℝ) ^ M :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) h_each
        _ = ((2 : ℝ) ^ M) ^ (Finset.univ.erase i_cut).card := Finset.prod_const _
        _ ≤ ((2 : ℝ) ^ M) ^ (m + 1) := by
            refine pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) ?_
            have h1 : (Finset.univ.erase i_cut).card ≤ S.card := by
              calc (Finset.univ.erase i_cut).card ≤ (Finset.univ : Finset (Fin S.card)).card :=
                    Finset.card_le_card (Finset.erase_subset _ _)
                _ = S.card := Fintype.card_fin _
            have h2 : S.card ≤ m := by
              calc S.card ≤ (Finset.univ : Finset (Fin m)).card :=
                Finset.card_le_card (Finset.subset_univ _)
                _ = m := Fintype.card_fin _
            omega
    have h_prod_damp_split : (∏ i : Fin S.card, ‖logTimeDamp (z i) ^ M‖) =
        ‖logTimeDamp (z i_cut)‖ ^ M * ∏ i ∈ Finset.univ.erase i_cut, ‖logTimeDamp (z i) ^ M‖ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i_cut), norm_pow]
    rw [h_prod_damp_split]
    calc (‖logTimeDamp (z i_cut)‖ ^ M * ∏ i ∈ Finset.univ.erase i_cut, ‖logTimeDamp (z i) ^ M‖) *
          ‖⟪osLeftState hOS.toReflectionPositiveData L α_L ⟨mk_pL ε₀ z, h_pL_mem ε₀ hε₀ z⟩,
            osContractionSemigroupTotal hOS hcontr (Complex.exp (z i_cut) - 2 * (ε₀ : ℂ))
              (osBasis hOS.toReflectionPositiveData ⟨R, (α_R, ⟨mk_pR ε₀ z,
                h_pR_mem ε₀ hε₀ z⟩)⟩)⟫_ℂ‖
        ≤ (‖logTimeDamp (z i_cut)‖ ^ M * ∏ i ∈ Finset.univ.erase i_cut, ‖logTimeDamp (z i) ^ M‖) *
            (C_lg * (osStarRowBound Sstr * A_lg * (2 : ℝ) ^ M) ^ (m + 1) *
              (((m + 1).factorial : ℝ) ^ M) * (1 + (2 * ε₀)⁻¹) ^ M *
              ((∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) *
                ∏ i ∈ Finset.univ.erase i_cut, (1 + (Real.exp (z i).re)⁻¹) ^ M)) := by
          rw [← h_erase_split]
          exact mul_le_mul_of_nonneg_left (h_in_le.trans h_sqrt_le) (by positivity)
      _ = C_lg * (‖logTimeDamp (z i_cut)‖ * (1 + (2 * ε₀)⁻¹)) ^ M *
            (osStarRowBound Sstr * A_lg * (2 : ℝ) ^ M) ^ (m + 1) *
            (∏ i ∈ Finset.univ.erase i_cut,
              ‖logTimeDamp (z i) ^ M‖ * (1 + (Real.exp (z i).re)⁻¹) ^ M) *
            (((m + 1).factorial : ℝ) ^ M) * (∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) := by
          rw [mul_pow (‖logTimeDamp (z i_cut)‖) (1 + (2 * ε₀)⁻¹) M, Finset.prod_mul_distrib]; ring
      _ ≤ C_lg * (8 : ℝ) ^ M * (osStarRowBound Sstr * A_lg * (2 : ℝ) ^ M) ^ (m + 1) *
            ((2 : ℝ) ^ M) ^ (m + 1) * (((m + 1).factorial : ℝ) ^ M) *
            (∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) := by
          have h_pr_compl_nn : 0 ≤ ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M :=
            Finset.prod_nonneg fun j hj => pow_nonneg (by
              have := ht j (Finset.mem_compl.mp hj); positivity) M
          refine mul_le_mul_of_nonneg_right ?_ h_pr_compl_nn
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hSR := one_le_osStarRowBound Sstr
          refine mul_le_mul ?_ h_damp_rest (Finset.prod_nonneg fun _ _ => by positivity) (by
            positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h_damp_cut M) (by
            positivity)
      _ = B_all := by
          dsimp [B_all, C0, A0]
          have h_mp : (osStarRowBound Sstr * A_lg * (2 : ℝ) ^ M) ^ (m + 1) *
              ((2 : ℝ) ^ M) ^ (m + 1) =
              (osStarRowBound Sstr * A_lg * (4 : ℝ) ^ M) ^ (m + 1) := by
            rw [← mul_pow]
            congr 1
            rw [mul_assoc, ← mul_pow]
            norm_num
          calc C_lg * (8 : ℝ) ^ M * (osStarRowBound Sstr * A_lg * (2 : ℝ) ^ M) ^ (m + 1) *
                ((2 : ℝ) ^ M) ^ (m + 1) * (((m + 1).factorial : ℝ) ^ M) *
                (∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M)
              = C_lg * (8 : ℝ) ^ M *
                  ((osStarRowBound Sstr * A_lg * (2 : ℝ) ^ M) ^ (m + 1) *
                    ((2 : ℝ) ^ M) ^ (m + 1)) *
                  (((m + 1).factorial : ℝ) ^ M) * (∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) := by ring
            _ = C_lg * (8 : ℝ) ^ M * (osStarRowBound Sstr * A_lg * (4 : ℝ) ^ M) ^ (m + 1) *
                  (((m + 1).factorial : ℝ) ^ M) * (∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) := by
                rw [h_mp]
  · intro x w₀ hw₀
    have hw₀' : |w₀.im| < Real.pi / 4 := hw₀
    have hpos : 0 < (Complex.exp w₀).re :=
      (re_pos_iff_exists_exp _).mpr ⟨w₀, lt_trans hw₀' (by linarith [Real.pi_pos]), rfl⟩
    let ε₀ : ℝ := (Complex.exp w₀).re / 4
    have hε₀ : 0 < ε₀ := by positivity
    let V₀ : Set ℂ := { w : ℂ | |w.im| < Real.pi / 4 ∧ 2 * ε₀ < (Complex.exp w).re }
    have hV₀_open : IsOpen V₀ :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp Complex.continuous_exp))
    have hw₀_V₀ : w₀ ∈ V₀ := ⟨hw₀', by dsimp [ε₀]; linarith⟩
    have h_diff_V₀ : DifferentiableOn ℂ
        (fun w => fb (Function.update (fun j => (x j : ℂ)) i_cut w)) V₀ := by
      let D := hOS.toReflectionPositiveData
      let htrans : OSTranslationInvariant D.𝒮 := hOS.os1_translation
      let hsmooth : ∀ (n : ℕ) (α : Fin n → ι),
          ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n) := hOS.os0_smooth
      refine DifferentiableOn.congr (f := fun w =>
          (∏ i ∈ Finset.univ.erase i_cut, logTimeDamp (x i : ℂ) ^ M) *
            (logTimeDamp w ^ M *
              ⟪osLeftState D L α_L
                  ⟨mk_pL ε₀ (fun j => (x j : ℂ)), h_pL_mem ε₀ hε₀ _⟩,
                canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth
                  (Complex.exp w - 2 * (ε₀ : ℂ))
                  (osBasis D
                    ⟨R, (α_R, ⟨mk_pR ε₀ (fun j => (x j : ℂ)), h_pR_mem ε₀ hε₀ _⟩)⟩)⟫_ℂ)) ?_ ?_
      · intro w hw
        have h_w_pi : |w.im| < Real.pi / 2 := lt_trans hw.1 (by linarith [Real.pi_pos])
        have h_damp_da : DifferentiableAt ℂ (fun ζ => logTimeDamp ζ ^ M) w :=
          ((differentiableOn_logTimeDamp w h_w_pi).differentiableAt
            ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
              h_w_pi)).pow M
        have h_re : 0 < (Complex.exp w - 2 * (ε₀ : ℂ)).re := by
          have hre := hw.2
          simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          linarith
        have h_open_re : IsOpen {z : ℂ | 0 < z.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        have h_semi_da : DifferentiableAt ℂ
            (fun ζ => canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth
              (Complex.exp ζ - 2 * (ε₀ : ℂ))) w :=
          DifferentiableAt.comp
            (g := canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth)
            (f := fun ζ : ℂ => Complex.exp ζ - 2 * (ε₀ : ℂ)) w
            ((differentiableOn_canonicalOSHolomorphicSemigroupTotal
              D htrans hcontr hsmooth (Complex.exp w - 2 * (ε₀ : ℂ)) h_re).differentiableAt
              (h_open_re.mem_nhds (x := Complex.exp w - 2 * (ε₀ : ℂ)) h_re))
            (Complex.differentiable_exp.differentiableAt.sub (differentiableAt_const _))
        exact ((differentiableAt_const _).mul (h_damp_da.mul
          ((innerSL ℂ _).differentiableAt.comp _
            (h_semi_da.clm_apply (differentiableAt_const _))))).differentiableWithinAt
      · intro w hw
        rw [hfb_eq_eps ε₀ hε₀ _ (by simpa using hw.1) (by simpa using hw.2)]
        dsimp only [fb_eps, osContractionSemigroupTotal]
        have hL_sub : (⟨mk_pL ε₀ (Function.update (fun j => (x j : ℂ)) i_cut w),
          h_pL_mem ε₀ hε₀ _⟩ :
            posOrderedEuclidN L) = ⟨mk_pL ε₀ (fun j => (x j : ℂ)), h_pL_mem ε₀ hε₀ _⟩ :=
          Subtype.ext (h_upd_pL (fun j => (x j : ℂ)) ε₀ w)
        have hR_sub : (⟨mk_pR ε₀ (Function.update (fun j => (x j : ℂ)) i_cut w),
          h_pR_mem ε₀ hε₀ _⟩ :
            posOrderedEuclidN R) = ⟨mk_pR ε₀ (fun j => (x j : ℂ)), h_pR_mem ε₀ hε₀ _⟩ :=
          Subtype.ext (h_upd_pR (fun j => (x j : ℂ)) ε₀ w)
        rw [hL_sub, hR_sub, Function.update_self]
        have h_p : (∏ i : Fin S.card,
          logTimeDamp (Function.update (fun j => (x j : ℂ)) i_cut w i) ^ M) =
            logTimeDamp w ^ M * ∏ i ∈ Finset.univ.erase i_cut, logTimeDamp (x i : ℂ) ^ M := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i_cut), Function.update_self]
          exact congrArg (logTimeDamp w ^ M * ·)
            (Finset.prod_congr rfl fun i hi => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
        rw [h_p]; ring
    exact (h_diff_V₀.differentiableAt (hV₀_open.mem_nhds hw₀_V₀)).differentiableWithinAt

lemma os_stage0_flat_tube
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hcontr : OSContractionCondition hOS.toReflectionPositiveData)
    {C_lg A_lg : ℝ} {M : ℕ} (hC_ge1 : 1 ≤ C_lg) (hA_ge1 : 1 ≤ A_lg)
    (hlg : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ), x ∈ orderedEuclidN n →
      ‖𝒮 n α x‖ ≤ C_lg * A_lg ^ n * ((n.factorial : ℝ) ^ M) *
        ∏ k : Fin (n - 1), (1 + (x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0)⁻¹) ^ M)
    (k : ℕ) :
    OSDampedSubsetBound hOS M (2 * k + 2) (osThetaSeq (2 * k + 2) 0)
      (C_lg * (8 : ℝ) ^ M) (osStarRowBound Sstr * A_lg * (4 : ℝ) ^ M) := by
  intro m α x_sp S t hS_le ht
  let C0 : ℝ := C_lg * (8 : ℝ) ^ M
  let A0 : ℝ := osStarRowBound Sstr * A_lg * (4 : ℝ) ^ M
  let B_all : ℝ := C0 * A0 ^ (m + 1) * (((m + 1).factorial : ℝ) ^ M) *
    ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M
  have hB_nn : 0 ≤ B_all := by
    have hSR := one_le_osStarRowBound Sstr
    have h_pr : 0 ≤ ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M :=
      Finset.prod_nonneg fun j hj => pow_nonneg (by
        have hpos := ht j (Finset.mem_compl.mp hj); positivity) M
    dsimp [B_all, C0, A0]; positivity
  let f₀ : (Fin S.card → ℝ) → ℂ := fun x =>
    (∏ i : Fin S.card, logTimeDamp (x i : ℂ) ^ M) *
      𝒮 (m + 1) α (osBuildPoints m x_sp (osSubstTimes S t (fun i => Real.exp (x i))) 0)
  have hf₀_cont : Continuous f₀ := by
    have h_damp : Continuous (fun x : Fin S.card →
      ℝ => ∏ i : Fin S.card, logTimeDamp (x i : ℂ) ^ M) :=
      continuous_finsetProd Finset.univ fun i _ =>
        ((differentiableOn_logTimeDamp.continuousOn.comp_continuous
          (Complex.continuous_ofReal.comp (continuous_apply i))) fun x => by
            simp [Real.pi_pos]).pow M
    have h_pts : Continuous (fun x : Fin S.card → ℝ =>
        osBuildPoints m x_sp (osSubstTimes S t (fun i => Real.exp (x i))) 0) := by
      refine continuous_pi fun i => continuous_pi fun μ => ?_
      refine Fin.cases ?_ (fun ν => continuous_const) μ
      simp only [osBuildPoints_zero_coord]
      have h_sum : Continuous (fun x : Fin S.card → ℝ =>
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val),
            osSubstTimes S t (fun k => Real.exp (x k)) j) :=
        continuous_finsetSum _ fun j _ => by
          dsimp only [osSubstTimes]
          split_ifs
          · exact Real.continuous_exp.comp (continuous_apply _)
          · exact continuous_const
      exact continuous_const.add h_sum
    exact h_damp.mul ((hOS.os0_smooth (m + 1) α).continuousOn.comp_continuous h_pts
      fun x => osBuildPoints_mem_orderedEuclidN m x_sp
        (osSubstTimes_pos S ht fun i => Real.exp_pos (x i)) 0)
  have h_one_cut : ∀ (i_cut : Fin S.card),
      ∃ fb : (Fin S.card → ℂ) → ℂ,
        ContinuousOn fb (FlatStrip S.card (Real.pi / 4) i_cut) ∧
        (∀ x : Fin S.card → ℝ, fb (fun j => (x j : ℂ)) = f₀ x) ∧
        (∀ z ∈ FlatStrip S.card (Real.pi / 4) i_cut, ‖fb z‖ ≤ B_all) ∧
        (∀ x : Fin S.card → ℝ,
          DifferentiableOn ℂ (fun w => fb (Function.update (fun j => (x j : ℂ)) i_cut w))
            { w : ℂ | |w.im| < Real.pi / 4 }) :=
    fun i_cut =>
      os_stage0_one_cut hOS hcontr hC_ge1 hA_ge1 hlg m α x_sp S t ht i_cut
  classical
  let f_br : Fin S.card → (Fin S.card → ℂ) → ℂ := fun i_cut => Classical.choose (h_one_cut i_cut)
  have hf_br_spec : ∀ i_cut : Fin S.card,
      ContinuousOn (f_br i_cut) (FlatStrip S.card (Real.pi / 4) i_cut) ∧
      (∀ x : Fin S.card → ℝ, f_br i_cut (fun j => (x j : ℂ)) = f₀ x) ∧
      (∀ z ∈ FlatStrip S.card (Real.pi / 4) i_cut, ‖f_br i_cut z‖ ≤ B_all) ∧
      (∀ x : Fin S.card → ℝ,
        DifferentiableOn ℂ (fun w => f_br i_cut (Function.update (fun j => (x j : ℂ)) i_cut w))
          { w : ℂ | |w.im| < Real.pi / 4 }) :=
    fun i_cut => Classical.choose_spec (h_one_cut i_cut)
  have hf₀_bdd : ∀ x : Fin S.card → ℝ, ‖f₀ x‖ ≤ B_all := by
    intro x
    by_cases h0 : S.card = 0
    · dsimp only [f₀]
      have h_p1 : (∏ i : Fin S.card, logTimeDamp (x i : ℂ) ^ M) = 1 :=
        Finset.prod_eq_one fun i _ => absurd i.isLt (by omega)
      rw [h_p1, one_mul]
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp h0
      have ht_all : ∀ j : Fin m, 0 < t j := fun j => ht j (by simp [hS_empty])
      have h_sub_eq : osSubstTimes S t (fun i => Real.exp (x i)) = t := by
        ext j; exact osSubstTimes_of_notMem S t _ (by simp [hS_empty])
      rw [h_sub_eq]
      have h_bd := hlg (m + 1) α (osBuildPoints m x_sp t 0)
        (osBuildPoints_mem_orderedEuclidN m x_sp ht_all 0)
      have h_diff_eq : (∏ k : Fin m, (1 + (osBuildPoints m x_sp t 0 ⟨k.val + 1, by omega⟩ 0 -
          osBuildPoints m x_sp t 0 ⟨k.val, by omega⟩ 0)⁻¹) ^ M) =
          ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M := by
        have hSc : Sᶜ = Finset.univ := by simp [hS_empty]
        rw [hSc]
        refine Finset.prod_congr rfl fun j _ => by rw [osBuildPoints_time_diff]
      have h_bd' : ‖𝒮 (m + 1) α (osBuildPoints m x_sp t 0)‖ ≤
          C_lg * A_lg ^ (m + 1) * (((m + 1).factorial : ℝ) ^ M) *
            ∏ k : Fin m, (1 + (osBuildPoints m x_sp t 0 ⟨k.val + 1, by omega⟩ 0 -
              osBuildPoints m x_sp t 0 ⟨k.val, by omega⟩ 0)⁻¹) ^ M := h_bd
      rw [h_diff_eq] at h_bd'
      have hSR := one_le_osStarRowBound Sstr
      have hC0_ge : C_lg ≤ C0 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      have hA0_ge : A_lg ≤ A0 := by
        dsimp [A0]
        have h1 : A_lg ≤ osStarRowBound Sstr * A_lg := le_mul_of_one_le_left (by positivity) hSR
        exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
      have h_pr_nn : 0 ≤ ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M :=
        Finset.prod_nonneg fun j _ => pow_nonneg (by have := ht_all j; positivity) M
      exact h_bd'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hC0_ge (pow_le_pow_left₀ (by positivity) hA0_ge (m +
            1)) (by positivity) (by positivity))
          (by positivity)) h_pr_nn)
    · let i0 : Fin S.card := ⟨0, by omega⟩
      rw [← (hf_br_spec i0).2.1 x]
      exact (hf_br_spec i0).2.2.1 _ ⟨by simp [Real.pi_pos], fun j _ => by simp⟩
  obtain ⟨F, hF_holo, hF_bdd, hF_real, _⟩ :=
    malgrange_zerner_flat_tube S.card (α := Real.pi / 4) (M := B_all)
      (by positivity) hB_nn f₀ f_br hf₀_cont hf₀_bdd
      (fun m' x => (hf_br_spec m').2.1 x)
      (fun m' => (hf_br_spec m').1)
      (fun m' z hz => (hf_br_spec m').2.2.1 z hz)
      (fun m' x => (hf_br_spec m').2.2.2 x)
  have h_box_sub : TubeDomain (osBox (osThetaSeq (2 * k + 2) 0)) ⊆
      TubeDomain (Octahedron S.card (Real.pi / 4)) := by
    intro w hw
    change ∑ i : Fin S.card, |(w i).im| < Real.pi / 4
    rw [osThetaSeq_even_zero] at hw
    have h_sum_le : ∑ i : Fin S.card, |(w i).im| ≤
        ∑ _i : Fin S.card, (Real.pi / (4 * (2 * (k : ℝ) + 3))) :=
      Finset.sum_le_sum fun i _ => (hw i).le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_sum_le
    have h_card_lt : (S.card : ℝ) < 2 * (k : ℝ) + 3 := by
      have : S.card ≤ 2 * k + 2 := hS_le
      exact_mod_cast (by omega : S.card < 2 * k + 3)
    have h_strict : (S.card : ℝ) * (Real.pi / (4 * (2 * (k : ℝ) + 3))) < Real.pi / 4 := by
      have hden : 0 < 4 * (2 * (k : ℝ) + 3) := by positivity
      have h1 : (S.card : ℝ) * Real.pi < (2 * (k : ℝ) + 3) * Real.pi :=
        mul_lt_mul_of_pos_right h_card_lt Real.pi_pos
      calc (S.card : ℝ) * (Real.pi / (4 * (2 * (k : ℝ) + 3)))
          = ((S.card : ℝ) * Real.pi) / (4 * (2 * (k : ℝ) + 3)) := by ring
        _ < ((2 * (k : ℝ) + 3) * Real.pi) / (4 * (2 * (k : ℝ) + 3)) :=
            div_lt_div_of_pos_right h1 hden
        _ = Real.pi / 4 := by
            have hne : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
            field_simp [hne]
    exact lt_of_le_of_lt h_sum_le h_strict
  exact ⟨F, hF_holo.mono h_box_sub, hF_real, fun w hw => hF_bdd w (h_box_sub hw)⟩

lemma osThetaSeq_zero_ge (m : ℕ) : Real.pi / (4 * ((m : ℝ) + 1)) ≤ osThetaSeq m 0 := by
  induction m with
  | zero => dsimp [osThetaSeq]; norm_num; linarith [Real.pi_pos]
  | succ m ihm =>
    cases m with
    | zero => dsimp [osThetaSeq]; norm_num; linarith [Real.pi_pos]
    | succ m =>
      dsimp [osThetaSeq]
      split_ifs
      · dsimp [osThetaSeqAvg]; push_cast; ring_nf; exact le_rfl
      · have hd : 4 * ((↑(m + 1) : ℝ) + 1) ≤ 4 * ((↑(m + 2) : ℝ) + 1) := by push_cast; linarith
        exact (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hd).trans ihm

lemma osThetaSeq_mono_p (j q : ℕ) : osThetaSeq j q ≤ osThetaSeq j (q + 1) := by
  induction j generalizing q with
  | zero =>
    dsimp [osThetaSeq]
    have hpow : (2⁻¹ : ℝ) ^ (q + 1) ≤ (2⁻¹ : ℝ) ^ q :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ q)
    nlinarith [Real.pi_pos]
  | succ j ihj =>
    cases j with
    | zero =>
      dsimp [osThetaSeq]
      have hpow : (2⁻¹ : ℝ) ^ (q + 1) ≤ (2⁻¹ : ℝ) ^ q :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ q)
      nlinarith [Real.pi_pos]
    | succ j =>
      dsimp [osThetaSeq]
      split_ifs
      · induction q with
        | zero =>
          dsimp [osThetaSeqAvg]
          have h1 := osThetaSeq_zero_ge (j + 1)
          have hd : 4 * ((↑(j + 1) : ℝ) + 1) ≤ 4 * ((j : ℝ) + 3) := by push_cast; linarith
          have h0 : Real.pi / (4 * ((j : ℝ) + 3)) ≤ osThetaSeq (j + 1) 0 :=
            (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hd).trans h1
          linarith
        | succ q ihq =>
          dsimp [osThetaSeqAvg] at ihq ⊢
          linarith [ihj q, ihq]
      · exact ihj q

lemma osThetaSeq_antitone_k (k p : ℕ) : osThetaSeq (k + 1) p ≤ osThetaSeq k p := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    dsimp [osThetaSeq]
    split_ifs
    · induction p with
      | zero =>
        dsimp [osThetaSeqAvg]
        have h1 := osThetaSeq_zero_ge (k + 1)
        have hd : 4 * ((↑(k + 1) : ℝ) + 1) ≤ 4 * ((k : ℝ) + 3) := by push_cast; linarith
        exact (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hd).trans h1
      | succ p ihp =>
        dsimp [osThetaSeqAvg]
        linarith [ihp, osThetaSeq_mono_p (k + 1) p]
    · exact le_rfl

lemma symm_osCutBox {d : ℕ} (i_cut : Fin d) (θ_L θ_cut θ_R : ℝ) :
    ∀ y ∈ osCutBox i_cut θ_L θ_cut θ_R, -y ∈ osCutBox i_cut θ_L θ_cut θ_R := by
  intro y hy
  refine ⟨fun i hi => by simpa using hy.1 i hi, by simpa using hy.2.1,
    fun i hi => by simpa using hy.2.2 i hi⟩

lemma osBox_subset_osCutBox {d : ℕ} (i_cut : Fin d) (θ : ℝ) :
    osBox θ ⊆ osCutBox i_cut θ θ θ := by
  intro y hy
  exact ⟨fun i _ => hy i, hy i_cut, fun i _ => hy i⟩

lemma osBox_subset_midpoint_osCutBox {d : ℕ} (i_A i_B : Fin d)
    (h_adj : i_A.val + 1 = i_B.val) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    osBox ((θ₁ + θ₂) / 2) ⊆
      MidpointSet (osCutBox i_A θ₁ θ₁ θ₂) (osCutBox i_B θ₂ θ₁ θ₁) := by
  intro y hy
  have hsum : 0 < θ₁ + θ₂ := by linarith
  let c₁ : ℝ := θ₁ / (θ₁ + θ₂)
  let c₂ : ℝ := θ₂ / (θ₁ + θ₂)
  have hc_sum : c₁ + c₂ = 1 := by dsimp [c₁, c₂]; field_simp [hsum.ne']
  let yA : Fin d → ℝ := fun i => if i.val ≤ i_A.val then c₁ * (2 * y i) else c₂ * (2 * y i)
  let yB : Fin d → ℝ := fun i => if i.val ≤ i_A.val then c₂ * (2 * y i) else c₁ * (2 * y i)
  have h_bd1 : ∀ i : Fin d, |c₁ * (2 * y i)| < θ₁ := by
    intro i
    have hyi : |y i| < (θ₁ + θ₂) / 2 := hy i
    rw [abs_mul, abs_of_pos (by dsimp [c₁]; positivity), abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    dsimp [c₁]
    have h2 : 2 * |y i| < θ₁ + θ₂ := by linarith
    calc θ₁ / (θ₁ + θ₂) * (2 * |y i|)
        < θ₁ / (θ₁ + θ₂) * (θ₁ + θ₂) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = θ₁ := div_mul_cancel₀ θ₁ hsum.ne'
  have h_bd2 : ∀ i : Fin d, |c₂ * (2 * y i)| < θ₂ := by
    intro i
    have hyi : |y i| < (θ₁ + θ₂) / 2 := hy i
    rw [abs_mul, abs_of_pos (by dsimp [c₂]; positivity), abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    dsimp [c₂]
    have h2 : 2 * |y i| < θ₁ + θ₂ := by linarith
    calc θ₂ / (θ₁ + θ₂) * (2 * |y i|)
        < θ₂ / (θ₁ + θ₂) * (θ₁ + θ₂) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = θ₂ := div_mul_cancel₀ θ₂ hsum.ne'
  refine ⟨yA, ?_, yB, ?_, ?_⟩
  · refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
    · dsimp [yA]; rw [ite_eq_left (le_of_lt hi)]; exact h_bd1 i
    · dsimp [yA]; rw [ite_eq_left le_rfl]; exact h_bd1 i_A
    · dsimp [yA]; rw [ite_eq_right (not_le.mpr hi)]; exact h_bd2 i
  · refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
    · dsimp [yB]; rw [ite_eq_left (by omega)]; exact h_bd2 i
    · dsimp [yB]; rw [ite_eq_right (by omega)]; exact h_bd1 i_B
    · dsimp [yB]; rw [ite_eq_right (by omega)]; exact h_bd1 i
  · ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, yA, yB]
    split_ifs
    · dsimp [c₁, c₂]; field_simp [hsum.ne']
    · dsimp [c₁, c₂]; field_simp [hsum.ne']; ring

lemma os_cut_step_of_hyps
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hcontr : OSContractionCondition hOS.toReflectionPositiveData)
    {M k_L k_R : ℕ} {θ_L θ_cut θ_R K_L K_R B_L B_R : ℝ}
    (hθL0 : 0 < θ_L) (hθC0 : 0 < θ_cut) (hθCpi : θ_cut < Real.pi / 2) (hθR0 : 0 < θ_R)
    (hKL_nn : 0 ≤ K_L) (hKR_nn : 0 ≤ K_R) (hBL_ge1 : 1 ≤ B_L) (hBR_ge1 : 1 ≤ B_R)
    (hhyp_L : OSDampedSubsetBound hOS M k_L θ_L K_L B_L)
    (hhyp_R : OSDampedSubsetBound hOS M k_R θ_R K_R B_R)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
    (S : Finset (Fin m)) (t : Fin m → ℝ) (ht : ∀ j ∉ S, 0 < t j)
    (i_cut : Fin S.card)
    (hL_card : 2 * i_cut.val ≤ k_L)
    (hR_card : 2 * (S.card - 1 - i_cut.val) ≤ k_R) :
    ∃ F : (Fin S.card → ℂ) → ℂ,
      DifferentiableOn ℂ F (TubeDomain (osCutBox i_cut θ_L θ_cut θ_R)) ∧
      (∀ x : Fin S.card → ℝ,
        F (fun i => (x i : ℂ)) =
          (∏ i : Fin S.card, logTimeDamp (x i : ℂ) ^ M) *
            𝒮 (m + 1) α
              (osBuildPoints m x_sp (osSubstTimes S t (fun i => Real.exp (x i))) 0)) ∧
      (∀ w ∈ TubeDomain (osCutBox i_cut θ_L θ_cut θ_R),
        ‖F w‖ ≤
          (Real.sqrt (K_L * K_R) * (4 / Real.cos θ_cut) ^ M) *
            (osStarRowBound Sstr * max B_L B_R * (2 : ℝ) ^ M) ^ (m + 1) *
            (((m + 1).factorial : ℝ) ^ M) *
            ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) := by
  let r : Fin m := S.orderEmbOfFin rfl i_cut
  let L : ℕ := r.val + 1
  let R : ℕ := m - r.val
  have hLR : L + R = m + 1 := by dsimp [L, R]; omega
  obtain ⟨K_L_ker, hKL_holo, hKL_bdd, hKL_real⟩ :=
    os_doubled_left_kernel_of_hyp hOS hKL_nn (by linarith) hhyp_L m α x_sp S t ht i_cut hL_card
  obtain ⟨K_R_ker, hKR_holo, hKR_bdd, hKR_real⟩ :=
    os_doubled_right_kernel_of_hyp hOS hKR_nn (by linarith) hhyp_R m α x_sp S t ht i_cut hR_card
  let B_L_val : ℝ := (osStarRowBound Sstr) ^ L * K_L * B_L ^ (2 * L) *
    (((2 * L).factorial : ℝ) ^ M) *
    (∏ j ∈ Sᶜ.filter (fun j : Fin m => j.val < r.val), (1 + (t j)⁻¹) ^ M) ^ 2
  let B_R_val : ℝ := (osStarRowBound Sstr) ^ R * K_R * B_R ^ (2 * R) *
    (((2 * R).factorial : ℝ) ^ M) *
    (∏ j ∈ Sᶜ.filter (fun j : Fin m => r.val < j.val), (1 + (t j)⁻¹) ^ M) ^ 2
  have hSR_ge1 := one_le_osStarRowBound Sstr
  have hBL_val_nn : 0 ≤ B_L_val := by
    have h_pr : 0 ≤ (∏ j ∈ Sᶜ.filter (fun j : Fin m => j.val < r.val),
        (1 + (t j)⁻¹) ^ M) ^ 2 := sq_nonneg _
    dsimp [B_L_val]; positivity
  have hBR_val_nn : 0 ≤ B_R_val := by
    have h_pr : 0 ≤ (∏ j ∈ Sᶜ.filter (fun j : Fin m => r.val < j.val),
        (1 + (t j)⁻¹) ^ M) ^ 2 := sq_nonneg _
    dsimp [B_R_val]; positivity
  obtain ⟨F, hF_holo, hF_real, hF_bdd⟩ :=
    os_cut_holomorphic_extension hOS hcontr M m α x_sp S t ht i_cut
      hθL0 hθC0 hθCpi hθR0 hBL_val_nn hBR_val_nn
      K_L_ker K_R_ker hKL_holo hKR_holo hKL_bdd hKR_bdd hKL_real hKR_real
  refine ⟨F, hF_holo, hF_real, fun w hw => ?_⟩
  have h_prod_compl : (∏ j ∈ Sᶜ.filter (fun j : Fin m => j.val < r.val), (1 + (t j)⁻¹) ^ M) *
      (∏ j ∈ Sᶜ.filter (fun j : Fin m => r.val < j.val), (1 + (t j)⁻¹) ^ M) =
      ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M := by
    have hr_mem : r ∈ S := S.orderEmbOfFin_mem rfl i_cut
    have h_u : Sᶜ = Sᶜ.filter (fun j : Fin m => j.val < r.val) ∪
        Sᶜ.filter (fun j : Fin m => r.val < j.val) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl]
      constructor
      · intro hj
        have hne : j.val ≠ r.val := fun heq => hj (by have hjr : j = r := Fin.ext heq; rwa [hjr])
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hj, hlt⟩
        · exact Or.inr ⟨hj, hgt⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have h_disj : Disjoint (Sᶜ.filter (fun j : Fin m => j.val < r.val))
        (Sᶜ.filter (fun j : Fin m => r.val < j.val)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
    rw [← Finset.prod_union h_disj, ← h_u]
  have h_fact := two_mul_factorial_mul_le L R
  rw [hLR] at h_fact
  have h_factM : (((2 * L).factorial : ℝ) ^ M) * (((2 * R).factorial : ℝ) ^ M) ≤
      ((2 : ℝ) ^ M) ^ (2 * (m + 1)) * ((((m + 1).factorial : ℝ) ^ M) ^ 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) h_fact M
    rw [mul_pow, mul_pow] at h1
    calc ((2 * L).factorial : ℝ) ^ M * ((2 * R).factorial : ℝ) ^ M
        ≤ ((4 : ℝ) ^ (m + 1)) ^ M * (((m + 1).factorial : ℝ) ^ 2) ^ M := h1
      _ = ((2 : ℝ) ^ M) ^ (2 * (m + 1)) * (((m + 1).factorial : ℝ) ^ M) ^ 2 := by
          have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          rw [h4, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          exact congrArg₂ (· * ·) (congrArg _ (by ring)) (congrArg _ (by ring))
  let B_max : ℝ := max B_L B_R
  have hBmax_ge1 : 1 ≤ B_max := le_trans hBL_ge1 (le_max_left _ _)
  have h_B_pow : B_L ^ (2 * L) * B_R ^ (2 * R) ≤ B_max ^ (2 * (m + 1)) := by
    have h1 : B_L ^ (2 * L) ≤ B_max ^ (2 * L) :=
      pow_le_pow_left₀ (by linarith) (le_max_left _ _) _
    have h2 : B_R ^ (2 * R) ≤ B_max ^ (2 * R) :=
      pow_le_pow_left₀ (by linarith) (le_max_right _ _) _
    have h_exp : 2 * L + 2 * R = 2 * (m + 1) := by omega
    calc B_L ^ (2 * L) * B_R ^ (2 * R)
        ≤ B_max ^ (2 * L) * B_max ^ (2 * R) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = B_max ^ (2 * (m + 1)) := by rw [← pow_add, h_exp]
  have h_SR_sq : (osStarRowBound Sstr) ^ (m + 1) ≤ ((osStarRowBound Sstr) ^ (m + 1)) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hSR_ge1)
  have h_prod_le : B_L_val * B_R_val ≤
      (Real.sqrt (K_L * K_R) * (osStarRowBound Sstr * B_max * (2 : ℝ) ^ M) ^ (m + 1) *
        (((m + 1).factorial : ℝ) ^ M) * ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) ^ 2 := by
    have h_rw : B_L_val * B_R_val =
        (K_L * K_R) * (osStarRowBound Sstr) ^ (m + 1) * (B_L ^ (2 * L) * B_R ^ (2 * R)) *
          (((2 * L).factorial : ℝ) ^ M * ((2 * R).factorial : ℝ) ^ M) *
          (∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) ^ 2 := by
      dsimp only [B_L_val, B_R_val]
      rw [← h_prod_compl, mul_pow, ← hLR, pow_add (osStarRowBound Sstr) L R]
      ring
    rw [h_rw]
    calc (K_L * K_R) * (osStarRowBound Sstr) ^ (m + 1) * (B_L ^ (2 * L) * B_R ^ (2 * R)) *
            (((2 * L).factorial : ℝ) ^ M * ((2 * R).factorial : ℝ) ^ M) *
            (∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) ^ 2
        ≤ (K_L * K_R) * ((osStarRowBound Sstr) ^ (m + 1)) ^ 2 * B_max ^ (2 * (m + 1)) *
            (((2 : ℝ) ^ M) ^ (2 * (m + 1)) * (((m + 1).factorial : ℝ) ^ M) ^ 2) *
            (∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          refine mul_le_mul ?_ h_factM (by positivity) (by positivity)
          refine mul_le_mul ?_ h_B_pow (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left h_SR_sq (mul_nonneg hKL_nn hKR_nn)
      _ = (Real.sqrt (K_L * K_R) * (osStarRowBound Sstr * B_max * (2 : ℝ) ^ M) ^ (m + 1) *
            (((m + 1).factorial : ℝ) ^ M) * ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hKL_nn hKR_nn),
            mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul B_max, ← pow_mul ((2 : ℝ) ^ M),
            mul_comm (m + 1) 2]
          ring
  have h_sqrt_le : Real.sqrt (B_L_val * B_R_val) ≤
      Real.sqrt (K_L * K_R) * (osStarRowBound Sstr * B_max * (2 : ℝ) ^ M) ^ (m + 1) *
        (((m + 1).factorial : ℝ) ^ M) * ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M := by
    have h_pr_nn : 0 ≤ ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M :=
      Finset.prod_nonneg fun j hj => pow_nonneg (by
        have hpos := ht j (Finset.mem_compl.mp hj); positivity) M
    calc Real.sqrt (B_L_val * B_R_val)
        ≤ Real.sqrt ((Real.sqrt (K_L * K_R) *
            (osStarRowBound Sstr * B_max * (2 : ℝ) ^ M) ^ (m + 1) *
            (((m + 1).factorial : ℝ) ^ M) * ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) ^ 2) :=
          Real.sqrt_le_sqrt h_prod_le
      _ = Real.sqrt (K_L * K_R) * (osStarRowBound Sstr * B_max * (2 : ℝ) ^ M) ^ (m + 1) *
            (((m + 1).factorial : ℝ) ^ M) * ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M :=
          Real.sqrt_sq (by positivity)
  have h_cos_pos : 0 < Real.cos θ_cut :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hθCpi⟩
  have h_pow_nn : 0 ≤ (4 / Real.cos θ_cut) ^ M := by positivity
  calc ‖F w‖
      ≤ Real.sqrt (B_L_val * B_R_val) * (4 / Real.cos θ_cut) ^ M := hF_bdd w hw
    _ ≤ (Real.sqrt (K_L * K_R) * (osStarRowBound Sstr * B_max * (2 : ℝ) ^ M) ^ (m + 1) *
          (((m + 1).factorial : ℝ) ^ M) * ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M) *
          (4 / Real.cos θ_cut) ^ M :=
        mul_le_mul_of_nonneg_right h_sqrt_le h_pow_nn
    _ = (Real.sqrt (K_L * K_R) * (4 / Real.cos θ_cut) ^ M) *
          (osStarRowBound Sstr * B_max * (2 : ℝ) ^ M) ^ (m + 1) *
          (((m + 1).factorial : ℝ) ^ M) * ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M := by ring

def OSDampedSubsetHyp
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮) (M k : ℕ) : Prop :=
  ∃ (C_k A_k E_k : ℝ) (D_k : ℕ),
    1 ≤ C_k ∧ 1 ≤ A_k ∧ 1 ≤ E_k ∧
    ∀ p : ℕ,
      OSDampedSubsetBound hOS M k (osThetaSeq k p)
        (C_k * (2 : ℝ) ^ (D_k * p)) (A_k * E_k ^ p)

lemma osDampedSubsetBound_mono
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    {hOS : OSAxioms Rrep Sstr η 𝒮} {M k₁ k₂ : ℕ} {θ₁ θ₂ K₁ K₂ B₁ B₂ : ℝ}
    (hk : k₂ ≤ k₁) (hθ : θ₂ ≤ θ₁) (hK : K₁ ≤ K₂) (hB : B₁ ≤ B₂)
    (hK1 : 0 ≤ K₁) (hB1 : 0 ≤ B₁)
    (hhyp : OSDampedSubsetBound hOS M k₁ θ₁ K₁ B₁) :
    OSDampedSubsetBound hOS M k₂ θ₂ K₂ B₂ := by
  intro m α x_sp S t hS ht
  obtain ⟨F, hF_holo, hF_real, hF_bdd⟩ := hhyp m α x_sp S t (le_trans hS hk) ht
  have hsub : TubeDomain (osBox (d := S.card) θ₂) ⊆ TubeDomain (osBox (d := S.card) θ₁) :=
    fun w hw i => lt_of_lt_of_le (hw i) hθ
  refine ⟨F, hF_holo.mono hsub, hF_real, fun w hw => ?_⟩
  have h_pr_nn : 0 ≤ ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M :=
    Finset.prod_nonneg fun j hj => pow_nonneg (by
      have hpos := ht j (Finset.mem_compl.mp hj); positivity) M
  calc ‖F w‖
      ≤ K₁ * B₁ ^ (m + 1) * (((m + 1).factorial : ℝ) ^ M) *
          ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M := hF_bdd w (hsub hw)
    _ ≤ K₂ * B₂ ^ (m + 1) * (((m + 1).factorial : ℝ) ^ M) *
          ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M := by
        refine mul_le_mul_of_nonneg_right ?_ h_pr_nn
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hK (pow_le_pow_left₀ hB1 hB _) (by positivity) (by linarith)

lemma osDampedSubsetH_base
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    {C_lg A_lg : ℝ} {M : ℕ} (hC_ge1 : 1 ≤ C_lg) (hA_ge1 : 1 ≤ A_lg)
    (hlg : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ), x ∈ orderedEuclidN n →
      ‖𝒮 n α x‖ ≤ C_lg * A_lg ^ n * ((n.factorial : ℝ) ^ M) *
        ∏ k : Fin (n - 1),
          (1 + (x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0)⁻¹) ^ M) :
    OSDampedSubsetHyp hOS M 0 := by
  refine ⟨C_lg, A_lg, 1, 0, hC_ge1, hA_ge1, le_rfl, fun p m α x_sp S t hS ht => ?_⟩
  have hS_empty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
  let c0 : ℂ := 𝒮 (m + 1) α (osBuildPoints m x_sp t 0)
  refine ⟨fun _ => c0, differentiableOn_const c0, fun x => ?_, fun w _ => ?_⟩
  · have h_prod_one : (∏ i : Fin S.card, logTimeDamp (x i : ℂ) ^ M) = 1 := by
      have hcard : S.card = 0 := Nat.eq_zero_of_le_zero hS
      rw [Finset.prod_eq_one]; intro i _; exact (Fin.elim0 (hcard ▸ i))
    have h_subst : osSubstTimes S t (fun i => Real.exp (x i)) = t := by
      ext j; dsimp [osSubstTimes]; rw [dite_eq_right (by rw [hS_empty]; simp)]
    rw [h_prod_one, one_mul, h_subst]
  · have ht_all : ∀ j : Fin m, 0 < t j := fun j => ht j (by rw [hS_empty]; simp)
    have h_ord := osBuildPoints_mem_orderedEuclidN m x_sp ht_all 0
    have h_bd := hlg (m + 1) α (osBuildPoints m x_sp t 0) h_ord
    have h_prod_eq : (∏ k : Fin (m + 1 - 1),
        (1 + (osBuildPoints m x_sp t 0 ⟨k.val + 1, by omega⟩ 0 -
          osBuildPoints m x_sp t 0 ⟨k.val, by omega⟩ 0)⁻¹) ^ M) =
        ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M := by
      have hSc : Sᶜ = Finset.univ := by rw [hS_empty]; simp
      rw [hSc]
      refine Finset.prod_bij (fun (k : Fin (m + 1 - 1)) _ => (⟨k.val, by omega⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩)
        fun k _ => ?_
      have hd := osBuildPoints_time_diff m x_sp t 0 ⟨k.val, by omega⟩
      dsimp only at hd
      rw [hd]
    rw [h_prod_eq] at h_bd
    simpa [c0] using h_bd

lemma osDampedSubsetH_odd_step
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hcontr : OSContractionCondition hOS.toReflectionPositiveData)
    {M k : ℕ} (ih : OSDampedSubsetHyp hOS M (2 * k)) :
    OSDampedSubsetHyp hOS M (2 * k + 1) := by
  rcases ih with ⟨C_k, A_k, E_k, D_k, hCk, hAk, hEk, h_bd⟩
  have hSR := one_le_osStarRowBound Sstr
  let C_odd : ℝ := C_k * (8 : ℝ) ^ M
  let A_odd : ℝ := osStarRowBound Sstr * A_k * (2 : ℝ) ^ M
  let D_odd : ℕ := D_k + M
  have hCodd : 1 ≤ C_odd := by
    dsimp [C_odd]; exact one_le_mul_of_one_le_of_one_le hCk (one_le_pow₀ (by norm_num))
  have hAodd : 1 ≤ A_odd := by
    dsimp [A_odd]
    have h1 : 1 ≤ osStarRowBound Sstr * A_k := one_le_mul_of_one_le_of_one_le hSR hAk
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by norm_num))
  refine ⟨C_odd, A_odd, E_k, D_odd, hCodd, hAodd, hEk, fun p m α x_sp S t hS ht => ?_⟩
  rw [osThetaSeq_odd k p]
  by_cases hle : S.card ≤ 2 * k
  · have h_mon := osDampedSubsetBound_mono (k₁ := 2 * k) (k₂ := 2 * k) le_rfl le_rfl
      (K₂ := C_odd * (2 : ℝ) ^ (D_odd * p)) (B₂ := A_odd * E_k ^ p)
      (by
        dsimp [C_odd, D_odd]
        have h1 : C_k ≤ C_k * (8 : ℝ) ^ M :=
          le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
        have h2 : (2 : ℝ) ^ (D_k * p) ≤ (2 : ℝ) ^ ((D_k + M) * p) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right p (Nat.le_add_right D_k M))
        exact mul_le_mul h1 h2 (by positivity) (by positivity))
      (by
        dsimp [A_odd]
        have h1 : A_k ≤ osStarRowBound Sstr * A_k * (2 : ℝ) ^ M := by
          have h1a : A_k ≤ osStarRowBound Sstr * A_k := le_mul_of_one_le_left (by linarith) hSR
          exact h1a.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
        exact mul_le_mul_of_nonneg_right h1 (by positivity))
      (by positivity) (by positivity) (h_bd p)
    exact h_mon m α x_sp S t hle ht
  · have hcard : S.card = 2 * k + 1 := by omega
    let i_cut : Fin S.card := ⟨k, by omega⟩
    let θ := osThetaSeq (2 * k) p
    have hθ_pos : 0 < θ := osThetaSeq_pos (2 * k) p
    have hθ_lt : θ < Real.pi / 2 := osThetaSeq_lt_pi_div_two (2 * k) p
    have hK_nn : 0 ≤ C_k * (2 : ℝ) ^ (D_k * p) := by positivity
    have hB_ge1 : 1 ≤ A_k * E_k ^ p := one_le_mul_of_one_le_of_one_le hAk (one_le_pow₀ hEk)
    obtain ⟨F, hF_holo, hF_real, hF_bdd⟩ :=
      os_cut_step_of_hyps hOS hcontr hθ_pos hθ_pos hθ_lt hθ_pos hK_nn hK_nn hB_ge1 hB_ge1
        (h_bd p) (h_bd p) m α x_sp S t ht i_cut (by dsimp [i_cut]; omega)
        (by dsimp [i_cut]; omega)
    have hsub : TubeDomain (osBox θ) ⊆ TubeDomain (osCutBox i_cut θ θ θ) :=
      fun w hw => osBox_subset_osCutBox i_cut θ hw
    refine ⟨F, hF_holo.mono hsub, hF_real, fun w hw => ?_⟩
    have h_cos := osThetaSeq_cos_ge (2 * k) p
    have h_cos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
    have h_div_le : 4 / Real.cos θ ≤ 8 * (2 : ℝ) ^ p := by
      have h1 : 4 / Real.cos θ ≤ 4 / ((2⁻¹ : ℝ) ^ (p + 1)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h_cos
      have h2 : (4 : ℝ) / ((2⁻¹ : ℝ) ^ (p + 1)) = 8 * (2 : ℝ) ^ p := by
        rw [inv_pow, div_inv_eq_mul, pow_succ]; ring
      linarith
    have h_pow_le : (4 / Real.cos θ) ^ M ≤ (8 : ℝ) ^ M * (2 : ℝ) ^ (M * p) := by
      have h1 := pow_le_pow_left₀ (by positivity) h_div_le M
      rw [mul_pow, ← pow_mul, mul_comm p M] at h1
      exact h1
    have h_K_le : Real.sqrt ((C_k * (2 : ℝ) ^ (D_k * p)) * (C_k * (2 : ℝ) ^ (D_k * p))) *
        (4 / Real.cos θ) ^ M ≤ C_odd * (2 : ℝ) ^ (D_odd * p) := by
      rw [Real.sqrt_mul_self hK_nn]
      calc (C_k * (2 : ℝ) ^ (D_k * p)) * (4 / Real.cos θ) ^ M
          ≤ (C_k * (2 : ℝ) ^ (D_k * p)) * ((8 : ℝ) ^ M * (2 : ℝ) ^ (M * p)) :=
            mul_le_mul_of_nonneg_left h_pow_le hK_nn
        _ = C_odd * (2 : ℝ) ^ (D_odd * p) := by
            dsimp [C_odd, D_odd]; rw [add_mul, pow_add]; ring
    have h_B_eq : osStarRowBound Sstr * max (A_k * E_k ^ p) (A_k * E_k ^ p) * (2 : ℝ) ^ M =
        A_odd * E_k ^ p := by
      rw [max_self]; dsimp [A_odd]; ring
    have h_pr_nn : 0 ≤ ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M :=
      Finset.prod_nonneg fun j hj => pow_nonneg (by
        have hpos := ht j (Finset.mem_compl.mp hj); positivity) M
    calc ‖F w‖
        ≤ (Real.sqrt ((C_k * (2 : ℝ) ^ (D_k * p)) * (C_k * (2 : ℝ) ^ (D_k * p))) *
            (4 / Real.cos θ) ^ M) *
            (osStarRowBound Sstr * max (A_k * E_k ^ p) (A_k * E_k ^ p) * (2 : ℝ) ^ M) ^ (m + 1) *
            (((m + 1).factorial : ℝ) ^ M) * ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M := hF_bdd w (hsub hw)
      _ ≤ (C_odd * (2 : ℝ) ^ (D_odd * p)) * (A_odd * E_k ^ p) ^ (m + 1) *
            (((m + 1).factorial : ℝ) ^ M) * ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M := by
          rw [h_B_eq]
          refine mul_le_mul_of_nonneg_right ?_ h_pr_nn
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right h_K_le (by positivity)

lemma osDampedSubsetH_even_step
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hcontr : OSContractionCondition hOS.toReflectionPositiveData)
    {C_lg A_lg : ℝ} {M : ℕ} (hC_ge1 : 1 ≤ C_lg) (hA_ge1 : 1 ≤ A_lg)
    (hlg : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ), x ∈ orderedEuclidN n →
      ‖𝒮 n α x‖ ≤ C_lg * A_lg ^ n * ((n.factorial : ℝ) ^ M) *
        ∏ k : Fin (n - 1),
          (1 + (x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0)⁻¹) ^ M)
    {k : ℕ} (ih : OSDampedSubsetHyp hOS M (2 * k + 1)) :
    OSDampedSubsetHyp hOS M (2 * k + 2) := by
  rcases ih with ⟨C_o, A_o, E_o, D_o, hCo, hAo, hEo, h_odd⟩
  have hSR := one_le_osStarRowBound Sstr
  let C_init : ℝ := C_lg * (8 : ℝ) ^ M
  let A_init : ℝ := osStarRowBound Sstr * A_lg * (4 : ℝ) ^ M
  let C_e : ℝ := max C_init (C_o * ((8 : ℝ) ^ M) ^ 2)
  let A_e : ℝ := max A_init A_o
  let E_e : ℝ := E_o * osStarRowBound Sstr * (2 : ℝ) ^ M
  let D_e : ℕ := D_o + 2 * M
  have hCinit_ge1 : 1 ≤ C_init :=
    one_le_mul_of_one_le_of_one_le hC_ge1 (one_le_pow₀ (by norm_num))
  have hAinit_ge1 : 1 ≤ A_init :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hSR hA_ge1) (one_le_pow₀ (by norm_num))
  have hCe : 1 ≤ C_e := le_trans hCinit_ge1 (le_max_left _ _)
  have hAe : 1 ≤ A_e := le_trans hAinit_ge1 (le_max_left _ _)
  have hEe : 1 ≤ E_e :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hEo hSR) (one_le_pow₀ (by norm_num))
  have hCo_le_Ce : C_o ≤ C_e := by
    have h1 : C_o ≤ C_o * ((8 : ℝ) ^ M) ^ 2 :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    exact h1.trans (le_max_right _ _)
  have hAo_le_Ae : A_o ≤ A_e := le_max_right _ _
  have hEo_le_Ee : E_o ≤ E_e := by
    dsimp [E_e]
    have h1 : E_o ≤ E_o * osStarRowBound Sstr := le_mul_of_one_le_right (by linarith) hSR
    exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  refine ⟨C_e, A_e, E_e, D_e, hCe, hAe, hEe, ?_⟩
  intro p
  induction p with
  | zero =>
    have h0 := os_stage0_flat_tube hOS hcontr hC_ge1 hA_ge1 hlg k
    have h_mon := osDampedSubsetBound_mono (k₁ := 2 * k + 2) (k₂ := 2 * k + 2) le_rfl le_rfl
      (K₂ := C_e * (2 : ℝ) ^ (D_e * 0)) (B₂ := A_e * E_e ^ 0)
      (by simp only [mul_zero, pow_zero, mul_one]; exact le_max_left _ _)
      (by simp only [pow_zero, mul_one]; exact le_max_left _ _)
      (by positivity) (by positivity) h0
    exact h_mon
  | succ p ihp =>
    intro m α x_sp S t hS ht
    by_cases hle : S.card ≤ 2 * k + 1
    · have h_mon := osDampedSubsetBound_mono (k₁ := 2 * k + 1) (k₂ := 2 * k + 1) le_rfl
        (osThetaSeq_antitone_k (2 * k + 1) (p + 1))
        (K₂ := C_e * (2 : ℝ) ^ (D_e * (p + 1))) (B₂ := A_e * E_e ^ (p + 1))
        (mul_le_mul hCo_le_Ce
          (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right (p + 1) (Nat.le_add_right D_o _)))
          (by positivity) (by linarith))
        (mul_le_mul hAo_le_Ae (pow_le_pow_left₀ (by linarith) hEo_le_Ee _)
          (by positivity) (by linarith))
        (by positivity) (by positivity) (h_odd (p + 1))
      exact h_mon m α x_sp S t hle ht
    · have hcard : S.card = 2 * k + 2 := by omega
      let i_A : Fin S.card := ⟨k, by omega⟩
      let i_B : Fin S.card := ⟨k + 1, by omega⟩
      let θ₁ := osThetaSeq (2 * k + 1) p
      let θ₂ := osThetaSeq (2 * k + 2) p
      have hθ₁_pos : 0 < θ₁ := osThetaSeq_pos (2 * k + 1) p
      have hθ₁_lt : θ₁ < Real.pi / 2 := osThetaSeq_lt_pi_div_two (2 * k + 1) p
      have hθ₂_pos : 0 < θ₂ := osThetaSeq_pos (2 * k + 2) p
      let Ko : ℝ := C_o * (2 : ℝ) ^ (D_o * p)
      let Ke : ℝ := C_e * (2 : ℝ) ^ (D_e * p)
      let Bo : ℝ := A_o * E_o ^ p
      let Be : ℝ := A_e * E_e ^ p
      have hKo_nn : 0 ≤ Ko := by dsimp [Ko]; positivity
      have hKe_nn : 0 ≤ Ke := by dsimp [Ke]; positivity
      have hBo_ge1 : 1 ≤ Bo := one_le_mul_of_one_le_of_one_le hAo (one_le_pow₀ hEo)
      have hBe_ge1 : 1 ≤ Be := one_le_mul_of_one_le_of_one_le hAe (one_le_pow₀ hEe)
      obtain ⟨F_A, hFA_holo, hFA_real, hFA_bdd⟩ :=
        os_cut_step_of_hyps hOS hcontr hθ₁_pos hθ₁_pos hθ₁_lt hθ₂_pos
          hKo_nn hKe_nn hBo_ge1 hBe_ge1 (h_odd p) ihp m α x_sp S t ht i_A
          (by dsimp [i_A]; omega) (by dsimp [i_A]; omega)
      obtain ⟨F_B, hFB_holo, hFB_real, hFB_bdd⟩ :=
        os_cut_step_of_hyps hOS hcontr hθ₂_pos hθ₁_pos hθ₁_lt hθ₁_pos
          hKe_nn hKo_nn hBe_ge1 hBo_ge1 ihp (h_odd p) m α x_sp S t ht i_B
          (by dsimp [i_B]; omega) (by dsimp [i_B]; omega)
      let M_bd : ℝ := C_e * (2 : ℝ) ^ (D_e * (p + 1)) * (A_e * E_e ^ (p + 1)) ^ (m + 1) *
        (((m + 1).factorial : ℝ) ^ M) * ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M
      have h_pr_nn : 0 ≤ ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M :=
        Finset.prod_nonneg fun j hj => pow_nonneg (by
          have hpos := ht j (Finset.mem_compl.mp hj); positivity) M
      have hM_nn : 0 ≤ M_bd := by dsimp [M_bd]; positivity
      have h_cos := osThetaSeq_cos_ge (2 * k + 1) p
      have h_cos_pos : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁_lt⟩
      have h_div_le : 4 / Real.cos θ₁ ≤ 8 * (2 : ℝ) ^ p := by
        have h1 : 4 / Real.cos θ₁ ≤ 4 / ((2⁻¹ : ℝ) ^ (p + 1)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h_cos
        have h2 : (4 : ℝ) / ((2⁻¹ : ℝ) ^ (p + 1)) = 8 * (2 : ℝ) ^ p := by
          rw [inv_pow, div_inv_eq_mul, pow_succ]; ring
        linarith
      have h_pow_le : (4 / Real.cos θ₁) ^ M ≤ (8 : ℝ) ^ M * (2 : ℝ) ^ (M * p) := by
        have h1 := pow_le_pow_left₀ (by positivity) h_div_le M
        rw [mul_pow, ← pow_mul, mul_comm p M] at h1
        exact h1
      have h_K_step : Real.sqrt (Ko * Ke) * (4 / Real.cos θ₁) ^ M ≤
          C_e * (2 : ℝ) ^ (D_e * (p + 1)) := by
        have h_sq_le : (Ko * Ke) * ((8 : ℝ) ^ M * (2 : ℝ) ^ (M * p)) ^ 2 ≤
            (C_e * (2 : ℝ) ^ (D_e * p)) ^ 2 := by
          have hC_sq : C_o * ((8 : ℝ) ^ M) ^ 2 ≤ C_e := le_max_right _ _
          have h_exp : D_o * p + D_e * p + 2 * (M * p) = 2 * (D_e * p) := by
            dsimp [D_e]; ring
          calc (Ko * Ke) * ((8 : ℝ) ^ M * (2 : ℝ) ^ (M * p)) ^ 2
              = (C_o * ((8 : ℝ) ^ M) ^ 2) * C_e *
                  ((2 : ℝ) ^ (D_o * p) * (2 : ℝ) ^ (D_e * p) * ((2 : ℝ) ^ (M * p)) ^ 2) := by
                dsimp [Ko, Ke]; ring
            _ = (C_o * ((8 : ℝ) ^ M) ^ 2) * C_e * (2 : ℝ) ^ (2 * (D_e * p)) := by
                rw [← pow_mul (2 : ℝ) (M * p) 2, mul_comm (M * p) 2, ← pow_add, ← pow_add, h_exp]
            _ ≤ C_e * C_e * (2 : ℝ) ^ (2 * (D_e * p)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_right hC_sq (by linarith)
            _ = (C_e * (2 : ℝ) ^ (D_e * p)) ^ 2 := by
                rw [mul_pow, ← pow_mul, mul_comm (D_e * p) 2]; ring
        have h_sqrt : Real.sqrt (Ko * Ke) * ((8 : ℝ) ^ M * (2 : ℝ) ^ (M * p)) ≤
            C_e * (2 : ℝ) ^ (D_e * p) := by
          have h_lhs : Real.sqrt (Ko * Ke) * ((8 : ℝ) ^ M * (2 : ℝ) ^ (M * p)) =
              Real.sqrt ((Ko * Ke) * ((8 : ℝ) ^ M * (2 : ℝ) ^ (M * p)) ^ 2) := by
            rw [Real.sqrt_mul (mul_nonneg hKo_nn hKe_nn), Real.sqrt_sq (by positivity)]
          rw [h_lhs]
          calc Real.sqrt ((Ko * Ke) * ((8 : ℝ) ^ M * (2 : ℝ) ^ (M * p)) ^ 2)
              ≤ Real.sqrt ((C_e * (2 : ℝ) ^ (D_e * p)) ^ 2) := Real.sqrt_le_sqrt h_sq_le
            _ = C_e * (2 : ℝ) ^ (D_e * p) := Real.sqrt_sq (by positivity)
        have h_mono_p : C_e * (2 : ℝ) ^ (D_e * p) ≤ C_e * (2 : ℝ) ^ (D_e * (p + 1)) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D_e (Nat.le_succ p)))
            (by linarith)
        calc Real.sqrt (Ko * Ke) * (4 / Real.cos θ₁) ^ M
            ≤ Real.sqrt (Ko * Ke) * ((8 : ℝ) ^ M * (2 : ℝ) ^ (M * p)) :=
              mul_le_mul_of_nonneg_left h_pow_le (Real.sqrt_nonneg _)
          _ ≤ C_e * (2 : ℝ) ^ (D_e * p) := h_sqrt
          _ ≤ C_e * (2 : ℝ) ^ (D_e * (p + 1)) := h_mono_p
      have hBo_le_Be : Bo ≤ Be :=
        mul_le_mul hAo_le_Ae (pow_le_pow_left₀ (by linarith) hEo_le_Ee _)
          (by positivity) (by linarith)
      have h_B_step : osStarRowBound Sstr * max Bo Be * (2 : ℝ) ^ M ≤ A_e * E_e ^ (p + 1) := by
        rw [max_eq_right hBo_le_Be]
        have h1 : osStarRowBound Sstr * (2 : ℝ) ^ M ≤ E_e := by
          dsimp [E_e]
          have h_eq : E_o * osStarRowBound Sstr * (2 : ℝ) ^ M =
              E_o * (osStarRowBound Sstr * (2 : ℝ) ^ M) := by ring
          rw [h_eq]; exact le_mul_of_one_le_left (by positivity) hEo
        calc osStarRowBound Sstr * Be * (2 : ℝ) ^ M
            = A_e * E_e ^ p * (osStarRowBound Sstr * (2 : ℝ) ^ M) := by dsimp [Be]; ring
          _ ≤ A_e * E_e ^ p * E_e := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = A_e * E_e ^ (p + 1) := by rw [pow_succ]; ring
      have hFA_M : ∀ w ∈ TubeDomain (osCutBox i_A θ₁ θ₁ θ₂), ‖F_A w‖ ≤ M_bd := by
        intro w hw
        calc ‖F_A w‖
            ≤ (Real.sqrt (Ko * Ke) * (4 / Real.cos θ₁) ^ M) *
                (osStarRowBound Sstr * max Bo Be * (2 : ℝ) ^ M) ^ (m + 1) *
                (((m + 1).factorial : ℝ) ^ M) * ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M := hFA_bdd w hw
          _ ≤ M_bd := by
              dsimp [M_bd]
              refine mul_le_mul_of_nonneg_right ?_ h_pr_nn
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul h_K_step (pow_le_pow_left₀ (by positivity) h_B_step _)
                (by positivity) (by positivity)
      have hFB_M : ∀ w ∈ TubeDomain (osCutBox i_B θ₂ θ₁ θ₁), ‖F_B w‖ ≤ M_bd := by
        intro w hw
        calc ‖F_B w‖
            ≤ (Real.sqrt (Ke * Ko) * (4 / Real.cos θ₁) ^ M) *
                (osStarRowBound Sstr * max Be Bo * (2 : ℝ) ^ M) ^ (m + 1) *
                (((m + 1).factorial : ℝ) ^ M) * ∏ j ∈ Sᶜ, (1 + (t j)⁻¹) ^ M := hFB_bdd w hw
          _ ≤ M_bd := by
              rw [mul_comm Ke Ko, max_comm Be Bo]
              dsimp [M_bd]
              refine mul_le_mul_of_nonneg_right ?_ h_pr_nn
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul h_K_step (pow_le_pow_left₀ (by positivity) h_B_step _)
                (by positivity) (by positivity)
      let U_A := osCutBox i_A θ₁ θ₁ θ₂
      let U_B := osCutBox i_B θ₂ θ₁ θ₁
      have hA_open : IsOpen U_A := isOpen_osCutBox i_A θ₁ θ₁ θ₂
      have hB_open : IsOpen U_B := isOpen_osCutBox i_B θ₂ θ₁ θ₁
      have hA_conv : Convex ℝ U_A := convex_osCutBox i_A θ₁ θ₁ θ₂
      have hB_conv : Convex ℝ U_B := convex_osCutBox i_B θ₂ θ₁ θ₁
      have hA_zero : (0 : Fin S.card → ℝ) ∈ U_A := zero_mem_osCutBox i_A hθ₁_pos hθ₁_pos hθ₂_pos
      have hB_zero : (0 : Fin S.card → ℝ) ∈ U_B := zero_mem_osCutBox i_B hθ₂_pos hθ₁_pos hθ₁_pos
      have h_agree : ∀ z ∈ TubeDomain (U_A ∩ U_B), F_A z = F_B z := by
        obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
          Metric.isOpen_iff.mp (hA_open.inter hB_open) 0 ⟨hA_zero, hB_zero⟩
        have h_star : ∀ y ∈ U_A ∩ U_B, ∀ s ∈ Set.Icc (0 : ℝ) 1, s • y ∈ U_A ∩ U_B := by
          intro y hy s hs
          have h_eq : s • y = (1 - s) • (0 : Fin S.card → ℝ) + s • y := by rw [smul_zero, zero_add]
          rw [h_eq]
          exact ⟨hA_conv hA_zero hy.1 (by linarith [hs.2]) hs.1 (by ring),
            hB_conv hB_zero hy.2 (by linarith [hs.2]) hs.1 (by ring)⟩
        have h_ball : Set.EqOn F_A F_B (TubeDomain (Metric.ball 0 δ)) := by
          intro w hw
          have h_ball_sub : Set.pi Set.univ (fun j : Fin S.card => Metric.ball ((w j).re : ℂ) δ) ⊆
              TubeDomain (Metric.ball 0 δ) := by
            intro z hz
            rw [TubeDomain, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
            rw [pi_norm_lt_iff hδ_pos]
            intro j
            have hzj : ‖z j - ((w j).re : ℂ)‖ < δ := by
              simpa [Metric.mem_ball, dist_eq_norm] using hz j (Set.mem_univ j)
            have h_im : |(z j).im| ≤ ‖z j - ((w j).re : ℂ)‖ := by
              have h1 := Complex.abs_im_le_norm (z j - ((w j).re : ℂ))
              simpa using h1
            exact h_im.trans_lt hzj
          have hw_in : w ∈ Set.pi Set.univ
              (fun j : Fin S.card => Metric.ball ((w j).re : ℂ) δ) := by
            intro j _
            rw [Metric.mem_ball, dist_eq_norm]
            have h_eq : w j - ((w j).re : ℂ) = ((w j).im : ℂ) * Complex.I := by
              apply Complex.ext <;> simp
            rw [h_eq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
            have hw' : ‖(fun k => (w k).im)‖ < δ := by
              simpa [TubeDomain, Metric.mem_ball, dist_zero_right] using hw
            exact ((norm_le_pi_norm (fun k => (w k).im) j).trans_lt hw')
          exact holo_eqOn_polydisk_of_real_eq hδ_pos
            (hFA_holo.mono (h_ball_sub.trans fun z hz => (hδ_sub hz).1))
            (hFB_holo.mono (h_ball_sub.trans fun z hz => (hδ_sub hz).2))
            (fun x _ => by rw [hFA_real x, hFB_real x]) w hw_in
        exact tubeDomain_eqOn_of_starShaped (hA_open.inter hB_open) hδ_pos h_star
          (hFA_holo.mono fun _ h => h.1) (hFB_holo.mono fun _ h => h.2) h_ball
      obtain ⟨F, hF_holo, hF_bdd, hF_inter, _, _⟩ :=
        symmetric_tube_midpoint_extension hA_open hB_open hA_conv hB_conv
          (symm_osCutBox i_A θ₁ θ₁ θ₂) (symm_osCutBox i_B θ₂ θ₁ θ₁)
          hA_zero hB_zero hM_nn hFA_holo hFB_holo hFA_M hFB_M h_agree
      have h_mid_sub : TubeDomain (osBox (osThetaSeq (2 * k + 2) (p + 1))) ⊆
          TubeDomain (MidpointSet U_A U_B) := by
        rw [osThetaSeq_even_succ k p]
        exact fun w hw => osBox_subset_midpoint_osCutBox i_A i_B (by dsimp [i_A, i_B])
          hθ₁_pos hθ₂_pos hw
      refine ⟨F, hF_holo.mono h_mid_sub, fun x => ?_, fun w hw => hF_bdd w (h_mid_sub hw)⟩
      have hx_in : (fun i => (x i : ℂ)) ∈ TubeDomain (U_A ∩ U_B) := by
        change (fun i => ((x i : ℂ)).im) ∈ U_A ∩ U_B
        have h_zero : (fun i : Fin S.card => ((x i : ℂ)).im) = 0 := by ext i; simp
        rw [h_zero]; exact ⟨hA_zero, hB_zero⟩
      rw [hF_inter _ hx_in, hFA_real x]

theorem osDampedSubsetH_induction
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hcontr : OSContractionCondition hOS.toReflectionPositiveData)
    {C_lg A_lg : ℝ} {M : ℕ} (hC_ge1 : 1 ≤ C_lg) (hA_ge1 : 1 ≤ A_lg)
    (hlg : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ), x ∈ orderedEuclidN n →
      ‖𝒮 n α x‖ ≤ C_lg * A_lg ^ n * ((n.factorial : ℝ) ^ M) *
        ∏ k : Fin (n - 1),
          (1 + (x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0)⁻¹) ^ M)
    (k : ℕ) :
    OSDampedSubsetHyp hOS M k := by
  have h_even : ∀ q : ℕ, OSDampedSubsetHyp hOS M (2 * q) := by
    intro q
    induction q with
    | zero => exact osDampedSubsetH_base hOS hC_ge1 hA_ge1 hlg
    | succ q ih =>
      have h_odd := osDampedSubsetH_odd_step hOS hcontr ih
      exact osDampedSubsetH_even_step hOS hcontr hC_ge1 hA_ge1 hlg h_odd
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h_eq : q + q = 2 * q := by omega
    rw [h_eq]; exact h_even q
  · exact osDampedSubsetH_odd_step hOS hcontr (h_even q)

end Phase2CutAndInduction


end Phase2Theme6

end QFT
