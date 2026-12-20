import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion
import QFT.OS.Reconstruction.FlatTubeBridge

namespace QFT
open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section Phase2Theme6
open Complex Set

section Phase2MultiTimeOfLinearGrowth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma osThetaSeq_mono_p_le (k : ℕ) {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    osThetaSeq k p₁ ≤ osThetaSeq k p₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (osThetaSeq_mono_p k _)

lemma exists_poly_le_exp_three_halves (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℕ, ((p + 1 : ℝ) ^ m) ≤ K * (3 / 2 : ℝ) ^ p := by
  let r : ℝ := (3 / 2 : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
  have hr_gt1 : 1 < r := by
    dsimp [r]
    exact Real.one_lt_rpow (by norm_num) (by positivity)
  let δ : ℝ := min 1 (r - 1)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_ler : 1 + δ ≤ r := by linarith [min_le_right (1 : ℝ) (r - 1)]
  have h_lin : ∀ p : ℕ, (p + 1 : ℝ) ≤ δ⁻¹ * r ^ p := by
    intro p
    have hbern : 1 + (p : ℝ) * δ ≤ (1 + δ) ^ p := one_add_mul_le_pow (by linarith) p
    have hpow : (1 + δ) ^ p ≤ r ^ p := pow_le_pow_left₀ (by linarith) hδ_ler p
    have h1 : δ * ((p : ℝ) + 1) ≤ 1 + (p : ℝ) * δ := by nlinarith
    have h2 : δ * ((p : ℝ) + 1) ≤ r ^ p := h1.trans (hbern.trans hpow)
    calc (p + 1 : ℝ) = δ⁻¹ * (δ * ((p : ℝ) + 1)) := by field_simp [hδ_pos.ne']
      _ ≤ δ⁻¹ * r ^ p := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hδ_inv_ge1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ_pos).mpr hδ_le1
  refine ⟨(δ⁻¹) ^ (m + 1), one_le_pow₀ hδ_inv_ge1, fun p => ?_⟩
  have h_pow_r : (r ^ p) ^ (m + 1) = (3 / 2 : ℝ) ^ p := by
    rw [← pow_mul, mul_comm p (m + 1), pow_mul]
    congr 1
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [one_div_mul_cancel hne, Real.rpow_one]
  have h1 : ((p + 1 : ℝ) ^ m) ≤ ((p + 1 : ℝ) ^ (m + 1)) := by
    have hp1 : (1 : ℝ) ≤ (p + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p]
    exact pow_le_pow_right₀ hp1 (Nat.le_succ m)
  have h2 := pow_le_pow_left₀ (by positivity) (h_lin p) (m + 1)
  rw [mul_pow, h_pow_r] at h2
  exact h1.trans h2

lemma exists_osThetaSeq_defect_geom (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ p : ℕ, Real.pi / 2 - osThetaSeq m p ≤ K * (3 / 4 : ℝ) ^ p := by
  obtain ⟨K₀, hK₀, hpoly⟩ := exists_poly_le_exp_three_halves m
  refine ⟨max 1 ((Real.pi / 2) * K₀), le_max_left _ _, fun p => ?_⟩
  have hdef := osThetaSeq_defect_le m p
  have h_prod : ((p + 1 : ℝ) ^ m) * (2⁻¹ : ℝ) ^ p ≤ K₀ * (3 / 4 : ℝ) ^ p := by
    calc ((p + 1 : ℝ) ^ m) * (2⁻¹ : ℝ) ^ p
        ≤ (K₀ * (3 / 2 : ℝ) ^ p) * (2⁻¹ : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right (hpoly p) (by positivity)
      _ = K₀ * ((3 / 2 : ℝ) * 2⁻¹) ^ p := by rw [mul_assoc, ← mul_pow]
      _ = K₀ * (3 / 4 : ℝ) ^ p := by norm_num
  calc Real.pi / 2 - osThetaSeq m p
      ≤ (Real.pi / 2) * ((p + 1 : ℝ) ^ m) * (2⁻¹ : ℝ) ^ p := hdef
    _ = (Real.pi / 2) * (((p + 1 : ℝ) ^ m) * (2⁻¹ : ℝ) ^ p) := by ring
    _ ≤ (Real.pi / 2) * (K₀ * (3 / 4 : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_left h_prod (by positivity)
    _ = ((Real.pi / 2) * K₀) * (3 / 4 : ℝ) ^ p := by ring
    _ ≤ max 1 ((Real.pi / 2) * K₀) * (3 / 4 : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

lemma exists_osThetaSeq_gt (m : ℕ) {θ : ℝ} (hθ : θ < Real.pi / 2) :
    ∃ p : ℕ, θ < osThetaSeq m p := by
  obtain ⟨K, hK, hgeom⟩ := exists_osThetaSeq_defect_geom m
  have hδ : 0 < Real.pi / 2 - θ := by linarith
  have hlim : Tendsto (fun p : ℕ => K * (3 / 4 : ℝ) ^ p) atTop (𝓝 (K * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul K
  rw [mul_zero] at hlim
  have hev := (tendsto_order.mp hlim).2 (Real.pi / 2 - θ) hδ
  rcases Filter.eventually_atTop.mp hev with ⟨p, hp⟩
  exact ⟨p, by linarith [hgeom p, hp p le_rfl]⟩

lemma orderIsoOfFin_univ_val (m : ℕ) (i : Fin (Finset.univ : Finset (Fin m)).card) :
    ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl i).val = i.val := by
  have h_le : ∀ k : ℕ, (hk : k < (Finset.univ : Finset (Fin m)).card) →
      ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl ⟨k, hk⟩).val = k := by
    intro k
    induction k with
    | zero =>
      intro hk
      by_contra hne
      have hpos : 0 < ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl ⟨0, hk⟩).val := by omega
      let z : Fin m := ⟨0, by simp at hk; omega⟩
      let idx := (Finset.univ : Finset (Fin m)).orderIsoOfFin rfl |>.symm ⟨z, Finset.mem_univ z⟩
      have h_app : (Finset.univ : Finset (Fin m)).orderEmbOfFin rfl idx = z :=
        congrArg Subtype.val (((Finset.univ : Finset (Fin m)).orderIsoOfFin rfl).apply_symm_apply _)
      have h_lt : idx < ⟨0, hk⟩ := by
        rw [← ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl).lt_iff_lt, h_app]
        exact hpos
      have : idx.val < 0 := h_lt
      omega
    | succ k ih =>
      intro hk
      have hk' : k < (Finset.univ : Finset (Fin m)).card := by omega
      have hprev := ih hk'
      have hgt : k < ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl ⟨k + 1, hk⟩).val := by
        have hlt : (⟨k, hk'⟩ : Fin (Finset.univ : Finset (Fin m)).card) < ⟨k + 1, hk⟩ :=
          Fin.lt_def.mpr (by dsimp; omega)
        have h1 := ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl).lt_iff_lt.mpr hlt
        change ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl ⟨k, hk'⟩).val < _ at h1
        rw [hprev] at h1; exact h1
      by_contra hne
      have hge : k + 1 < ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl ⟨k + 1, hk⟩).val := by
        omega
      let z : Fin m := ⟨k + 1, by simp at hk; omega⟩
      let idx := (Finset.univ : Finset (Fin m)).orderIsoOfFin rfl |>.symm ⟨z, Finset.mem_univ z⟩
      have h_app : (Finset.univ : Finset (Fin m)).orderEmbOfFin rfl idx = z :=
        congrArg Subtype.val (((Finset.univ : Finset (Fin m)).orderIsoOfFin rfl).apply_symm_apply _)
      have h_lt1 : (⟨k, hk'⟩ : Fin (Finset.univ : Finset (Fin m)).card) < idx := by
        rw [← ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl).lt_iff_lt, h_app]
        change ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl ⟨k, hk'⟩).val < z.val
        rw [hprev]; dsimp [z]; omega
      have h_lt2 : idx < ⟨k + 1, hk⟩ := by
        rw [← ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl).lt_iff_lt, h_app]
        exact hge
      have : k < idx.val ∧ idx.val < k + 1 := ⟨h_lt1, h_lt2⟩
      omega
  exact h_le i.val i.isLt

lemma osSubstTimes_univ_eq (m : ℕ) (t : Fin m → ℝ)
    (u : Fin (Finset.univ : Finset (Fin m)).card → ℝ) (j : Fin m) :
    osSubstTimes Finset.univ t u j = u ⟨j.val, by simp⟩ := by
  dsimp only [osSubstTimes]
  rw [dite_eq_left (Finset.mem_univ j)]
  congr 1
  ext
  have h1 := orderIsoOfFin_univ_val m
    (((Finset.univ : Finset (Fin m)).orderIsoOfFin rfl).symm ⟨j, Finset.mem_univ j⟩)
  have h2 : (Finset.univ : Finset (Fin m)).orderEmbOfFin rfl
      (((Finset.univ : Finset (Fin m)).orderIsoOfFin rfl).symm ⟨j, Finset.mem_univ j⟩) = j :=
    congrArg Subtype.val (((Finset.univ : Finset (Fin m)).orderIsoOfFin rfl).apply_symm_apply _)
  rw [h2] at h1
  exact h1.symm

lemma osBox_eqOn_of_real_eq {d : ℕ} {θ : ℝ} (hθ : 0 < θ) {F₁ F₂ : (Fin d → ℂ) → ℂ}
    (hF₁ : DifferentiableOn ℂ F₁ (TubeDomain (osBox θ)))
    (hF₂ : DifferentiableOn ℂ F₂ (TubeDomain (osBox θ)))
    (h_real : ∀ x : Fin d → ℝ, F₁ (fun i => (x i : ℂ)) = F₂ (fun i => (x i : ℂ))) :
    Set.EqOn F₁ F₂ (TubeDomain (osBox θ)) := by
  have hU_open : IsOpen (osBox (d := d) θ) := isOpen_osBox θ
  have hU_conv : Convex ℝ (osBox (d := d) θ) := convex_osBox θ
  have h0_mem : (0 : Fin d → ℝ) ∈ osBox (d := d) θ := zero_mem_osBox hθ
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0_mem
  have h_star : ∀ y ∈ osBox (d := d) θ, ∀ s ∈ Set.Icc (0 : ℝ) 1, s • y ∈ osBox (d := d) θ := by
    intro y hy s hs
    have h_eq : s • y = (1 - s) • (0 : Fin d → ℝ) + s • y := by rw [smul_zero, zero_add]
    rw [h_eq]
    exact hU_conv h0_mem hy (by linarith [hs.2]) hs.1 (by ring)
  have h_ball : Set.EqOn F₁ F₂ (TubeDomain (Metric.ball 0 δ)) := by
    intro w hw
    have h_ball_sub : Set.pi Set.univ (fun j : Fin d => Metric.ball ((w j).re : ℂ) δ) ⊆
        TubeDomain (Metric.ball 0 δ) := by
      intro z hz
      rw [TubeDomain, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      rw [pi_norm_lt_iff hδ_pos]
      intro j
      have hzj : ‖z j - ((w j).re : ℂ)‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz j (Set.mem_univ j)
      have h_im : |(z j).im| ≤ ‖z j - ((w j).re : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (z j - ((w j).re : ℂ))
      exact h_im.trans_lt hzj
    have hw_in : w ∈ Set.pi Set.univ (fun j : Fin d => Metric.ball ((w j).re : ℂ) δ) := by
      intro j _
      rw [Metric.mem_ball, dist_eq_norm]
      have h_eq : w j - ((w j).re : ℂ) = ((w j).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [h_eq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      have hw' : ‖(fun k => (w k).im)‖ < δ := by
        simpa [TubeDomain, Metric.mem_ball, dist_zero_right] using hw
      exact (norm_le_pi_norm (fun k => (w k).im) j).trans_lt hw'
    exact holo_eqOn_polydisk_of_real_eq hδ_pos
      (hF₁.mono (h_ball_sub.trans fun z hz => hδ_sub hz))
      (hF₂.mono (h_ball_sub.trans fun z hz => hδ_sub hz))
      (fun x _ => h_real x) w hw_in
  exact tubeDomain_eqOn_of_starShaped hU_open hδ_pos h_star hF₁ hF₂ h_ball

lemma osDampedMultiTimeH_exists
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    ∃ (M : ℕ) (F_damped : ∀ (m : ℕ), (Fin (m + 1) → ι) → (Fin (m + 1) → Fin 3 → ℝ) →
        (Fin m → ℂ) → ℂ),
      (∀ m α x_sp, DifferentiableOn ℂ (F_damped m α x_sp) (TubeDomain (osBox (Real.pi / 2)))) ∧
      (∀ m α x_sp (x : Fin m → ℝ),
        F_damped m α x_sp (fun j => (x j : ℂ)) =
          (∏ j : Fin m, logTimeDamp (x j : ℂ) ^ M) *
            𝒮 (m + 1) α (osBuildPoints m x_sp (fun j => Real.exp (x j)) 0)) ∧
      (∀ m, ∃ (C_m A_m E_m : ℝ) (D_m : ℕ), 1 ≤ C_m ∧ 1 ≤ A_m ∧ 1 ≤ E_m ∧
        ∀ (p : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
          (w : Fin m → ℂ), w ∈ TubeDomain (osBox (osThetaSeq m p)) →
          ‖F_damped m α x_sp w‖ ≤
            C_m * (2 : ℝ) ^ (D_m * p) * (A_m * E_m ^ p) ^ (m + 1) *
              (((m + 1).factorial : ℝ) ^ M)) := by
  classical
  have hcontr : OSContractionCondition hOS.toReflectionPositiveData :=
    osContractionCondition_of_linearGrowth hOS hlg
  rcases hlg with ⟨C_raw, A_lg, M, hC_raw, hA_lg, hlg_bd⟩
  let C_lg : ℝ := max C_raw 1
  have hC_lg : 1 ≤ C_lg := le_max_right _ _
  have hlg' : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ), x ∈ orderedEuclidN n →
      ‖𝒮 n α x‖ ≤ C_lg * A_lg ^ n * ((n.factorial : ℝ) ^ M) *
        ∏ k : Fin (n - 1),
          (1 + (x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0)⁻¹) ^ M := by
    intro n α x hx
    have h1 := hlg_bd n α x hx
    have h_pr_nn : 0 ≤ ∏ k : Fin (n - 1),
        (1 + (x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0)⁻¹) ^ M :=
      Finset.prod_nonneg fun k _ => pow_nonneg (by
        have hk : k.val < n - 1 := k.isLt
        have hlt : x ⟨k.val, by omega⟩ 0 < x ⟨k.val + 1, by omega⟩ 0 :=
          hx ⟨k.val, by omega⟩ (by dsimp; omega)
        have hdiff : 0 < x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0 := by linarith
        positivity) M
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (by positivity)) h_pr_nn)
  have h_hyp : ∀ m : ℕ, OSDampedSubsetHyp hOS M m :=
    fun m => osDampedSubsetH_induction hOS hcontr hC_lg hA_lg hlg' m
  let getC : ℕ → ℝ := fun m => Classical.choose (h_hyp m)
  let getA : ℕ → ℝ := fun m => Classical.choose (Classical.choose_spec (h_hyp m))
  let getE : ℕ → ℝ := fun
    m => Classical.choose (Classical.choose_spec (Classical.choose_spec (h_hyp m)))
  let getD : ℕ → ℕ := fun m =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h_hyp
      m))))
  have h_get_spec : ∀ m, 1 ≤ getC m ∧ 1 ≤ getA m ∧ 1 ≤ getE m ∧
      ∀ p : ℕ, OSDampedSubsetBound hOS M m (osThetaSeq m p)
        (getC m * (2 : ℝ) ^ (getD m * p)) (getA m * (getE m) ^ p) := fun m =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (h_hyp m))))
  let F_stage : ∀ (m : ℕ), (Fin (m + 1) → ι) → (Fin (m + 1) → Fin 3 → ℝ) → ℕ → (Fin m → ℂ) → ℂ :=
    fun m α x_sp p w =>
      Classical.choose ((h_get_spec m).2.2.2 p m α x_sp Finset.univ (fun _ => 1)
        (by simp) (fun j hj => by simp at hj)) (fun i => w (finCongr (Finset.card_fin m) i))
  have h_stage_holo : ∀ m α x_sp p,
      DifferentiableOn ℂ (F_stage m α x_sp p) (TubeDomain (osBox (osThetaSeq m p))) := by
    intro m α x_sp p
    have hsp := Classical.choose_spec ((h_get_spec m).2.2.2 p m α x_sp Finset.univ (fun _ => 1)
      (by simp) (fun j hj => by simp at hj))
    have h_lin : Differentiable ℂ (fun w : Fin m → ℂ =>
        fun i : Fin (Finset.univ : Finset (Fin m)).card => w (finCongr (Finset.card_fin m) i)) :=
      differentiable_pi.mpr fun i => differentiable_apply _
    exact hsp.1.comp h_lin.differentiableOn fun w hw i => hw (finCongr (Finset.card_fin m) i)
  have h_stage_real : ∀ m α x_sp p (x : Fin m → ℝ),
      F_stage m α x_sp p (fun j => (x j : ℂ)) =
        (∏ j : Fin m, logTimeDamp (x j : ℂ) ^ M) *
          𝒮 (m + 1) α (osBuildPoints m x_sp (fun j => Real.exp (x j)) 0) := by
    intro m α x_sp p x
    have hsp := Classical.choose_spec ((h_get_spec m).2.2.2 p m α x_sp Finset.univ (fun _ => 1)
      (by simp) (fun j hj => by simp at hj))
    have h1 := hsp.2.1 (fun i => x (finCongr (Finset.card_fin m) i))
    dsimp only [F_stage]
    rw [h1]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact Finset.prod_bij (fun i _ => finCongr (Finset.card_fin m) i)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => (finCongr (Finset.card_fin m)).injective h)
        (fun b _ => ⟨(finCongr (Finset.card_fin m)).symm b, Finset.mem_univ _, by ext; rfl⟩)
        (fun _ _ => rfl)
    · congr 1
      have h_sub : osSubstTimes Finset.univ (fun _ => 1)
          (fun i => Real.exp (x (finCongr (Finset.card_fin m) i))) =
          fun j => Real.exp (x j) := by
        ext j
        rw [osSubstTimes_univ_eq]
        rfl
      rw [h_sub]
  have h_stage_bdd : ∀ m α x_sp p (w : Fin m → ℂ),
      w ∈ TubeDomain (osBox (osThetaSeq m p)) →
      ‖F_stage m α x_sp p w‖ ≤
        getC m * (2 : ℝ) ^ (getD m * p) * (getA m * (getE m) ^ p) ^ (m + 1) *
          (((m + 1).factorial : ℝ) ^ M) := by
    intro m α x_sp p w hw
    have hsp := Classical.choose_spec ((h_get_spec m).2.2.2 p m α x_sp Finset.univ (fun _ => 1)
      (by simp) (fun j hj => by simp at hj))
    have h_bd := hsp.2.2 (fun i => w (finCongr (Finset.card_fin m) i))
      (fun i => hw (finCongr (Finset.card_fin m) i))
    exact h_bd.trans_eq (by simp)
  have h_stage_agree : ∀ m α x_sp p₁ p₂ (w : Fin m → ℂ),
      w ∈ TubeDomain (osBox (osThetaSeq m p₁)) →
      w ∈ TubeDomain (osBox (osThetaSeq m p₂)) →
      F_stage m α x_sp p₁ w = F_stage m α x_sp p₂ w := by
    intro m α x_sp p₁ p₂ w hw₁ hw₂
    rcases le_total p₁ p₂ with hle | hle
    · have hsub : TubeDomain (osBox (d := m) (osThetaSeq m p₁)) ⊆
          TubeDomain (osBox (d := m) (osThetaSeq m p₂)) :=
        fun z hz i => lt_of_lt_of_le (hz i) (osThetaSeq_mono_p_le m hle)
      exact osBox_eqOn_of_real_eq (osThetaSeq_pos m p₁)
        (h_stage_holo m α x_sp p₁) ((h_stage_holo m α x_sp p₂).mono hsub)
        (fun x => by rw [h_stage_real, h_stage_real]) hw₁
    · have hsub : TubeDomain (osBox (d := m) (osThetaSeq m p₂)) ⊆
          TubeDomain (osBox (d := m) (osThetaSeq m p₁)) :=
        fun z hz i => lt_of_lt_of_le (hz i) (osThetaSeq_mono_p_le m hle)
      exact (osBox_eqOn_of_real_eq (osThetaSeq_pos m p₂)
        (h_stage_holo m α x_sp p₂) ((h_stage_holo m α x_sp p₁).mono hsub)
        (fun x => by rw [h_stage_real, h_stage_real]) hw₂).symm
  let F_damped : ∀ (m : ℕ), (Fin (m + 1) → ι) → (Fin (m + 1) → Fin 3 → ℝ) → (Fin m → ℂ) → ℂ :=
    fun m α x_sp w =>
      if h : ∃ p : ℕ, w ∈ TubeDomain (osBox (osThetaSeq m p)) then
        F_stage m α x_sp (Classical.choose h) w
      else 0
  have h_Fd_eq : ∀ m α x_sp p (w : Fin m → ℂ),
      w ∈ TubeDomain (osBox (osThetaSeq m p)) →
      F_damped m α x_sp w = F_stage m α x_sp p w := by
    intro m α x_sp p w hw
    have hex : ∃ q : ℕ, w ∈ TubeDomain (osBox (osThetaSeq m q)) := ⟨p, hw⟩
    dsimp only [F_damped]
    rw [dite_eq_left hex]
    exact h_stage_agree m α x_sp (Classical.choose hex) p w (Classical.choose_spec hex) hw
  have h_cover : ∀ m (w : Fin m → ℂ), w ∈ TubeDomain (osBox (Real.pi / 2)) →
      ∃ p : ℕ, w ∈ TubeDomain (osBox (osThetaSeq m p)) := by
    intro m w hw
    by_cases hm : m = 0
    · subst hm; exact ⟨0, fun i => Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
      let θ_max : ℝ := Finset.sup' Finset.univ hne fun i => |(w i).im|
      have h_lt : θ_max < Real.pi / 2 := (Finset.sup'_lt_iff hne).mpr fun i _ => hw i
      obtain ⟨p, hp⟩ := exists_osThetaSeq_gt m h_lt
      exact ⟨p,
        fun i => lt_of_le_of_lt (Finset.le_sup' (fun j => |(w j).im|) (Finset.mem_univ i)) hp⟩
  refine ⟨M, F_damped, ?_, ?_, ?_⟩
  · intro m α x_sp w₀ hw₀
    obtain ⟨p, hp⟩ := h_cover m w₀ hw₀
    have h_open : IsOpen (TubeDomain (osBox (d := m) (osThetaSeq m p))) :=
      isOpen_TubeDomain (isOpen_osBox _)
    have h_da : DifferentiableAt ℂ (F_stage m α x_sp p) w₀ :=
      (h_stage_holo m α x_sp p w₀ hp).differentiableAt (h_open.mem_nhds hp)
    have h_ev : F_damped m α x_sp =ᶠ[𝓝 w₀] F_stage m α x_sp p :=
      Filter.eventually_of_mem (h_open.mem_nhds hp) fun w hw => h_Fd_eq m α x_sp p w hw
    exact (h_da.congr_of_eventuallyEq h_ev).differentiableWithinAt
  · intro m α x_sp x
    have hx_in : (fun j : Fin m => (x j : ℂ)) ∈ TubeDomain (osBox (osThetaSeq m 0)) := by
      intro j; simp [osThetaSeq_pos m 0]
    rw [h_Fd_eq m α x_sp 0 _ hx_in, h_stage_real]
  · intro m
    refine ⟨getC m, getA m, getE m, getD m, (h_get_spec m).1, (h_get_spec m).2.1,
      (h_get_spec m).2.2.1, fun p α x_sp w hw => ?_⟩
    rw [h_Fd_eq m α x_sp p w hw]
    exact h_stage_bdd m α x_sp p w hw

noncomputable def osLinearGrowthM
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) : ℕ :=
  Classical.choose (osDampedMultiTimeH_exists hOS hlg)

noncomputable def osDampedMultiTimeH
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    ∀ (m : ℕ), (Fin (m + 1) → ι) → (Fin (m + 1) → Fin 3 → ℝ) → (Fin m → ℂ) → ℂ :=
  Classical.choose (Classical.choose_spec (osDampedMultiTimeH_exists hOS hlg))

lemma osDampedMultiTimeH_holo
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ) :
    DifferentiableOn ℂ (osDampedMultiTimeH hOS hlg m α x_sp)
      (TubeDomain (osBox (Real.pi / 2))) :=
  (Classical.choose_spec (Classical.choose_spec
    (osDampedMultiTimeH_exists hOS hlg))).1 m α x_sp

lemma osDampedMultiTimeH_real
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮)
    (m : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ) (x : Fin m → ℝ) :
    osDampedMultiTimeH hOS hlg m α x_sp (fun j => (x j : ℂ)) =
      (∏ j : Fin m, logTimeDamp (x j : ℂ) ^ osLinearGrowthM hOS hlg) *
        𝒮 (m + 1) α (osBuildPoints m x_sp (fun j => Real.exp (x j)) 0) :=
  (Classical.choose_spec (Classical.choose_spec
    (osDampedMultiTimeH_exists hOS hlg))).2.1 m α x_sp x

lemma osDampedMultiTimeH_stage_bound
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) (m : ℕ) :
    ∃ (C_m A_m E_m : ℝ) (D_m : ℕ), 1 ≤ C_m ∧ 1 ≤ A_m ∧ 1 ≤ E_m ∧
      ∀ (p : ℕ) (α : Fin (m + 1) → ι) (x_sp : Fin (m + 1) → Fin 3 → ℝ)
        (w : Fin m → ℂ), w ∈ TubeDomain (osBox (osThetaSeq m p)) →
        ‖osDampedMultiTimeH hOS hlg m α x_sp w‖ ≤
          C_m * (2 : ℝ) ^ (D_m * p) * (A_m * E_m ^ p) ^ (m + 1) *
            (((m + 1).factorial : ℝ) ^ osLinearGrowthM hOS hlg) :=
  (Classical.choose_spec (Classical.choose_spec
    (osDampedMultiTimeH_exists hOS hlg))).2.2 m

lemma complex_log_im_abs_lt_pi_div_two {z : ℂ} (hz : 0 < z.re) :
    |(Complex.log z).im| < Real.pi / 2 := by
  rw [Complex.log_im]
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)

lemma logTimeDamp_log_ne_zero {z : ℂ} (hz : 0 < z.re) :
    logTimeDamp (Complex.log z) ≠ 0 := by
  have hz_ne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  dsimp [logTimeDamp]
  rw [Complex.exp_log hz_ne]
  have h1 : (1 : ℂ) + z ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  exact div_ne_zero hz_ne (pow_ne_zero 2 h1)

lemma norm_inv_logTimeDamp_log_le {z : ℂ} (hz : 0 < z.re) :
    ‖(logTimeDamp (Complex.log z))⁻¹‖ ≤ (1 + (z.re)⁻¹ + ‖z‖) ^ 3 := by
  have hz_ne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  dsimp [logTimeDamp]
  rw [Complex.exp_log hz_ne, inv_div, norm_div, norm_pow]
  have hre_le : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le hz hre_le
  have hinv_le : ‖z‖⁻¹ ≤ (z.re)⁻¹ := inv_anti₀ hz hre_le
  have h1z : ‖(1 : ℂ) + z‖ ≤ 1 + ‖z‖ := by
    calc ‖(1 : ℂ) + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 1 + ‖z‖ := by simp
  have hA : 1 + ‖z‖ ≤ 1 + (z.re)⁻¹ + ‖z‖ := by linarith [inv_pos.mpr hz]
  have hB : (z.re)⁻¹ ≤ 1 + (z.re)⁻¹ + ‖z‖ := by linarith [norm_nonneg z]
  calc ‖(1 : ℂ) + z‖ ^ 2 / ‖z‖
      = ‖(1 : ℂ) + z‖ ^ 2 * ‖z‖⁻¹ := div_eq_mul_inv _ _
    _ ≤ (1 + ‖z‖) ^ 2 * (z.re)⁻¹ :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1z 2) hinv_le (by positivity) (by positivity)
    _ ≤ (1 + (z.re)⁻¹ + ‖z‖) ^ 2 * (1 + (z.re)⁻¹ + ‖z‖) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hA 2) hB (by positivity) (by positivity)
    _ = (1 + (z.re)⁻¹ + ‖z‖) ^ 3 := by ring

noncomputable def osMultiTimeH_of_linearGrowth
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    ∀ (n : ℕ) (_ : Fin n → ι) (_ : Fin n → Fin 3 → ℝ) (_ : Fin (n - 1) → ℂ), ℂ
  | 0, α, _, _ => 𝒮 0 α 0
  | m + 1, α, x_sp, τ =>
      if _hτ : ∀ k : Fin m, 0 < (τ k).re then
        (∏ k : Fin m, logTimeDamp (Complex.log (τ k)) ^ osLinearGrowthM hOS hlg)⁻¹ *
          osDampedMultiTimeH hOS hlg m α x_sp (fun k => Complex.log (τ k))
      else 0

theorem differentiableOn_osMultiTimeH_of_linearGrowth
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮)
    (n : ℕ) (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ) :
    DifferentiableOn ℂ (osMultiTimeH_of_linearGrowth hOS hlg n α x_sp)
      {τ : Fin (n - 1) → ℂ | ∀ k, 0 < (τ k).re} := by
  cases n with
  | zero => exact differentiableOn_const _
  | succ m =>
    let U : Set (Fin m → ℂ) := {τ : Fin m → ℂ | ∀ k, 0 < (τ k).re}
    let M := osLinearGrowthM hOS hlg
    have h_log_diff : DifferentiableOn ℂ (fun τ : Fin m → ℂ => fun k => Complex.log (τ k)) U := by
      intro τ hτ
      exact differentiableWithinAt_pi.mpr fun k =>
        (Complex.differentiableAt_log (Or.inl (hτ k))).comp_differentiableWithinAt τ
          (f := fun x : Fin m → ℂ => x k) (differentiable_apply k τ).differentiableWithinAt
    have h_log_maps : Set.MapsTo (fun τ : Fin m → ℂ => fun k => Complex.log (τ k))
        U (TubeDomain (osBox (Real.pi / 2))) := fun τ hτ k =>
      complex_log_im_abs_lt_pi_div_two (hτ k)
    have h_damp_diff : DifferentiableOn ℂ
        (fun τ : Fin m → ℂ => ∏ k : Fin m, logTimeDamp (Complex.log (τ k)) ^ M) U := by
      intro τ hτ
      have h_each : ∀ k : Fin m, DifferentiableWithinAt ℂ
          (fun τ : Fin m → ℂ => logTimeDamp (Complex.log (τ k)) ^ M) U τ := by
        intro k
        have h1 : DifferentiableWithinAt ℂ (fun τ : Fin m → ℂ => Complex.log (τ k)) U τ :=
          (Complex.differentiableAt_log (Or.inl (hτ k))).comp_differentiableWithinAt τ
            (f := fun x : Fin m → ℂ => x k) (differentiable_apply k τ).differentiableWithinAt
        have h2 : DifferentiableAt ℂ logTimeDamp (Complex.log (τ k)) :=
          (differentiableOn_logTimeDamp (Complex.log (τ k))
            (complex_log_im_abs_lt_pi_div_two (hτ k))).differentiableAt
            ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
              (complex_log_im_abs_lt_pi_div_two (hτ k)))
        exact (h2.comp_differentiableWithinAt τ h1).pow M
      have h_prod : ∀ s : Finset (Fin m), DifferentiableWithinAt ℂ
          (fun τ : Fin m → ℂ => ∏ k ∈ s, logTimeDamp (Complex.log (τ k)) ^ M) U τ := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp only [Finset.prod_empty]; exact differentiableWithinAt_const 1
        | cons a s' ha ih =>
          simp only [Finset.prod_cons]
          exact (h_each a).mul ih
      exact h_prod Finset.univ
    have h_inv_diff : DifferentiableOn ℂ
        (fun τ : Fin m → ℂ => (∏ k : Fin m, logTimeDamp (Complex.log (τ k)) ^ M)⁻¹) U := by
      intro τ hτ
      refine (h_damp_diff τ hτ).inv ?_
      exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero M (logTimeDamp_log_ne_zero (hτ k))
    have h_comp : DifferentiableOn ℂ
        (fun τ : Fin m → ℂ =>
          osDampedMultiTimeH hOS hlg m α x_sp (fun k => Complex.log (τ k))) U :=
      (osDampedMultiTimeH_holo hOS hlg m α x_sp).comp h_log_diff h_log_maps
    exact (h_inv_diff.mul h_comp).congr fun τ hτ => by
      have hτ' : ∀ k : Fin m, 0 < (τ k).re := hτ
      change (if _hτ : ∀ k : Fin m, 0 < (τ k).re then _ else 0) = _
      rw [dite_eq_left hτ']
      rfl

theorem osMultiTimeH_of_linearGrowth_real_eq_schwinger
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (_ : x ∈ orderedEuclidN n),
      osMultiTimeH_of_linearGrowth hOS hlg n α (fun i => spatialPart (x i))
        (fun k : Fin (n - 1) =>
          ((x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0 : ℝ) : ℂ)) =
        𝒮 n α x
  | 0, α, x, _ => by
      dsimp [osMultiTimeH_of_linearGrowth]
      congr 1
      exact Subsingleton.elim 0 x
  | m + 1, α, x, hx => by
      let dt : Fin m → ℝ := fun k => x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0
      have hdt_pos : ∀ k : Fin m, 0 < dt k := fun k => by
        have hk := k.isLt
        have hlt := hx ⟨k.val, by omega⟩ (by dsimp; omega)
        dsimp [dt]; linarith
      have hτ_pos : ∀ k : Fin m, 0 < ((dt k : ℝ) : ℂ).re := fun k => by simpa using hdt_pos k
      change osMultiTimeH_of_linearGrowth hOS hlg (m + 1) α (fun i => spatialPart (x i))
          (fun k : Fin m => ((dt k : ℝ) : ℂ)) = 𝒮 (m + 1) α x
      dsimp only [osMultiTimeH_of_linearGrowth]
      rw [dite_eq_left hτ_pos]
      have hlog : ∀ k : Fin m, Complex.log ((dt k : ℝ) : ℂ) = ((Real.log (dt k) : ℝ) : ℂ) :=
        fun k => (Complex.ofReal_log (hdt_pos k).le).symm
      simp_rw [hlog]
      rw [osDampedMultiTimeH_real hOS hlg]
      have h_exp : (fun k : Fin m => Real.exp (Real.log (dt k))) = dt := by
        ext k; exact Real.exp_log (hdt_pos k)
      rw [h_exp]
      have h_ne : (∏ k : Fin m, logTimeDamp ((Real.log (dt k) : ℝ) : ℂ) ^
          osLinearGrowthM hOS hlg) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ ?_
        have h1 := logTimeDamp_log_ne_zero (hτ_pos k)
        rwa [← Complex.ofReal_log (hdt_pos k).le] at h1
      rw [inv_mul_cancel_left₀ h_ne]
      have h_shift := schwinger_osBuildPoints_shift hOS m α
        (fun i => spatialPart (x i)) hdt_pos 0 (x 0 0)
      rw [← h_shift]
      congr 1
      exact osBuildPoints_eq_of_ordered (x := x)

theorem osMultiTimeH_of_linearGrowth_spatial_shift
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    ∀ (n : ℕ) (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ)
      (τ : Fin (n - 1) → ℂ) (a : Fin 3 → ℝ),
      osMultiTimeH_of_linearGrowth hOS hlg n α (fun i => x_sp i + a) τ =
        osMultiTimeH_of_linearGrowth hOS hlg n α x_sp τ
  | 0, _, _, _, _ => rfl
  | m + 1, α, x_sp, τ, a => by
      dsimp only [osMultiTimeH_of_linearGrowth]
      split_ifs with hτ
      · congr 1
        refine osBox_eqOn_of_real_eq (by positivity : (0 : ℝ) < Real.pi / 2)
          (osDampedMultiTimeH_holo hOS hlg m α (fun i => x_sp i + a))
          (osDampedMultiTimeH_holo hOS hlg m α x_sp)
          (fun x => ?_) (fun k => complex_log_im_abs_lt_pi_div_two (hτ k))
        rw [osDampedMultiTimeH_real, osDampedMultiTimeH_real]
        congr 1
        have h_pts : osBuildPoints m (fun i => x_sp i + a) (fun j => Real.exp (x j)) 0 =
            fun i => osBuildPoints m x_sp (fun j => Real.exp (x j)) 0 i + euclidSpatialVec a := by
          ext i μ
          refine Fin.cases ?_ (fun ν => ?_) μ
          · simp [osBuildPoints_zero_coord, euclidSpatialVec]
          · simp [osBuildPoints, euclidSpatialVec, Pi.add_apply]
        rw [h_pts]
        exact hOS.os1_translation (m + 1) α _
          (osBuildPoints_mem_orderedEuclidN m x_sp (fun j => Real.exp_pos (x j)) 0)
          (euclidSpatialVec a)
      · rfl

theorem osMultiTimeH_of_linearGrowth_spinorRot
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    ∀ (n : ℕ) (U : Geometry.PolarDecomposition.SU2) (α : Fin n → ι)
      (x_sp : Fin n → Fin 3 → ℝ) (τ : Fin (n - 1) → ℂ),
      osMultiTimeH_of_linearGrowth hOS hlg n α
          (fun i => euclidSpatialRot U (x_sp i)) τ =
        ∑ β : Fin n → ι,
          (∏ i : Fin n, osSpinorRotMatrix Rrep U (α i) (β i)) *
            osMultiTimeH_of_linearGrowth hOS hlg n β x_sp τ
  | 0, U, α, _, _ => by
      dsimp [osMultiTimeH_of_linearGrowth]
      rw [Finset.univ_unique, Finset.sum_singleton]
      have h_prod : (∏ i : Fin 0, osSpinorRotMatrix Rrep U (α i) ((default : Fin 0 → ι) i)) = 1 :=
        Finset.prod_eq_one (fun i _ => Fin.elim0 i)
      have h_eq : (default : Fin 0 → ι) = α := Subsingleton.elim _ _
      rw [h_prod, one_mul, h_eq]
  | m + 1, U, α, x_sp, τ => by
      dsimp only [osMultiTimeH_of_linearGrowth]
      split_ifs with hτ
      · have h_rhs_holo : DifferentiableOn ℂ
            (fun w : Fin m → ℂ =>
              ∑ β : Fin (m + 1) → ι,
                (∏ i : Fin (m + 1), osSpinorRotMatrix Rrep U (α i) (β i)) *
                  osDampedMultiTimeH hOS hlg m β x_sp w)
            (TubeDomain (osBox (Real.pi / 2))) := by
          intro w hw
          refine DifferentiableWithinAt.fun_sum fun β _ => ?_
          exact (differentiableWithinAt_const _).mul
            (osDampedMultiTimeH_holo hOS hlg m β x_sp w hw)
        have h_eq := osBox_eqOn_of_real_eq (by positivity : (0 : ℝ) < Real.pi / 2)
          (osDampedMultiTimeH_holo hOS hlg m α (fun i => euclidSpatialRot U (x_sp i)))
          h_rhs_holo
          (fun x => ?_) (fun k => complex_log_im_abs_lt_pi_div_two (hτ k))
        · rw [h_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_; ring
        · rw [osDampedMultiTimeH_real]
          have h_pts : osBuildPoints m (fun i => euclidSpatialRot U (x_sp i))
              (fun j => Real.exp (x j)) 0 =
              fun i => euclidRotApply U (su2Conj U)
                (osBuildPoints m x_sp (fun j => Real.exp (x j)) 0 i) := by
            ext i μ
            have h_decomp : ∀ (v : Fin 4 → ℝ),
                v = euclidTimeVec (v 0) + euclidSpatialVec (spatialPart v) := by
              intro v; ext ν; refine Fin.cases ?_ (fun j => ?_) ν
              · simp [euclidTimeVec, euclidSpatialVec]
              · simp [euclidTimeVec, euclidSpatialVec, spatialPart]
            have h_rot_vec : euclidRotApply U (su2Conj U)
                (osBuildPoints m x_sp (fun j => Real.exp (x j)) 0 i) =
                euclidTimeVec (osBuildPoints m x_sp (fun j => Real.exp (x j)) 0 i 0) +
                euclidSpatialVec (euclidSpatialRot U (x_sp i)) := by
              conv_lhs => rw [h_decomp (osBuildPoints m x_sp (fun j => Real.exp (x j)) 0 i)]
              rw [euclidRotApply_add, euclidRotApply_su2Conj_euclidTimeVec]
              have hsp : spatialPart (osBuildPoints m x_sp (fun j => Real.exp (x j)) 0 i) =
                  x_sp i := by
                ext j; simp [spatialPart, osBuildPoints]
              rw [hsp, euclidRotApply_su2Conj_euclidSpatialVec]
            rw [h_rot_vec]
            refine Fin.cases ?_ (fun ν => ?_) μ
            · simp [osBuildPoints_zero_coord, euclidTimeVec, euclidSpatialVec]
            · simp [osBuildPoints, euclidTimeVec, euclidSpatialVec]
          rw [h_pts]
          have h_rotN_eq : euclidRotN (m + 1) U (su2Conj U)
              (osBuildPoints m x_sp (fun j => Real.exp (x j)) 0) =
              fun i => euclidRotApply U (su2Conj U)
                (osBuildPoints m x_sp (fun j => Real.exp (x j)) 0 i) := by
            ext i μ; simp only [euclidRotN, euclidRotOfSU2_mulVec]
          have h_rot := hOS.os1_rotation (m + 1) U (su2Conj U) _
            (osBuildPoints_mem_orderedEuclidN m x_sp (fun j => Real.exp_pos (x j)) 0)
            (by
              rw [h_rotN_eq, ← h_pts]
              exact osBuildPoints_mem_orderedEuclidN m _ (fun j => Real.exp_pos (x j)) 0) α
          have h_rot' : 𝒮 (m + 1) α
              (fun i => euclidRotApply U (su2Conj U)
                (osBuildPoints m x_sp (fun j => Real.exp (x j)) 0 i)) =
              ∑ β : Fin (m + 1) → ι,
                (∏ i : Fin (m + 1), osSpinorRotMatrix Rrep U (α i) (β i)) *
                  𝒮 (m + 1) β (osBuildPoints m x_sp (fun j => Real.exp (x j)) 0) := by
            rw [← h_rotN_eq]
            simpa only [osSpinorRotMatrix] using h_rot
          rw [h_rot', Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [osDampedMultiTimeH_real]; ring
      · symm
        exact Finset.sum_eq_zero fun _ _ => mul_zero _

theorem exists_osMultiTimeH_of_linearGrowth_growth_bound
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    ∀ (n : ℕ), ∃ (C_n : ℝ) (M_n : ℕ), 0 ≤ C_n ∧
      ∀ (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ) (τ : Fin (n - 1) → ℂ),
        (∀ k : Fin (n - 1), 0 < (τ k).re) →
        ‖osMultiTimeH_of_linearGrowth hOS hlg n α x_sp τ‖ ≤
          C_n * ∏ k : Fin (n - 1), (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ M_n
  | 0 => by
      refine ⟨‖𝒮 0 Fin.elim0 0‖, 0, norm_nonneg _, fun α x_sp τ _ => ?_⟩
      dsimp [osMultiTimeH_of_linearGrowth]
      have hα : α = Fin.elim0 := Subsingleton.elim _ _
      have h_prod : (∏ k : Fin 0, (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ 0) = 1 :=
        Finset.prod_eq_one fun k _ => Fin.elim0 k
      rw [hα, h_prod, mul_one]
  | m + 1 => by
      let M := osLinearGrowthM hOS hlg
      obtain ⟨C_m, A_m, E_m, D_m, hCm, hAm, hEm, h_stage⟩ :=
        osDampedMultiTimeH_stage_bound hOS hlg m
      obtain ⟨K_m, hKm, h_def⟩ := exists_osThetaSeq_defect_geom m
      let B_base : ℝ := (2 : ℝ) ^ D_m * E_m ^ (m + 1)
      have hB_ge1 : 1 ≤ B_base :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hEm)
      have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
      let Q : ℕ := Nat.ceil (Real.log B_base / Real.log (4 / 3 : ℝ))
      have hB_le_pow : B_base ≤ (4 / 3 : ℝ) ^ Q := by
        have h1 : Real.log B_base ≤ Real.log (4 / 3 : ℝ) * (Q : ℝ) := by
          have hc :=
            (div_le_iff₀ hlog43_pos).mp (Nat.le_ceil (Real.log B_base / Real.log (4 / 3 : ℝ)))
          linarith
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (by linarith), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
          Real.rpow_natCast] at h2
        exact h2
      let C_n : ℝ := C_m * A_m ^ (m + 1) * (((m + 1).factorial : ℝ) ^ M) *
        ((8 / 3 : ℝ) * K_m) ^ Q
      let M_n : ℕ := 3 * M + 2 * Q
      refine ⟨C_n, M_n, by dsimp [C_n]; positivity, fun α x_sp τ hτ => ?_⟩
      have hτ' : ∀ k : Fin m, 0 < (τ k).re := hτ
      change ‖if _hτ : ∀ k : Fin m, 0 < (τ k).re then _ else 0‖ ≤ _
      rw [dite_eq_left hτ', norm_mul]
      let P_τ : ℝ := ∏ k : Fin m, (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ 2
      have h_one_le_prod : ∀ s : Finset (Fin m), 1 ≤ ∏ k ∈ s, (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ 2 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s' ha ih =>
          rw [Finset.prod_cons]
          have ha1 : 1 ≤ (1 + ((τ a).re)⁻¹ + ‖τ a‖) ^ 2 :=
            one_le_pow₀ (by have := hτ' a; linarith [inv_pos.mpr this, norm_nonneg (τ a)])
          exact one_le_mul_of_one_le_of_one_le ha1 ih
      have hP_ge1 : 1 ≤ P_τ := h_one_le_prod Finset.univ
      have h_margin : ∀ k : Fin m, P_τ⁻¹ ≤ Real.pi / 2 - |(Complex.log (τ k)).im| := by
        intro k
        have hk := hτ' k
        have hne : τ k ≠ 0 := fun h => by rw [h] at hk; simp at hk
        have h_cos_eq : Real.cos (Complex.log (τ k)).im = (τ k).re / ‖τ k‖ := by
          have hexp : (Complex.exp (Complex.log (τ k))).re = (τ k).re := by
            rw [Complex.exp_log hne]
          rw [Complex.exp_re, Complex.log_re, Real.exp_log (norm_pos_iff.mpr hne)] at hexp
          exact (eq_div_iff (norm_pos_iff.mpr hne).ne').mpr (by linarith)
        have h_cos_le : Real.cos (Complex.log (τ k)).im ≤
          Real.pi / 2 - |(Complex.log (τ k)).im| := by
          have h1 : Real.cos (Complex.log (τ k)).im =
              Real.sin (Real.pi / 2 - |(Complex.log (τ k)).im|) := by
            rw [Real.sin_pi_div_two_sub, Real.cos_abs]
          rw [h1]
          have hnn : 0 ≤ Real.pi / 2 - |(Complex.log (τ k)).im| :=
            (sub_pos.mpr (complex_log_im_abs_lt_pi_div_two hk)).le
          exact Real.sin_le hnn
        have h_term_le : (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ 2 ≤ P_τ := by
          dsimp [P_τ]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          exact le_mul_of_one_le_right (sq_nonneg _) (h_one_le_prod (Finset.univ.erase k))
        have h_norm_div : ‖τ k‖ / (τ k).re ≤ (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ 2 := by
          have hA : ‖τ k‖ ≤ 1 + ((τ k).re)⁻¹ + ‖τ k‖ := by linarith [inv_pos.mpr hk]
          have hB : ((τ k).re)⁻¹ ≤ 1 + ((τ k).re)⁻¹ + ‖τ k‖ := by linarith [norm_nonneg (τ k)]
          calc ‖τ k‖ / (τ k).re = ‖τ k‖ * ((τ k).re)⁻¹ := div_eq_mul_inv _ _
            _ ≤ (1 + ((τ k).re)⁻¹ + ‖τ k‖) * (1 + ((τ k).re)⁻¹ + ‖τ k‖) :=
                mul_le_mul hA hB (by positivity) (by positivity)
            _ = (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ 2 := (sq _).symm
        have h_inv_le : P_τ⁻¹ ≤ (τ k).re / ‖τ k‖ := by
          have hnorm_pos : 0 < ‖τ k‖ := norm_pos_iff.mpr hne
          have h1 : P_τ⁻¹ ≤ (‖τ k‖ / (τ k).re)⁻¹ :=
            inv_anti₀ (div_pos hnorm_pos hk) (h_norm_div.trans h_term_le)
          rwa [inv_div] at h1
        exact h_inv_le.trans (h_cos_eq ▸ h_cos_le)
      let p₀ : ℕ := Nat.ceil (Real.log (2 * K_m * P_τ) / Real.log (4 / 3 : ℝ))
      have h_pow_ge : 2 * K_m * P_τ ≤ (4 / 3 : ℝ) ^ p₀ := by
        have h1 : Real.log (2 * K_m * P_τ) ≤ Real.log (4 / 3 : ℝ) * (p₀ : ℝ) := by
          have hc :=
            (div_le_iff₀ hlog43_pos).mp (Nat.le_ceil (Real.log (2 * K_m *
              P_τ) / Real.log (4 / 3 : ℝ)))
          linarith
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
          Real.rpow_natCast] at h2
        exact h2
      have h_pow_le : (4 / 3 : ℝ) ^ p₀ ≤ (8 / 3 : ℝ) * K_m * P_τ := by
        have h_arg_nn : 0 ≤ Real.log (2 * K_m * P_τ) / Real.log (4 / 3 : ℝ) := by
          refine div_nonneg (Real.log_nonneg ?_) hlog43_pos.le
          have hKP : 1 ≤ K_m * P_τ := one_le_mul_of_one_le_of_one_le hKm hP_ge1
          linarith
        have h_ceil_lt : (p₀ : ℝ) < Real.log (2 * K_m * P_τ) / Real.log (4 / 3 : ℝ) + 1 :=
          Nat.ceil_lt_add_one h_arg_nn
        have h1 : Real.log (4 / 3 : ℝ) * (p₀ : ℝ) ≤
            Real.log (2 * K_m * P_τ) + Real.log (4 / 3 : ℝ) := by
          have hm := (mul_lt_mul_of_pos_right h_ceil_lt hlog43_pos).le
          rw [add_mul, div_mul_cancel₀ _ hlog43_pos.ne', one_mul] at hm
          linarith
        have h2 := Real.exp_le_exp.mpr h1
        rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3), Real.rpow_natCast,
          Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)] at h2
        linarith
      have h_in_box : (fun k => Complex.log (τ k)) ∈ TubeDomain (osBox (osThetaSeq m p₀)) := by
        intro k
        have h1 : K_m * (3 / 4 : ℝ) ^ p₀ ≤ (2 * P_τ)⁻¹ := by
          have hinv : (3 / 4 : ℝ) ^ p₀ = ((4 / 3 : ℝ) ^ p₀)⁻¹ := by
            rw [← inv_pow]; norm_num
          rw [hinv]
          have h2 : ((4 / 3 : ℝ) ^ p₀)⁻¹ ≤ (2 * K_m * P_τ)⁻¹ :=
            inv_anti₀ (by positivity) h_pow_ge
          calc K_m * ((4 / 3 : ℝ) ^ p₀)⁻¹
              ≤ K_m * (2 * K_m * P_τ)⁻¹ := mul_le_mul_of_nonneg_left h2 (by linarith)
            _ = (2 * P_τ)⁻¹ := by
                have hK_ne : K_m ≠ 0 := by linarith
                have hP_ne : P_τ ≠ 0 := by linarith
                field_simp [hK_ne, hP_ne]
        have h2 : (2 * P_τ)⁻¹ < P_τ⁻¹ :=
          inv_strictAnti₀ (by positivity) (by linarith)
        have h3 := h_def p₀
        have h4 := h_margin k
        linarith
      have h_Fd_bd := h_stage p₀ α x_sp (fun k => Complex.log (τ k)) h_in_box
      have h_B_pow : (2 : ℝ) ^ (D_m * p₀) * (E_m ^ p₀) ^ (m + 1) ≤
          ((8 / 3 : ℝ) * K_m) ^ Q * P_τ ^ Q := by
        have h_eq : (2 : ℝ) ^ (D_m * p₀) * (E_m ^ p₀) ^ (m + 1) = B_base ^ p₀ := by
          dsimp [B_base]; rw [mul_pow, pow_mul, ← pow_mul E_m, mul_comm p₀ (m + 1), pow_mul]
        rw [h_eq]
        calc B_base ^ p₀
            ≤ ((4 / 3 : ℝ) ^ Q) ^ p₀ := pow_le_pow_left₀ (by linarith) hB_le_pow p₀
          _ = ((4 / 3 : ℝ) ^ p₀) ^ Q := by rw [← pow_mul, ← pow_mul, mul_comm Q p₀]
          _ ≤ ((8 / 3 : ℝ) * K_m * P_τ) ^ Q := pow_le_pow_left₀ (by positivity) h_pow_le Q
          _ = ((8 / 3 : ℝ) * K_m) ^ Q * P_τ ^ Q := mul_pow _ _ Q
      have h_damp_inv : ‖(∏ k : Fin m, logTimeDamp (Complex.log (τ k)) ^ M)⁻¹‖ ≤
          ∏ k : Fin m, (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ (3 * M) := by
        rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
        refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
        rw [norm_pow, ← inv_pow, ← norm_inv]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_inv_logTimeDamp_log_le (hτ k)) M
        rwa [← pow_mul] at h1
      have h_Fd_le : ‖osDampedMultiTimeH hOS hlg m α x_sp (fun k => Complex.log (τ k))‖ ≤
          C_n * P_τ ^ Q := by
        calc ‖osDampedMultiTimeH hOS hlg m α x_sp (fun k => Complex.log (τ k))‖
            ≤ C_m * (2 : ℝ) ^ (D_m * p₀) * (A_m * E_m ^ p₀) ^ (m + 1) *
                (((m + 1).factorial : ℝ) ^ M) := h_Fd_bd
          _ = (C_m * A_m ^ (m + 1) * (((m + 1).factorial : ℝ) ^ M)) *
                ((2 : ℝ) ^ (D_m * p₀) * (E_m ^ p₀) ^ (m + 1)) := by rw [mul_pow]; ring
          _ ≤ (C_m * A_m ^ (m + 1) * (((m + 1).factorial : ℝ) ^ M)) *
                (((8 / 3 : ℝ) * K_m) ^ Q * P_τ ^ Q) :=
              mul_le_mul_of_nonneg_left h_B_pow (by positivity)
          _ = C_n * P_τ ^ Q := by dsimp [C_n]; ring
      have h_prod_combine : (∏ k : Fin m, (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ (3 * M)) * P_τ ^ Q =
          ∏ k : Fin m, (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ M_n := by
        dsimp [P_τ, M_n]
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← pow_mul, ← pow_add]
      calc ‖(∏ k : Fin m, logTimeDamp (Complex.log (τ k)) ^ M)⁻¹‖ *
            ‖osDampedMultiTimeH hOS hlg m α x_sp (fun k => Complex.log (τ k))‖
          ≤ (∏ k : Fin m, (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ (3 * M)) * (C_n * P_τ ^ Q) :=
            mul_le_mul h_damp_inv h_Fd_le (norm_nonneg _) (by
              exact Finset.prod_nonneg fun k _ => pow_nonneg (by
                have hk := hτ k; linarith [inv_pos.mpr hk, norm_nonneg (τ k)]) _)
        _ = C_n * ((∏ k : Fin m, (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ (3 * M)) * P_τ ^ Q) := by ring
        _ = C_n * ∏ k : Fin m, (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ M_n := by rw [h_prod_combine]

lemma cauchy_iteratedDeriv_norm_le {c : ℂ} {r M : ℝ} (hr : 0 < r) (_hM : 0 ≤ M)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball c r))
    (hbdd : ∀ z ∈ Metric.closedBall c r, ‖f z‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f c‖ ≤ M * (k.factorial : ℝ) / r ^ k := by
  let r_nn : NNReal := ⟨r, hr.le⟩
  have hP := hf.hasFPowerSeriesOnBall (by exact_mod_cast hr : (0 : NNReal) < r_nn)
  have h_coeff : (cauchyPowerSeries f c r k) (fun _ => 1) =
      ((k.factorial : ℂ)⁻¹) * iteratedDeriv k f c := by
    have h_fact := hP.factorial_smul (1 : ℂ) k
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul] at h_fact
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    change (cauchyPowerSeries f c (r_nn : ℝ) k) (fun _ => 1) = _
    rw [← h_fact, inv_mul_cancel_left₀ hfac]
  have h_norm_c : ‖(cauchyPowerSeries f c r k) (fun _ => 1)‖ ≤ M / r ^ k := by
    rw [cauchyPowerSeries_apply]
    simp only [one_div]
    have h_int : ‖∮ z in C(c, r), ((z - c) ^ (k + 1))⁻¹ * f z‖ ≤
        2 * Real.pi * r * (M / r ^ (k + 1)) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun z hz => ?_
      have hdist : ‖z - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hmem : z ∈ Metric.closedBall c r := by
        rw [Metric.mem_closedBall, dist_eq_norm, hdist]
      rw [norm_mul, norm_inv, norm_pow, hdist, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hbdd z hmem) (by positivity)
    have h_smul : ‖(2 * ↑Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_ofNat]
    have h_eq : ((2 * ↑Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(c, r), (z - c)⁻¹ ^ k • (z - c)⁻¹ • f z) =
        (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z in C(c, r), ((z - c) ^ (k + 1))⁻¹ * f z := by
      simp only [smul_eq_mul, ← mul_assoc]
      refine congrArg ((2 * ↑Real.pi * Complex.I : ℂ)⁻¹ * ·)
        (circleIntegral.integral_congr hr.le fun z _ => ?_)
      rw [pow_succ, mul_inv, inv_pow]
    rw [h_eq, norm_mul, h_smul]
    calc (2 * Real.pi)⁻¹ * ‖∮ z in C(c, r), ((z - c) ^ (k + 1))⁻¹ * f z‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (M / r ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left h_int (by positivity)
      _ = M / r ^ k := by
          rw [pow_succ]; field_simp [Real.pi_pos.ne', hr.ne']
  rw [h_coeff, norm_mul, norm_inv, Complex.norm_natCast] at h_norm_c
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc ‖iteratedDeriv k f c‖
      = (k.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f c‖) := by
        field_simp [hfac_pos.ne']
    _ ≤ (k.factorial : ℝ) * (M / r ^ k) := mul_le_mul_of_nonneg_left h_norm_c hfac_pos.le
    _ = M * (k.factorial : ℝ) / r ^ k := by ring

lemma uniform_ball_tendsto_zero_of_real_tendsto_zero
    {α : Type*} {S : Set α} {x₀ : ℝ} {θ M : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M)
    {g : ℕ → α → ℂ → ℂ}
    (h_holo : ∀ n, ∀ a ∈ S, DifferentiableOn ℂ (g n a) (Metric.ball (x₀ : ℂ) θ))
    (h_bdd : ∀ n, ∀ a ∈ S, ∀ z ∈ Metric.ball (x₀ : ℂ) θ, ‖g n a z‖ ≤ M)
    (h_real : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ S, ∀ x ∈ Set.Icc (x₀ - θ / 4) (x₀ + θ / 4),
      ‖g n a (x : ℂ)‖ ≤ ε) :
    ∀ z ∈ Metric.ball (x₀ : ℂ) θ,
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ S, ‖g n a z‖ ≤ ε := by
  have h_deriv_bd : ∀ k : ℕ, ∀ n, ∀ a ∈ S, ∀ x ∈ Set.Icc (x₀ - θ / 4) (x₀ + θ / 4),
      ‖iteratedDeriv k (g n a) (x : ℂ)‖ ≤ M * (k.factorial : ℝ) / (θ / 4) ^ k := by
    intro k n a ha x hx
    have hsub : Metric.closedBall (x : ℂ) (θ / 4) ⊆ Metric.ball (x₀ : ℂ) θ := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖w - (x : ℂ)‖ ≤ θ / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have h2 : ‖(x : ℂ) - (x₀ : ℂ)‖ ≤ θ / 4 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      calc ‖w - (x₀ : ℂ)‖ = ‖(w - (x : ℂ)) + ((x : ℂ) - (x₀ : ℂ))‖ := by ring_nf
        _ ≤ ‖w - (x : ℂ)‖ + ‖(x : ℂ) - (x₀ : ℂ)‖ := norm_add_le _ _
        _ < θ := by linarith
    refine cauchy_iteratedDeriv_norm_le (by positivity) hM
      ⟨(h_holo n a ha).mono (Metric.ball_subset_closedBall.trans hsub),
        (h_holo n a ha).continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)⟩
      (fun z hz => h_bdd n a ha z (hsub hz)) k
  have h_diff_iter : ∀ (n : ℕ) (a : α), a ∈ S → ∀ j : ℕ,
      DifferentiableOn ℂ (iteratedDeriv j (g n a)) (Metric.ball (x₀ : ℂ) θ) := by
    intro n a ha j
    induction j with
    | zero => simpa [iteratedDeriv_zero] using h_holo n a ha
    | succ j ihj => rw [iteratedDeriv_succ]; exact ihj.deriv Metric.isOpen_ball
  have h_ind : ∀ k : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ S,
      ∀ x ∈ Set.Icc (x₀ - (θ / 4) * (2⁻¹ : ℝ) ^ k) (x₀ + (θ / 4) * (2⁻¹ : ℝ) ^ k),
        ‖iteratedDeriv k (g n a) (x : ℂ)‖ ≤ ε := by
    intro k
    induction k with
    | zero =>
      intro ε hε
      obtain ⟨N, hN⟩ := h_real ε hε
      exact ⟨N, fun n hn a ha x hx => by simpa [iteratedDeriv_zero] using hN n hn a ha x (by
        simpa using hx)⟩
    | succ k ih =>
      intro ε hε
      let rk : ℝ := (θ / 4) * (2⁻¹ : ℝ) ^ k
      have hrk_pos : 0 < rk := by dsimp [rk]; positivity
      have hrk_le : rk ≤ θ / 4 := by
        dsimp [rk]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
      let B : ℝ := M * ((k + 2).factorial : ℝ) / (θ / 4) ^ (k + 2) + 1
      have hB_pos : 0 < B := by dsimp [B]; positivity
      let h : ℝ := min (rk / 2) (ε / (2 * B))
      have hh_pos : 0 < h := lt_min (half_pos hrk_pos) (by positivity)
      have hh_le_rk : h ≤ rk / 2 := min_le_left _ _
      have hh_le_eps : h ≤ ε / (2 * B) := min_le_right _ _
      obtain ⟨N, hN⟩ := ih (ε * h / 4) (by positivity)
      refine ⟨N, fun n hn a ha x hx => ?_⟩
      have hrk1 : (θ / 4) * (2⁻¹ : ℝ) ^ (k + 1) = rk / 2 := by
        dsimp [rk]; rw [pow_succ]; ring
      rw [hrk1] at hx
      have hx_in : x ∈ Set.Icc (x₀ - rk) (x₀ + rk) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hxh_in : x + h ∈ Set.Icc (x₀ - rk) (x₀ + rk) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      let φ : ℝ → ℂ := fun s =>
        iteratedDeriv k (g n a) (s : ℂ) -
          iteratedDeriv (k + 1) (g n a) (x : ℂ) * ((s - x : ℝ) : ℂ)
      have h_mvt : ‖φ (x + h) - φ x‖ ≤ (B * h) * ‖(x + h) - x‖ := by
        refine (convex_Icc x (x + h)).norm_image_sub_le_of_norm_deriv_le ?_ ?_
          (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
        · intro s hs
          have hs_ball : (s : ℂ) ∈ Metric.ball (x₀ : ℂ) θ := by
            rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, abs_lt]
            exact ⟨by linarith [hs.1, hx.1], by linarith [hs.2, hx.2]⟩
          have h_diff_k : DifferentiableAt ℂ (iteratedDeriv k (g n a)) (s : ℂ) :=
            (h_diff_iter n a ha k (s : ℂ) hs_ball).differentiableAt
              (Metric.isOpen_ball.mem_nhds hs_ball)
          have h1 : DifferentiableAt ℝ (fun t : ℝ => iteratedDeriv k (g n a) (t : ℂ)) s :=
            (h_diff_k.restrictScalars ℝ).comp s Complex.ofRealCLM.differentiableAt
          have h2 : DifferentiableAt ℝ
              (fun t : ℝ => iteratedDeriv (k + 1) (g n a) (x : ℂ) * ((t - x : ℝ) : ℂ)) s :=
            (differentiableAt_const _).mul
              (Complex.ofRealCLM.differentiableAt.comp s
                (differentiableAt_id.sub (differentiableAt_const x)))
          exact h1.sub h2
        · intro s hs
          have hs_in : s ∈ Set.Icc (x₀ - θ / 4) (x₀ + θ / 4) :=
            ⟨by linarith [hs.1, hx.1], by linarith [hs.2, hx.2]⟩
          have hs_ball : (s : ℂ) ∈ Metric.ball (x₀ : ℂ) θ := by
            rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, abs_lt]
            exact ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩
          have h_diff_k : DifferentiableAt ℂ (iteratedDeriv k (g n a)) (s : ℂ) :=
            (h_diff_iter n a ha k (s : ℂ) hs_ball).differentiableAt
              (Metric.isOpen_ball.mem_nhds hs_ball)
          have h_d1 : HasDerivAt (fun t : ℝ => iteratedDeriv k (g n a) (t : ℂ))
              (iteratedDeriv (k + 1) (g n a) (s : ℂ)) s := by
            rw [iteratedDeriv_succ]
            simpa using h_diff_k.hasDerivAt.comp_ofReal
          have h_d2 : HasDerivAt
              (fun t : ℝ => iteratedDeriv (k + 1) (g n a) (x : ℂ) * ((t - x : ℝ) : ℂ))
              (iteratedDeriv (k + 1) (g n a) (x : ℂ)) s := by
            have hd := ((hasDerivAt_id s).sub_const x).ofReal_comp
            simpa using hd.const_mul (iteratedDeriv (k + 1) (g n a) (x : ℂ))
          have h_sub_hd : HasDerivAt φ
              (iteratedDeriv (k + 1) (g n a) (s : ℂ) - iteratedDeriv (k + 1) (g n a) (x : ℂ)) s :=
            h_d1.sub h_d2
          rw [h_sub_hd.deriv]
          have h_mvt2 : ‖iteratedDeriv (k + 1) (g n a) (s : ℂ) -
              iteratedDeriv (k + 1) (g n a) (x : ℂ)‖ ≤ B * ‖s - x‖ := by
            refine (convex_Icc x s).norm_image_sub_le_of_norm_deriv_le
              (f := fun t : ℝ => iteratedDeriv (k + 1) (g n a) (t : ℂ)) ?_ ?_
              (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
            · intro t ht
              have ht_ball : (t : ℂ) ∈ Metric.ball (x₀ : ℂ) θ := by
                rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
                  Real.norm_eq_abs, abs_lt]
                exact ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hs.2, hx.2]⟩
              have hd_t : DifferentiableAt ℂ (iteratedDeriv (k + 1) (g n a)) (t : ℂ) :=
                (h_diff_iter n a ha (k + 1) (t : ℂ) ht_ball).differentiableAt
                  (Metric.isOpen_ball.mem_nhds ht_ball)
              exact (hd_t.restrictScalars ℝ).comp t Complex.ofRealCLM.differentiableAt
            · intro t ht
              have ht_in : t ∈ Set.Icc (x₀ - θ / 4) (x₀ + θ / 4) :=
                ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hs.2, hx.2]⟩
              have ht_ball : (t : ℂ) ∈ Metric.ball (x₀ : ℂ) θ := by
                rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
                  Real.norm_eq_abs, abs_lt]
                exact ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩
              have hd_t : DifferentiableAt ℂ (iteratedDeriv (k + 1) (g n a)) (t : ℂ) :=
                (h_diff_iter n a ha (k + 1) (t : ℂ) ht_ball).differentiableAt
                  (Metric.isOpen_ball.mem_nhds ht_ball)
              have h_hd : HasDerivAt (fun u : ℝ => iteratedDeriv (k + 1) (g n a) (u : ℂ))
                  (iteratedDeriv (k + 2) (g n a) (t : ℂ)) t := by
                simpa only [← iteratedDeriv_succ] using hd_t.hasDerivAt.comp_ofReal
              rw [h_hd.deriv]
              have hbd := h_deriv_bd (k + 2) n a ha t ht_in
              dsimp [B]; linarith
          have hsx : ‖s - x‖ ≤ h := by
            rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
          exact h_mvt2.trans (mul_le_mul_of_nonneg_left hsx hB_pos.le)
      have h_sub_eq : φ (x + h) - φ x =
          (iteratedDeriv k (g n a) ((x + h : ℝ) : ℂ) - iteratedDeriv k (g n a) (x : ℂ)) -
            iteratedDeriv (k + 1) (g n a) (x : ℂ) * (h : ℂ) := by
        dsimp [φ]; simp; ring
      rw [h_sub_eq, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hh_pos] at h_mvt
      have h_tri : ‖iteratedDeriv (k + 1) (g n a) (x : ℂ) * (h : ℂ)‖ ≤
          ‖iteratedDeriv k (g n a) ((x + h : ℝ) : ℂ)‖ +
            ‖iteratedDeriv k (g n a) (x : ℂ)‖ + B * h * h := by
        have h1 : iteratedDeriv (k + 1) (g n a) (x : ℂ) * (h : ℂ) =
            (iteratedDeriv k (g n a) ((x + h : ℝ) : ℂ) - iteratedDeriv k (g n a) (x : ℂ)) -
              ((iteratedDeriv k (g n a) ((x + h : ℝ) : ℂ) - iteratedDeriv k (g n a) (x : ℂ)) -
                iteratedDeriv (k + 1) (g n a) (x : ℂ) * (h : ℂ)) := by ring
        calc ‖iteratedDeriv (k + 1) (g n a) (x : ℂ) * (h : ℂ)‖
            = ‖(iteratedDeriv k (g n a) ((x + h : ℝ) : ℂ) - iteratedDeriv k (g n a) (x : ℂ)) -
                ((iteratedDeriv k (g n a) ((x + h : ℝ) : ℂ) - iteratedDeriv k (g n a) (x : ℂ)) -
                  iteratedDeriv (k + 1) (g n a) (x : ℂ) * (h : ℂ))‖ := congrArg norm h1
          _ ≤ ‖iteratedDeriv k (g n a) ((x + h : ℝ) : ℂ) - iteratedDeriv k (g n a) (x : ℂ)‖ +
                ‖(iteratedDeriv k (g n a) ((x + h : ℝ) : ℂ) - iteratedDeriv k (g n a) (x : ℂ)) -
                  iteratedDeriv (k + 1) (g n a) (x : ℂ) * (h : ℂ)‖ := norm_sub_le _ _
          _ ≤ (‖iteratedDeriv k (g n a) ((x + h : ℝ) : ℂ)‖ +
                ‖iteratedDeriv k (g n a) (x : ℂ)‖) + B * h * h :=
              add_le_add (norm_sub_le _ _) h_mvt
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos] at h_tri
      have h_k1 := hN n hn a ha (x + h) hxh_in
      have h_k2 := hN n hn a ha x hx_in
      have hBh : B * h ≤ ε / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * B)).mp hh_le_eps
        linarith
      have h_mul : ‖iteratedDeriv (k + 1) (g n a) (x : ℂ)‖ * h ≤ ε * h := by nlinarith
      exact le_of_mul_le_mul_right h_mul hh_pos
  intro z hz ε hε
  have hz_lt : ‖z - (x₀ : ℂ)‖ < θ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  let r : ℝ := (‖z - (x₀ : ℂ)‖ + θ) / 2
  have hr_gt : ‖z - (x₀ : ℂ)‖ < r := by dsimp [r]; linarith
  have hr_lt : r < θ := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr_gt
  let q : ℝ := ‖z - (x₀ : ℂ)‖ / r
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_lt1 : q < 1 := (div_lt_one hr_pos).mpr hr_gt
  have hlim : Tendsto (fun K : ℕ => M * q ^ K / (1 - q)) atTop (𝓝 (M * 0 / (1 - q))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).const_mul M).div_const (1 - q)
  rw [mul_zero, zero_div] at hlim
  rcases Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (ε / 2) (half_pos hε)) with ⟨K, hK⟩
  have h_tail_K : M * q ^ K / (1 - q) < ε / 2 := hK K le_rfl
  have h_fin_N : ∀ k ∈ Finset.range K, ∃ N_k : ℕ, ∀ n ≥ N_k, ∀ a ∈ S,
      ‖((k.factorial : ℂ)⁻¹ * iteratedDeriv k (g n a) (x₀ : ℂ)) * (z - (x₀ : ℂ)) ^ k‖ ≤
        ε / (2 * ((K : ℝ) + 1)) := by
    intro k _
    let denom : ℝ := (k.factorial : ℝ)⁻¹ * ‖z - (x₀ : ℂ)‖ ^ k + 1
    have hden_pos : 0 < denom := by dsimp [denom]; positivity
    obtain ⟨N_k, hNk⟩ := h_ind k (ε / (2 * ((K : ℝ) + 1) * denom)) (by positivity)
    refine ⟨N_k, fun n hn a ha => ?_⟩
    have hx0_in : x₀ ∈ Set.Icc (x₀ - (θ / 4) * (2⁻¹ : ℝ) ^ k) (x₀ + (θ / 4) * (2⁻¹ : ℝ) ^ k) := by
      have hnn : (0 : ℝ) ≤ (θ / 4) * (2⁻¹ : ℝ) ^ k := by positivity
      exact ⟨by linarith, by linarith⟩
    have h_bd := hNk n hn a ha x₀ hx0_in
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    have h_le_den : (k.factorial : ℝ)⁻¹ * ‖z - (x₀ : ℂ)‖ ^ k ≤ denom := by
      dsimp [denom]; linarith
    calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k (g n a) (x₀ : ℂ)‖ * ‖z - (x₀ : ℂ)‖ ^ k
        = ((k.factorial : ℝ)⁻¹ * ‖z - (x₀ : ℂ)‖ ^ k) * ‖iteratedDeriv k (g n a) (x₀ : ℂ)‖ := by ring
      _ ≤ denom * (ε / (2 * ((K : ℝ) + 1) * denom)) :=
          mul_le_mul h_le_den h_bd (norm_nonneg _) hden_pos.le
      _ = ε / (2 * ((K : ℝ) + 1)) := by field_simp [hden_pos.ne']
  classical
  let N_max : ℕ := (Finset.range K).sup fun k =>
    if hk : k ∈ Finset.range K then Classical.choose (h_fin_N k hk) else 0
  refine ⟨N_max, fun n hn a ha => ?_⟩
  have hsub_r : Metric.closedBall (x₀ : ℂ) r ⊆ Metric.ball (x₀ : ℂ) θ :=
    Metric.closedBall_subset_ball hr_lt
  have hdiff_r : DiffContOnCl ℂ (g n a) (Metric.ball (x₀ : ℂ) r) :=
    ⟨(h_holo n a ha).mono (Metric.ball_subset_closedBall.trans hsub_r),
      (h_holo n a ha).continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub_r)⟩
  let r_nn : NNReal := ⟨r, hr_pos.le⟩
  have hP := hdiff_r.hasFPowerSeriesOnBall (by exact_mod_cast hr_pos : (0 : NNReal) < r_nn)
  have hz_em : z - (x₀ : ℂ) ∈ Metric.eball (0 : ℂ) (r_nn : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
    exact hr_gt
  have h_sum := hP.hasSum hz_em
  have h_term : ∀ k : ℕ, (cauchyPowerSeries (g n a) (x₀ : ℂ) (r_nn : ℝ) k) (fun _ => z - (x₀ : ℂ)) =
      ((k.factorial : ℂ)⁻¹ * iteratedDeriv k (g n a) (x₀ : ℂ)) * (z - (x₀ : ℂ)) ^ k := by
    intro k
    have h_fact := hP.factorial_smul (z - (x₀ : ℂ)) k
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, smul_eq_mul] at h_fact
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    calc (cauchyPowerSeries (g n a) (x₀ : ℂ) (r_nn : ℝ) k) (fun _ => z - (x₀ : ℂ))
        = (k.factorial : ℂ)⁻¹ * ((k.factorial : ℂ) *
            (cauchyPowerSeries (g n a) (x₀ : ℂ) (r_nn : ℝ) k) (fun _ => z - (x₀ : ℂ))) := by
          rw [inv_mul_cancel_left₀ hfac]
      _ = (k.factorial : ℂ)⁻¹ * ((z - (x₀ : ℂ)) ^ k * iteratedDeriv k (g n a) (x₀ : ℂ)) := by
          rw [h_fact]
      _ = ((k.factorial : ℂ)⁻¹ * iteratedDeriv k (g n a) (x₀ : ℂ)) * (z - (x₀ : ℂ)) ^ k := by ring
  have h_add_eq : (x₀ : ℂ) + (z - (x₀ : ℂ)) = z := add_sub_cancel _ _
  rw [h_add_eq] at h_sum
  have h_sum' : HasSum (fun k : ℕ =>
      ((k.factorial : ℂ)⁻¹ * iteratedDeriv k (g n a) (x₀ : ℂ)) * (z - (x₀ : ℂ)) ^ k) (g n a z) := by
    simpa only [h_term] using h_sum
  have h_norm_term : ∀ k : ℕ,
      ‖((k.factorial : ℂ)⁻¹ * iteratedDeriv k (g n a) (x₀ : ℂ)) * (z - (x₀ : ℂ)) ^ k‖ ≤
        M * q ^ k := by
    intro k
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    have hcd := cauchy_iteratedDeriv_norm_le hr_pos hM hdiff_r
      (fun w hw => h_bdd n a ha w (hsub_r hw)) k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 : (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k (g n a) (x₀ : ℂ)‖ ≤ M / r ^ k := by
      calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k (g n a) (x₀ : ℂ)‖
          ≤ (k.factorial : ℝ)⁻¹ * (M * (k.factorial : ℝ) / r ^ k) :=
            mul_le_mul_of_nonneg_left hcd (by positivity)
        _ = M / r ^ k := by field_simp [hfac_pos.ne']
    calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k (g n a) (x₀ : ℂ)‖ * ‖z - (x₀ : ℂ)‖ ^ k
        ≤ (M / r ^ k) * ‖z - (x₀ : ℂ)‖ ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = M * q ^ k := by dsimp only [q]; rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  have h_summable_geom : Summable (fun k : ℕ => M * q ^ k) :=
    (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left M
  have h_norm_le_tsum : ‖g n a z‖ ≤
      ∑' k : ℕ, ‖((k.factorial : ℂ)⁻¹ * iteratedDeriv k (g n a) (x₀ : ℂ)) * (z - (x₀ : ℂ)) ^ k‖ :=
    h_sum'.tsum_eq ▸ norm_tsum_le_tsum_norm (h_summable_geom.of_nonneg_of_le
      (fun _ => norm_nonneg _) h_norm_term)
  have h_summable_n : Summable (fun k : ℕ =>
      ‖((k.factorial : ℂ)⁻¹ * iteratedDeriv k (g n a) (x₀ : ℂ)) * (z - (x₀ : ℂ)) ^ k‖) :=
    h_summable_geom.of_nonneg_of_le (fun _ => norm_nonneg _) h_norm_term
  rw [← h_summable_n.sum_add_tsum_nat_add K] at h_norm_le_tsum
  have h_head : ∑ k ∈ Finset.range K,
      ‖((k.factorial : ℂ)⁻¹ * iteratedDeriv k (g n a) (x₀ : ℂ)) * (z - (x₀ : ℂ)) ^ k‖ ≤ ε / 2 := by
    calc ∑ k ∈ Finset.range K,
          ‖((k.factorial : ℂ)⁻¹ * iteratedDeriv k (g n a) (x₀ : ℂ)) * (z - (x₀ : ℂ)) ^ k‖
        ≤ ∑ _k ∈ Finset.range K, (ε / (2 * ((K : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hle : Classical.choose (h_fin_N k hk) ≤ N_max := by
            have hsup := Finset.le_sup (f := fun j =>
              if hj : j ∈ Finset.range K then Classical.choose (h_fin_N j hj) else 0) hk
            simpa [N_max, hk] using hsup
          exact Classical.choose_spec (h_fin_N k hk) n (hle.trans hn) a ha
      _ = (K : ℝ) * (ε / (2 * ((K : ℝ) + 1))) := by simp
      _ ≤ ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by
          have hK_ne : (K : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hK_ne]
  have h_tail : ∑' k : ℕ,
      ‖(((k + K).factorial : ℂ)⁻¹ * iteratedDeriv (k + K) (g n a) (x₀ : ℂ)) *
        (z - (x₀ : ℂ)) ^ (k + K)‖ ≤ M * q ^ K / (1 - q) := by
    have h_s1 : Summable (fun k : ℕ => M * q ^ (k + K)) :=
      (summable_nat_add_iff K).mpr h_summable_geom
    have h_le : ∑' k : ℕ,
        ‖(((k + K).factorial : ℂ)⁻¹ * iteratedDeriv (k + K) (g n a) (x₀ : ℂ)) *
          (z - (x₀ : ℂ)) ^ (k + K)‖ ≤ ∑' k : ℕ, M * q ^ (k + K) :=
      ((summable_nat_add_iff K).mpr h_summable_n).tsum_le_tsum (fun k => h_norm_term (k + K)) h_s1
    have h_eq : ∑' k : ℕ, M * q ^ (k + K) = M * q ^ K / (1 - q) := by
      have h_rw : (fun k : ℕ => M * q ^ (k + K)) = fun k : ℕ => (M * q ^ K) * q ^ k := by
        ext k; rw [pow_add]; ring
      rw [h_rw, tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1, div_eq_mul_inv]
    linarith
  linarith

lemma tubeBox_tendsto_zero_of_real_tendsto_zero
    {m : ℕ} {θ M : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M)
    {F : ℕ → (Fin m → ℂ) → ℂ}
    (h_holo : ∀ n, DifferentiableOn ℂ (F n) (TubeDomain (osBox θ)))
    (h_bdd : ∀ n, ∀ w ∈ TubeDomain (osBox θ), ‖F n w‖ ≤ M)
    (h_real : ∀ R : ℝ, 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ x : Fin m → ℝ, (∀ i, |x i| ≤ R) → ‖F n (fun i => (x i : ℂ))‖ ≤ ε)
    (w₀ : Fin m → ℂ) (hw₀ : w₀ ∈ TubeDomain (osBox θ)) :
    Tendsto (fun n => F n w₀) atTop (𝓝 0) := by
  have h_step : ∀ j : ℕ, j ≤ m →
      ∀ R : ℝ, 0 < R → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        ∀ x : Fin m → ℝ, (∀ i, |x i| ≤ R) →
          ‖F n (fun i => if i.val < j then w₀ i else (x i : ℂ))‖ ≤ ε := by
    intro j
    induction j with
    | zero =>
      intro _ R hR ε hε
      obtain ⟨N, hN⟩ := h_real R hR ε hε
      exact ⟨N, fun n hn x hx => by simpa using hN n hn x hx⟩
    | succ j ih =>
      intro hj R hR ε hε
      let idx : Fin m := ⟨j, by omega⟩
      let x₀ : ℝ := (w₀ idx).re
      let R' : ℝ := max R (|x₀| + θ / 4)
      have hR' : 0 < R' := lt_of_lt_of_le hR (le_max_left _ _)
      let S : Set (Fin m → ℝ) := { x : Fin m → ℝ | ∀ i, |x i| ≤ R }
      let g : ℕ → (Fin m → ℝ) → ℂ → ℂ := fun n x ζ =>
        F n (fun i => if i.val < j then w₀ i else if i.val = j then ζ else (x i : ℂ))
      have h_g_holo : ∀ n, ∀ x ∈ S, DifferentiableOn ℂ (g n x) (Metric.ball (x₀ : ℂ) θ) := by
        intro n x _
        have h_emb : Differentiable ℂ (fun ζ : ℂ =>
            fun i : Fin m => if i.val < j then w₀ i else if i.val = j then ζ else (x i : ℂ)) :=
          differentiable_pi.mpr fun i => by
            split_ifs
            · exact differentiable_const _
            · exact differentiable_id
            · exact differentiable_const _
        refine (h_holo n).comp h_emb.differentiableOn fun ζ hζ i => ?_
        dsimp only
        split_ifs with h1 h2
        · exact hw₀ i
        · have hζ_lt : ‖ζ - (x₀ : ℂ)‖ < θ := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
          have h_im : |ζ.im| ≤ ‖ζ - (x₀ : ℂ)‖ := by
            simpa using Complex.abs_im_le_norm (ζ - (x₀ : ℂ))
          exact h_im.trans_lt hζ_lt
        · simp [hθ]
      have h_g_bdd : ∀ n, ∀ x ∈ S, ∀ ζ ∈ Metric.ball (x₀ : ℂ) θ, ‖g n x ζ‖ ≤ M := by
        intro n x _ ζ hζ
        refine h_bdd n _ fun i => ?_
        dsimp only
        split_ifs with h1 h2
        · exact hw₀ i
        · have hζ_lt : ‖ζ - (x₀ : ℂ)‖ < θ := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
          have h_im : |ζ.im| ≤ ‖ζ - (x₀ : ℂ)‖ := by
            simpa using Complex.abs_im_le_norm (ζ - (x₀ : ℂ))
          exact h_im.trans_lt hζ_lt
        · simp [hθ]
      have h_g_real : ∀ ε' > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S,
          ∀ t ∈ Set.Icc (x₀ - θ / 4) (x₀ + θ / 4), ‖g n x (t : ℂ)‖ ≤ ε' := by
        intro ε' hε'
        obtain ⟨N, hN⟩ := ih (by omega) R' hR' ε' hε'
        refine ⟨N, fun n hn x hx t ht => ?_⟩
        let x' : Fin m → ℝ := fun i => if i.val = j then t else x i
        have hx'_bd : ∀ i, |x' i| ≤ R' := by
          intro i
          dsimp [x']
          split_ifs
          · have ht_abs : |t| ≤ |x₀| + θ / 4 := by
              rw [abs_le]; constructor <;> linarith [ht.1, ht.2, le_abs_self x₀, neg_le_abs x₀]
            exact ht_abs.trans (le_max_right _ _)
          · exact (hx i).trans (le_max_left _ _)
        have h_eq : (fun i : Fin m => if i.val < j then w₀ i else
            if i.val = j then (t : ℂ) else (x i : ℂ)) =
            (fun i : Fin m => if i.val < j then w₀ i else (x' i : ℂ)) := by
          ext i; dsimp [x']; split_ifs <;> rfl
        dsimp only [g]
        rw [h_eq]
        exact hN n hn x' hx'_bd
      have hw_mem : w₀ idx ∈ Metric.ball (x₀ : ℂ) θ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h_eq : w₀ idx - (x₀ : ℂ) = ((w₀ idx).im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [x₀]
        rw [h_eq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        exact hw₀ idx
      obtain ⟨N, hN⟩ := uniform_ball_tendsto_zero_of_real_tendsto_zero (S := S) hθ hM
        h_g_holo h_g_bdd h_g_real (w₀ idx) hw_mem ε hε
      refine ⟨N, fun n hn x hx => ?_⟩
      have h_eq : (fun i : Fin m => if i.val < j + 1 then w₀ i else (x i : ℂ)) =
          (fun i : Fin m => if i.val <
            j then w₀ i else if i.val = j then w₀ idx else (x i : ℂ)) := by
        ext i
        split_ifs with h1 h2 h3
        · rfl
        · have hi : i = idx := Fin.ext h3; rw [hi]
        · omega
        · omega
        · omega
        · rfl
      rw [h_eq]
      exact hN n hn x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h_step m le_rfl 1 zero_lt_one (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right]
  have h1 := hN n hn 0 (fun _ => by simp)
  have h_eq : (fun i : Fin m => if i.val < m then w₀ i else ((0 : Fin m → ℝ) i : ℂ)) = w₀ := by
    ext i; rw [ite_eq_left i.isLt]
  rw [h_eq] at h1
  linarith

theorem continuousOn_osMultiTimeH_of_linearGrowth
    {Rrep : HolomorphicLorentzRep ι} {Sstr : StarStructure Rrep}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms Rrep Sstr η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮)
    (n : ℕ) (α : Fin n → ι) :
    ContinuousOn
      (fun p : (Fin n → Fin 3 → ℝ) × (Fin (n - 1) → ℂ) =>
        osMultiTimeH_of_linearGrowth hOS hlg n α p.1 p.2)
      (Set.univ ×ˢ {τ : Fin (n - 1) → ℂ | ∀ k, 0 < (τ k).re}) := by
  cases n with
  | zero => exact continuousOn_const
  | succ m =>
    let U : Set (Fin m → ℂ) := {τ : Fin m → ℂ | ∀ k, 0 < (τ k).re}
    let M := osLinearGrowthM hOS hlg
    have hU_open : IsOpen U := by
      have h_eq : U = ⋂ k : Fin m, {τ : Fin m → ℂ | 0 < (τ k).re} := by ext τ; simp [U]
      rw [h_eq]
      exact isOpen_iInter_of_finite fun k =>
        isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply k))
    have h_log_cont : ContinuousOn (fun τ : Fin m → ℂ => fun k => Complex.log (τ k)) U :=
      continuousOn_pi.mpr fun k => fun τ hτ =>
        ((Complex.differentiableAt_log (Or.inl (hτ k))).continuousAt).comp_continuousWithinAt
          (g := Complex.log) (f := fun x : Fin m → ℂ => x k) (continuous_apply k).continuousWithinAt
    have h_damp_cont : ContinuousOn
        (fun p : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℂ) =>
          (∏ k : Fin m, logTimeDamp (Complex.log (p.2 k)) ^ M)⁻¹) (Set.univ ×ˢ U) := by
      refine ContinuousOn.inv₀ ?_ fun p hp =>
        Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero M (logTimeDamp_log_ne_zero (hp.2 k))
      refine continuousOn_finsetProd Finset.univ fun k _ => ?_
      have h_log_k : ContinuousOn
          (fun p : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℂ) => Complex.log (p.2 k))
          (Set.univ ×ˢ U) :=
        (continuous_apply k).continuousOn.comp
          (h_log_cont.comp (s := Set.univ ×ˢ U) continuous_snd.continuousOn fun p hp => hp.2)
          (fun _ _ => Set.mem_univ _)
      exact (differentiableOn_logTimeDamp.continuousOn.comp (s := Set.univ ×ˢ U) h_log_k
        fun p hp => complex_log_im_abs_lt_pi_div_two (hp.2 k)).pow M
    have h_Fd_cont : ContinuousOn
        (fun p : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℂ) =>
          osDampedMultiTimeH hOS hlg m α p.1 p.2)
        (Set.univ ×ˢ TubeDomain (osBox (Real.pi / 2))) := by
      intro ⟨x₀, w₀⟩ ⟨_, hw₀⟩
      have h_cover : ∃ p : ℕ, w₀ ∈ TubeDomain (osBox (osThetaSeq m p)) := by
        by_cases hm : m = 0
        · subst hm; exact ⟨0, fun i => Fin.elim0 i⟩
        · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
            ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
          let θ_max : ℝ := Finset.sup' Finset.univ hne fun i => |(w₀ i).im|
          have h_lt : θ_max < Real.pi / 2 := (Finset.sup'_lt_iff hne).mpr fun i _ => hw₀ i
          obtain ⟨p, hp⟩ := exists_osThetaSeq_gt m h_lt
          exact ⟨p, fun i => lt_of_le_of_lt
            (Finset.le_sup' (fun j => |(w₀ j).im|) (Finset.mem_univ i)) hp⟩
      obtain ⟨p, hp⟩ := h_cover
      obtain ⟨C_m, A_m, E_m, D_m, hCm, hAm, hEm, h_stage⟩ :=
        osDampedMultiTimeH_stage_bound hOS hlg m
      let θ : ℝ := osThetaSeq m p
      have hθ_pos : 0 < θ := osThetaSeq_pos m p
      let B_p : ℝ := C_m * (2 : ℝ) ^ (D_m * p) * (A_m * E_m ^ p) ^ (m + 1) *
        (((m + 1).factorial : ℝ) ^ M)
      have hBp_nn : 0 ≤ B_p := by dsimp [B_p]; positivity
      have h_open_T : IsOpen (TubeDomain (osBox (d := m) θ)) := isOpen_TubeDomain (isOpen_osBox θ)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp h_open_T w₀ hp
      have h_lip2 : ∀ (x_sp : Fin (m + 1) → Fin 3 → ℝ) (w : Fin m → ℂ),
          ‖w - w₀‖ < r / 4 →
          ‖osDampedMultiTimeH hOS hlg m α x_sp w -
            osDampedMultiTimeH hOS hlg m α x_sp w₀‖ ≤
            (8 * B_p / r) * ‖w - w₀‖ := by
        intro x_sp w hw
        by_cases hww : w = w₀
        · subst hww; simp
        · have hnw_pos : 0 < ‖w - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hww)
          let ρ : ℝ := (r / 2) / ‖w - w₀‖
          have hρ_gt2 : 2 < ρ := by dsimp [ρ]; rw [lt_div_iff₀ hnw_pos]; linarith
          let g_seg : ℂ → ℂ := fun ζ =>
            osDampedMultiTimeH hOS hlg m α x_sp (w₀ + ζ • (w - w₀))
          have h_in_ball' : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ, w₀ + ζ • (w - w₀) ∈ Metric.ball w₀ r := by
            intro ζ hζ
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
            have hζρ : ‖ζ‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hζ
            calc ‖ζ‖ * ‖w - w₀‖ < ρ * ‖w - w₀‖ := mul_lt_mul_of_pos_right hζρ hnw_pos
              _ = r / 2 := div_mul_cancel₀ _ hnw_pos.ne'
              _ < r := by linarith
          have h_g_holo' : DifferentiableOn ℂ g_seg (Metric.ball (0 : ℂ) ρ) := by
            have h_aff : Differentiable ℂ (fun ζ : ℂ => w₀ + ζ • (w - w₀)) :=
              (differentiable_const w₀).add (differentiable_id.smul_const (w - w₀))
            exact (osDampedMultiTimeH_holo hOS hlg m α x_sp).comp h_aff.differentiableOn
              fun ζ hζ i => lt_trans (hr_sub (h_in_ball' ζ hζ) i) (osThetaSeq_lt_pi_div_two m p)
          have h_g_bdd' : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ, ‖g_seg ζ‖ ≤ B_p :=
            fun ζ hζ => h_stage p α x_sp _ (hr_sub (h_in_ball' ζ hζ))
          have h_mvt' : ‖g_seg 1 - g_seg 0‖ ≤ (B_p / (ρ / 4)) * ‖(1 : ℝ) - 0‖ := by
            refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
              (f := fun t : ℝ => g_seg (t : ℂ)) ?_ ?_ (Set.left_mem_Icc.mpr zero_le_one)
              (Set.right_mem_Icc.mpr zero_le_one)
            · intro t ht
              have htρ : (t : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
                rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg ht.1]; linarith [ht.2]
              exact (((h_g_holo' (t : ℂ) htρ).differentiableAt
                (Metric.isOpen_ball.mem_nhds htρ)).restrictScalars ℝ).comp t
                Complex.ofRealCLM.differentiableAt
            · intro t ht
              have hsub_cb : Metric.closedBall (t : ℂ) (ρ / 4) ⊆ Metric.ball (0 : ℂ) ρ := by
                intro z hz
                rw [Metric.mem_ball, dist_zero_right]
                have h1 : ‖z - (t : ℂ)‖ ≤ ρ / 4 := by
                  simpa [Metric.mem_closedBall, dist_eq_norm] using hz
                have h2 : ‖(t : ℂ)‖ ≤ 1 := by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
                calc ‖z‖ = ‖(z - (t : ℂ)) + (t : ℂ)‖ := by ring_nf
                  _ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
                  _ < ρ := by linarith
              have hd_t : DifferentiableAt ℂ g_seg (t : ℂ) :=
                (h_g_holo' (t : ℂ) (hsub_cb (Metric.mem_closedBall_self (by
                  linarith)))).differentiableAt
                  (Metric.isOpen_ball.mem_nhds (hsub_cb (Metric.mem_closedBall_self (by linarith))))
              rw [hd_t.hasDerivAt.comp_ofReal.deriv]
              have hcd := cauchy_iteratedDeriv_norm_le (c := (t : ℂ)) (r :=
                ρ / 4) (by linarith) hBp_nn
                ⟨h_g_holo'.mono (Metric.ball_subset_closedBall.trans hsub_cb),
                  h_g_holo'.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub_cb)⟩
                (fun z hz => h_g_bdd' z (hsub_cb hz)) 1
              simpa [iteratedDeriv_one] using hcd
          have hg1 : g_seg 1 = osDampedMultiTimeH hOS hlg m α x_sp w := by
            dsimp [g_seg]; simp
          have hg0 : g_seg 0 = osDampedMultiTimeH hOS hlg m α x_sp w₀ := by
            dsimp [g_seg]; simp
          rw [hg1, hg0, sub_zero, norm_one, mul_one] at h_mvt'
          have h_eq : B_p / (ρ / 4) = (8 * B_p / r) * ‖w - w₀‖ := by
            dsimp [ρ]; field_simp [hr_pos.ne', hnw_pos.ne']; ring
          rwa [h_eq] at h_mvt'
      have h_x_cont : ContinuousAt (fun x_sp => osDampedMultiTimeH hOS hlg m α x_sp w₀) x₀
        := by
        rw [ContinuousAt, tendsto_iff_seq_tendsto]
        intro seq hseq
        have h_sub_pi : TubeDomain (osBox (d := m) θ) ⊆ TubeDomain (osBox (d := m) (Real.pi / 2)) :=
          fun z hz i => lt_trans (hz i) (osThetaSeq_lt_pi_div_two m p)
        have h_diff_tendsto : Tendsto (fun k =>
            osDampedMultiTimeH hOS hlg m α (seq k) w₀ -
              osDampedMultiTimeH hOS hlg m α x₀ w₀) atTop (𝓝 0) := by
          refine tubeBox_tendsto_zero_of_real_tendsto_zero hθ_pos (by positivity : (0 : ℝ) ≤
            2 * B_p)
            (fun k => ((osDampedMultiTimeH_holo hOS hlg m α (seq k)).mono h_sub_pi).sub
              ((osDampedMultiTimeH_holo hOS hlg m α x₀).mono h_sub_pi))
            (fun k w hw => by
              calc ‖osDampedMultiTimeH hOS hlg m α (seq k) w -
                    osDampedMultiTimeH hOS hlg m α x₀ w‖
                  ≤ ‖osDampedMultiTimeH hOS hlg m α (seq k) w‖ +
                      ‖osDampedMultiTimeH hOS hlg m α x₀ w‖ := norm_sub_le _ _
                _ ≤ B_p + B_p := add_le_add (h_stage p α (seq k) w hw) (h_stage p α x₀ w hw)
                _ = 2 * B_p := by ring)
            (fun R hR ε hε => ?_) w₀ hp
          let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-R) R
          have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
          let Ψ : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℝ) → ℂ := fun q =>
            (∏ j : Fin m, logTimeDamp (q.2 j : ℂ) ^ M) *
              𝒮 (m + 1) α (osBuildPoints m q.1 (fun j => Real.exp (q.2 j)) 0)
          have hΨ_cont : Continuous Ψ := by
            have h_d : Continuous (fun q : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℝ) =>
                ∏ j : Fin m, logTimeDamp (q.2 j : ℂ) ^ M) :=
              continuous_finsetProd Finset.univ fun j _ =>
                ((differentiableOn_logTimeDamp.continuousOn.comp_continuous
                  (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)))
                  fun _ => by simp [Real.pi_pos]).pow M
            have h_pts : Continuous (fun q : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℝ) =>
                osBuildPoints m q.1 (fun j => Real.exp (q.2 j)) 0) := by
              refine continuous_pi fun i => continuous_pi fun μ => ?_
              refine Fin.cases ?_ (fun ν => ?_) μ
              · simp only [osBuildPoints_zero_coord]
                have h_sum : Continuous (fun q : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℝ) =>
                    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val),
                      Real.exp (q.2 j)) :=
                  continuous_finsetSum _ fun j _ =>
                    Real.continuous_exp.comp ((continuous_apply j).comp continuous_snd)
                exact continuous_const.add h_sum
              · simp only [osBuildPoints]
                exact (continuous_apply ν).comp ((continuous_apply i).comp continuous_fst)
            exact h_d.mul ((hOS.os0_smooth (m + 1) α).continuousOn.comp_continuous h_pts
              fun q => osBuildPoints_mem_orderedEuclidN m q.1 (fun j => Real.exp_pos (q.2 j)) 0)
          have h_unif : ∃ δ > 0, ∀ x_sp : Fin (m + 1) → Fin 3 → ℝ, dist x_sp x₀ < δ →
              ∀ y ∈ K, ‖Ψ (x_sp, y) - Ψ (x₀, y)‖ < ε := by
            have h_open : IsOpen { q : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℝ) |
                ‖Ψ q - Ψ (x₀, q.2)‖ < ε } :=
              isOpen_lt ((hΨ_cont.sub (hΨ_cont.comp (continuous_const.prodMk continuous_snd))).norm)
                continuous_const
            have h_sub : ({x₀} : Set (Fin (m + 1) → Fin 3 → ℝ)) ×ˢ K ⊆
                { q | ‖Ψ q - Ψ (x₀, q.2)‖ < ε } := by
              rintro ⟨x1, y⟩ ⟨hx1, _⟩
              rw [Set.mem_singleton_iff] at hx1; subst hx1; simpa using hε
            obtain ⟨U1, V1, hU1, _, hx0_U1, hK_V1, hUV⟩ :=
              generalized_tube_lemma isCompact_singleton hK_comp h_open h_sub
            obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU1 x₀ (hx0_U1 rfl)
            exact ⟨δ, hδ, fun x_sp hx y hy => hUV ⟨hδ_sub hx, hK_V1 hy⟩⟩
          obtain ⟨δ, hδ, h_unif_bd⟩ := h_unif
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseq) δ hδ
          refine ⟨N, fun k hk y hy => ?_⟩
          have hyK : y ∈ K := fun i _ => abs_le.mp (hy i)
          dsimp only [Pi.sub_apply]
          rw [osDampedMultiTimeH_real, osDampedMultiTimeH_real]
          exact (h_unif_bd (seq k) (hN k hk) y hyK).le
        exact tendsto_sub_nhds_zero_iff.mp h_diff_tendsto
      refine ContinuousAt.continuousWithinAt ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, h_x_bd⟩ := Metric.continuousAt_iff.mp h_x_cont (ε / 2) (half_pos hε)
      let L : ℝ := 8 * B_p / r + 1
      have hL_pos : 0 < L := by dsimp [L]; positivity
      let δ : ℝ := min δ₁ (min (r / 4) (ε / (2 * L)))
      have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min (by positivity) (by positivity))
      refine ⟨δ, hδ_pos, fun ⟨x_sp, w⟩ hdist => ?_⟩
      have hx_d : dist x_sp x₀ < δ₁ :=
        (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
      have hw_d : ‖w - w₀‖ < r / 4 := by
        rw [← dist_eq_norm]
        exact (le_max_right _ _).trans_lt
          (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hw_d2 : ‖w - w₀‖ < ε / (2 * L) := by
        rw [← dist_eq_norm]
        exact (le_max_right _ _).trans_lt
          (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have h1 := h_lip2 x_sp w hw_d
      have h2 := h_x_bd hx_d
      rw [dist_eq_norm] at h2 ⊢
      have h3 : (8 * B_p / r) * ‖w - w₀‖ < ε / 2 := by
        have h_lt : L * ‖w - w₀‖ < ε / 2 := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp hw_d2
          linarith
        have h_le : (8 * B_p / r) * ‖w - w₀‖ ≤ L * ‖w - w₀‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
        linarith
      calc ‖osDampedMultiTimeH hOS hlg m α x_sp w -
            osDampedMultiTimeH hOS hlg m α x₀ w₀‖
          = ‖(osDampedMultiTimeH hOS hlg m α x_sp w -
              osDampedMultiTimeH hOS hlg m α x_sp w₀) +
              (osDampedMultiTimeH hOS hlg m α x_sp w₀ -
              osDampedMultiTimeH hOS hlg m α x₀ w₀)‖ := by ring_nf
        _ ≤ ‖osDampedMultiTimeH hOS hlg m α x_sp w -
              osDampedMultiTimeH hOS hlg m α x_sp w₀‖ +
            ‖osDampedMultiTimeH hOS hlg m α x_sp w₀ -
              osDampedMultiTimeH hOS hlg m α x₀ w₀‖ := norm_add_le _ _
        _ < ε := by linarith
    have h_comp : ContinuousOn
        (fun p : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℂ) =>
          osDampedMultiTimeH hOS hlg m α p.1 (fun k => Complex.log (p.2 k)))
        (Set.univ ×ˢ U) := by
      have h_arg_cont : ContinuousOn
          (fun p : (Fin (m + 1) → Fin 3 → ℝ) × (Fin m → ℂ) =>
            (p.1, fun k => Complex.log (p.2 k)))
          (Set.univ ×ˢ U) :=
        continuous_fst.continuousOn.prodMk
          (h_log_cont.comp (s := Set.univ ×ˢ U) continuous_snd.continuousOn fun p hp => hp.2)
      exact h_Fd_cont.comp h_arg_cont
        fun p hp => ⟨trivial, fun k => complex_log_im_abs_lt_pi_div_two (hp.2 k)⟩
    exact (h_damp_cont.mul h_comp).congr fun p hp => by
      have hp' : ∀ k : Fin m, 0 < (p.2 k).re := hp.2
      change (if _hτ : ∀ k : Fin m, 0 < (p.2 k).re then _ else 0) = _
      rw [dite_eq_left hp']
      rfl

end Phase2MultiTimeOfLinearGrowth

end Phase2Theme6

end QFT
