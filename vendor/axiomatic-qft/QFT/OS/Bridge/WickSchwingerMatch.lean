import QFT.OS.Vacuum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import QFT.OS.Bridge.SL2CKAKDecomp

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace Convolution
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem coneVladimirov_H_wickEmbedN_eq_schwinger
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (hP : PoincareCovariant R (osReconstructedWightmanFamily_of_data hOS D_mt))
    (n : ℕ) (α : Fin n → ι) {y : Fin n → Fin 4 → ℝ} (hy : y ∈ orderedEuclidN n) :
    let W := osReconstructedWightmanFamily_of_data hOS D_mt
    let hspec := osReconstructed_spectrumCondition_of_poincare hOS D_mt hP
    𝒮 n α y = (coneVladimirovTubeExtension R W hspec hP).H n α (wickEmbedN n y) := by
  intro W hspec
  let E_cone := coneVladimirovTubeExtension R W hspec hP
  have hE_growth : OSTubeGrowthBound E_cone.H :=
    coneVladimirov_ostubeGrowthBound R W hspec hP
  obtain ⟨C_H, M_c, N_c, hCH, hE_bd⟩ := hE_growth n α
  let C_n := (D_mt.growth_bound n).choose
  let M_n := (D_mt.growth_bound n).choose_spec.choose
  have hCn : 0 ≤ C_n :=
    (D_mt.growth_bound n).choose_spec.choose_spec.1
  have h_os_bd :=
    (D_mt.growth_bound n).choose_spec.choose_spec.2
  have hv_ut : unit_time_vector ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
  have hE_diff : DifferentiableOn ℂ (E_cone.H n α) (forward_tube_n n) :=
    ((forward_tube_n_isOpen n).analyticOn_iff_analyticOnNhd.mp
      (E_cone.analytic n α)).differentiableOn
  let d_0 : Fin n → Fin 4 → ℝ := tubeImDir n unit_time_vector
  have h_bdy_one_int : ∀ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      ∫ x : Fin n → Fin 4 → ℝ,
        (E_cone.H n α (tubeBoundaryLine n x unit_time_vector 1) -
          osMultiTimeBoundaryH hOS D_mt n α x 1) * f x = 0 := by
    intro f
    let z_s : (Fin n → Fin 4 → ℝ) → ℂ → (Fin n → Fin 4 → ℂ) :=
      fun x s i μ => (x i μ : ℂ) + Complex.I * s * ((d_0 i μ : ℝ) : ℂ)
    let K_fn : (Fin n → Fin 4 → ℝ) → ℂ → ℂ := fun x s =>
      E_cone.H n α (z_s x s) -
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (fun i => z_s x s i 0)
    let g_rhp : ℂ → ℂ := fun s =>
      if 0 < s.re then ∫ x : Fin n → Fin 4 → ℝ, K_fn x s * f x else 0
    have hz_eq_tbl : ∀ (x : Fin n → Fin 4 → ℝ) (s : ℂ),
        z_s x s = tubeBoundaryLine n (x - s.im • d_0) unit_time_vector s.re := by
      intro x s
      ext i μ
      dsimp [z_s, tubeBoundaryLine, d_0, tubeImDir]
      conv_lhs => rw [← Complex.re_add_im s]
      push_cast
      have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
      linear_combination (s.im : ℂ) * (i.val : ℂ) * (unit_time_vector μ : ℂ) * hI2
    have hz_mem_ft : ∀ (x : Fin n → Fin 4 → ℝ) {s : ℂ}, 0 < s.re →
        z_s x s ∈ forward_tube_n n := by
      intro x s hs
      rw [hz_eq_tbl]
      exact tubeBoundaryLine_mem_forward_tube n _ unit_time_vector hv_ut hs
    have hz0_eq_os : ∀ (x : Fin n → Fin 4 → ℝ) (s : ℂ),
        (fun i => z_s x s i 0) = osTimeZIm n (x - s.im • d_0) (s.re • osUnitTimeDir n) := by
      intro x s
      ext i
      dsimp [z_s, osTimeZIm, d_0, tubeImDir, unit_time_vector, osUnitTimeDir]
      conv_lhs => rw [← Complex.re_add_im s]
      push_cast
      have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
      linear_combination (s.im : ℂ) * (i.val : ℂ) * hI2
    have hz0_mem_os : ∀ (x : Fin n → Fin 4 → ℝ) {s : ℂ}, 0 < s.re →
        (fun i => z_s x s i 0) ∈ osTimeOrderedC n := by
      intro x s hs
      rw [hz0_eq_os]
      exact osTimeZIm_mem_osTimeOrderedC _ (smul_osUnitTimeDir_mem_osTimeOrderedR n hs)
    have hK_shift : ∀ (x' : Fin n → Fin 4 → ℝ) (s : ℂ),
        K_fn (x' + s.im • d_0) s =
          E_cone.H n α (tubeBoundaryLine n x' unit_time_vector s.re) -
            osMultiTimeBoundaryH hOS D_mt n α x' s.re := by
      intro x' s
      have h_sp : (fun i => spatialPart ((x' + s.im • d_0) i)) = fun i => spatialPart (x' i) := by
        ext i j
        simp [d_0, tubeImDir, unit_time_vector, spatialPart]
      dsimp only [K_fn]
      rw [hz0_eq_os, hz_eq_tbl, add_sub_cancel_right, h_sp]
      rfl
    let M_tot : ℕ := max M_c ((n - 1) * M_n)
    have hK_bd_ball : ∀ {s₀ : ℂ}, 0 < s₀.re →
        let r₀ := s₀.re / 4
        ∃ B_s : ℝ, 0 ≤ B_s ∧ ∀ (x : Fin n → Fin 4 → ℝ) {s : ℂ},
          s ∈ Metric.ball s₀ (2 * r₀) →
          ‖K_fn x s‖ ≤ B_s * (1 + ‖x‖) ^ M_tot := by
      intro s₀ hs₀ r₀
      let R_im : ℝ := |s₀.im| + 2 * r₀ + 1
      let u_min : ℝ := s₀.re / 2
      have hu_min_pos : 0 < u_min := half_pos hs₀
      let B_1 : ℝ := C_H * ((1 + (‖s₀‖ + 2 * r₀) * ‖d_0‖) ^ M_c) *
        ((1 + u_min⁻¹) ^ (n - 1)) ^ N_c
      let B_2 : ℝ := C_n * ((1 + u_min⁻¹) * (2 * (1 + (‖s₀‖ + 2 * r₀) * ‖d_0‖))) ^
        ((n - 1) * M_n)
      refine ⟨B_1 + B_2, by dsimp [B_1, B_2]; positivity, fun x s hs_ball => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hs_ball
      have hs_re_gt : u_min ≤ s.re := by
        have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa using Complex.abs_re_le_norm (s - s₀)
        have h2 := (abs_lt.mp (h1.trans_lt hs_ball)).1
        dsimp [u_min, r₀] at h2 ⊢
        linarith
      have hs_pos : 0 < s.re := lt_of_lt_of_le hu_min_pos hs_re_gt
      have hs_norm : ‖s‖ ≤ ‖s₀‖ + 2 * r₀ := by
        have h1 : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by simpa using norm_add_le (s - s₀) s₀
        linarith
      have h_zs_norm : 1 + ‖z_s x s‖ ≤ (1 + (‖s₀‖ + 2 * r₀) * ‖d_0‖) * (1 + ‖x‖) := by
        have h_zn : ‖z_s x s‖ ≤ ‖x‖ + ‖s‖ * ‖d_0‖ := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_
          dsimp [z_s]
          calc ‖(x i μ : ℂ) + Complex.I * s * (d_0 i μ : ℂ)‖
              ≤ ‖(x i μ : ℂ)‖ + ‖Complex.I * s * (d_0 i μ : ℂ)‖ := norm_add_le _ _
            _ = ‖x i μ‖ + ‖s‖ * ‖d_0 i μ‖ := by
                rw [Complex.norm_real, norm_mul, norm_mul, Complex.norm_I, one_mul,
                    Complex.norm_real]
            _ ≤ ‖x‖ + ‖s‖ * ‖d_0‖ :=
                add_le_add ((norm_le_pi_norm (x i) μ).trans (norm_le_pi_norm x i))
                  (mul_le_mul_of_nonneg_left
                    ((norm_le_pi_norm (d_0 i) μ).trans (norm_le_pi_norm d_0 i)) (norm_nonneg s))
        have hs_d0 : ‖s‖ * ‖d_0‖ ≤ (‖s₀‖ + 2 * r₀) * ‖d_0‖ :=
          mul_le_mul_of_nonneg_right hs_norm (norm_nonneg d_0)
        have h_prod_nn : 0 ≤ ((‖s₀‖ + 2 * r₀) * ‖d_0‖) * ‖x‖ :=
          mul_nonneg (mul_nonneg (by positivity) (norm_nonneg d_0)) (norm_nonneg x)
        linarith
      have h_cone_gap : tubeGapFactor n (z_s x s) ≤ (1 + u_min⁻¹) ^ (n - 1) := by
        rw [hz_eq_tbl]
        unfold tubeGapFactor
        calc ∏ k : Fin (n - 1),
              (1 + (coneGap (diff_im n
                (tubeBoundaryLine n (x - s.im • d_0) unit_time_vector s.re)
                ⟨k.val, fin_sub_one_lt k⟩ (fin_sub_one_succ_lt k)))⁻¹)
            ≤ ∏ _k : Fin (n - 1), (1 + u_min⁻¹) := by
              refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
              · have hv_k : diff_im n (tubeBoundaryLine n (x - s.im • d_0) unit_time_vector s.re)
                    ⟨k.val, fin_sub_one_lt k⟩ (fin_sub_one_succ_lt k) ∈ forward_light_cone :=
                  tubeBoundaryLine_mem_forward_tube n (x - s.im • d_0) unit_time_vector
                    hv_ut hs_pos ⟨k.val, fin_sub_one_lt k⟩ (fin_sub_one_succ_lt k)
                have hc := coneGap_pos _ hv_k
                positivity
              · have h_di : diff_im n (tubeBoundaryLine n (x - s.im • d_0) unit_time_vector s.re)
                    ⟨k.val, fin_sub_one_lt k⟩ (fin_sub_one_succ_lt k) =
                    s.re • unit_time_vector := by
                  ext μ
                  dsimp [diff_im, diff_z, tubeBoundaryLine, unit_time_vector]
                  (fin_cases μ <;> simp); ring
                have h_cg1 : coneGap unit_time_vector = 1 := by
                  simp [coneGap, unit_time_vector]
                rw [h_di, coneGap_smul_of_nonneg hs_pos.le, h_cg1, mul_one]
                gcongr
          _ = (1 + u_min⁻¹) ^ (n - 1) := by rw [Finset.prod_const, Finset.card_fin]
      have h_os_gap : osTimeGapFactor n (fun i => z_s x s i 0) ≤ (1 + u_min⁻¹) ^ (n - 1) := by
        rw [hz0_eq_os]
        unfold osTimeGapFactor
        calc ∏ k : Fin (n - 1),
              (1 + ((osTimeZIm n (x - s.im • d_0) (s.re • osUnitTimeDir n)
                ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im -
              (osTimeZIm n (x - s.im • d_0) (s.re • osUnitTimeDir n)
                ⟨k.val, fin_sub_one_lt k⟩).im)⁻¹)
            ≤ ∏ _k : Fin (n - 1), (1 + u_min⁻¹) := by
              refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
              · have hk := sub_pos.mpr (osTimeZIm_mem_osTimeOrderedC (x - s.im • d_0)
                  (smul_osUnitTimeDir_mem_osTimeOrderedR n hs_pos) k)
                positivity
              · have h_df : (osTimeZIm n (x - s.im • d_0) (s.re • osUnitTimeDir n)
                    ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im -
                  (osTimeZIm n (x - s.im • d_0) (s.re • osUnitTimeDir n)
                    ⟨k.val, fin_sub_one_lt k⟩).im = s.re := by
                  dsimp [osTimeZIm, osUnitTimeDir]
                  push_cast
                  simp
                  ring
                rw [h_df]
                gcongr
          _ = (1 + u_min⁻¹) ^ (n - 1) := by rw [Finset.prod_const, Finset.card_fin]
      have h1 : ‖E_cone.H n α (z_s x s)‖ ≤ B_1 * (1 + ‖x‖) ^ M_tot := by
        have hb := hE_bd _ (hz_mem_ft x hs_pos)
        have hp1 : (1 + ‖z_s x s‖) ^ M_c ≤
            (1 + (‖s₀‖ + 2 * r₀) * ‖d_0‖) ^ M_c * (1 + ‖x‖) ^ M_c :=
          (pow_le_pow_left₀ (by positivity) h_zs_norm M_c).trans_eq (mul_pow _ _ M_c)
        have hp2 : (tubeGapFactor n (z_s x s)) ^ N_c ≤ ((1 + u_min⁻¹) ^ (n - 1)) ^ N_c :=
          pow_le_pow_left₀ (tubeGapFactor_nonneg (hz_mem_ft x hs_pos)) h_cone_gap N_c
        have h_pow_tot : (1 + ‖x‖) ^ M_c ≤ (1 + ‖x‖) ^ M_tot :=
          pow_le_pow_right₀ (by linarith [norm_nonneg x]) (le_max_left _ _)
        calc ‖E_cone.H n α (z_s x s)‖
            ≤ C_H * ((1 + (‖s₀‖ + 2 * r₀) * ‖d_0‖) ^ M_c * (1 + ‖x‖) ^ M_c) *
                ((1 + u_min⁻¹) ^ (n - 1)) ^ N_c :=
              hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp1 hCH) hp2
                (pow_nonneg (tubeGapFactor_nonneg (hz_mem_ft x hs_pos)) N_c) (by positivity))
          _ = B_1 * (1 + ‖x‖) ^ M_c := by dsimp [B_1]; ring
          _ ≤ B_1 * (1 + ‖x‖) ^ M_tot :=
              mul_le_mul_of_nonneg_left h_pow_tot (by dsimp [B_1]; positivity)
      have h2 : ‖osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (fun i => z_s x s i 0)‖ ≤ B_2 * (1 + ‖x‖) ^ M_tot := by
        have hb := norm_osMultiTimeTubeH_le hOS D_mt h_os_bd α
          (fun i => spatialPart (x i)) (hz0_mem_os x hs_pos)
        have hz0_norm : ‖fun i => z_s x s i 0‖ ≤ ‖z_s x s‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
            (norm_le_pi_norm (z_s x s i) 0).trans (norm_le_pi_norm (z_s x s) i)
        have h_poly_base : 1 + 2 * ‖fun i => z_s x s i 0‖ ≤
            (2 * (1 + (‖s₀‖ + 2 * r₀) * ‖d_0‖)) * (1 + ‖x‖) := by
          linarith [h_zs_norm, hz0_norm, norm_nonneg x]
        have h_poly_le : osTimePolyFactor n (fun i => z_s x s i 0) ≤
            ((1 + u_min⁻¹) * (2 * (1 + (‖s₀‖ + 2 * r₀) * ‖d_0‖))) ^ (n - 1) *
              (1 + ‖x‖) ^ (n - 1) := by
          have hp_n := (pow_le_pow_left₀ (by positivity) h_poly_base (n - 1)).trans_eq
            (mul_pow _ _ _)
          calc osTimePolyFactor n (fun i => z_s x s i 0)
              ≤ osTimeGapFactor n (fun i => z_s x s i 0) *
                  (1 + 2 * ‖fun i => z_s x s i 0‖) ^ (n - 1) :=
                osTimePolyFactor_le_gap_mul_norm (hz0_mem_os x hs_pos)
            _ ≤ (1 + u_min⁻¹) ^ (n - 1) *
                  ((2 * (1 + (‖s₀‖ + 2 * r₀) * ‖d_0‖)) ^ (n - 1) * (1 + ‖x‖) ^ (n - 1)) :=
                mul_le_mul h_os_gap hp_n (by positivity) (by positivity)
            _ = ((1 + u_min⁻¹) * (2 * (1 + (‖s₀‖ + 2 * r₀) * ‖d_0‖))) ^ (n - 1) *
                  (1 + ‖x‖) ^ (n - 1) := by rw [← mul_assoc, ← mul_pow]
        have hp2 := pow_le_pow_left₀ (osTimePolyFactor_nonneg (hz0_mem_os x hs_pos)) h_poly_le M_n
        rw [mul_pow, ← pow_mul, ← pow_mul] at hp2
        have h_pow_tot : (1 + ‖x‖) ^ ((n - 1) * M_n) ≤ (1 + ‖x‖) ^ M_tot :=
          pow_le_pow_right₀ (by linarith [norm_nonneg x]) (le_max_right _ _)
        calc ‖osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (fun i => z_s x s i 0)‖
            ≤ C_n * (((1 + u_min⁻¹) * (2 * (1 + (‖s₀‖ + 2 * r₀) * ‖d_0‖))) ^ ((n - 1) * M_n) *
                (1 + ‖x‖) ^ ((n - 1) * M_n)) := hb.trans (mul_le_mul_of_nonneg_left hp2 hCn)
          _ = B_2 * (1 + ‖x‖) ^ ((n - 1) * M_n) := by dsimp [B_2]; ring
          _ ≤ B_2 * (1 + ‖x‖) ^ M_tot :=
              mul_le_mul_of_nonneg_left h_pow_tot (by dsimp [B_2]; positivity)
      calc ‖K_fn x s‖
          ≤ ‖E_cone.H n α (z_s x s)‖ +
              ‖osMultiTimeTubeH hOS D_mt n α
                (fun i => spatialPart (x i)) (fun i => z_s x s i 0)‖ := norm_sub_le _ _
        _ ≤ B_1 * (1 + ‖x‖) ^ M_tot + B_2 * (1 + ‖x‖) ^ M_tot := add_le_add h1 h2
        _ = (B_1 + B_2) * (1 + ‖x‖) ^ M_tot := by ring
    have hK_diff_s : ∀ x : Fin n → Fin 4 → ℝ,
        DifferentiableOn ℂ (K_fn x) {s : ℂ | 0 < s.re} := by
      intro x
      let L_z : ℂ →L[ℂ] (Fin n → Fin 4 → ℂ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun s i μ => Complex.I * s * (d_0 i μ : ℂ)
            map_add' := fun a b => by ext i μ; simp only [Pi.add_apply]; ring
            map_smul' := fun c a => by
              ext i μ; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
      have hz_diff : Differentiable ℂ (z_s x) := by
        have h_eq : z_s x = fun s => (fun i μ => (x i μ : ℂ)) + L_z s := by
          ext s i μ; rfl
        rw [h_eq]
        exact (differentiable_const _).add L_z.differentiable
      let L_t : ℂ →L[ℂ] (Fin n → ℂ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun s i => Complex.I * s * (d_0 i 0 : ℂ)
            map_add' := fun a b => by ext i; simp only [Pi.add_apply]; ring
            map_smul' := fun c a => by
              ext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
      have ht_diff : Differentiable ℂ (fun s => fun i => z_s x s i 0) := by
        have h_eq : (fun s => fun i => z_s x s i 0) =
            fun s => (fun i => (x i 0 : ℂ)) + L_t s := by
          ext s i; rfl
        rw [h_eq]
        exact (differentiable_const _).add L_t.differentiable
      exact (hE_diff.comp hz_diff.differentiableOn (fun s hs => hz_mem_ft x hs)).sub
        ((differentiableOn_osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i))).comp ht_diff.differentiableOn
            (fun s hs => hz0_mem_os x hs))
    have hK_cont_x : ∀ {s : ℂ}, 0 < s.re → Continuous (fun x => K_fn x s) := by
      intro s hs
      have hc1 : Continuous (fun x => z_s x s) :=
        continuous_pi fun i => continuous_pi fun μ =>
          (Complex.continuous_ofReal.comp
            ((continuous_apply μ).comp (continuous_apply i))).add continuous_const
      have hc2 : Continuous (fun x : Fin n → Fin 4 → ℝ => fun i => spatialPart (x i)) :=
        continuous_pi fun i => continuous_pi fun j =>
          (continuous_apply j.succ).comp (continuous_apply i)
      have hc3 : Continuous (fun x : Fin n → Fin 4 → ℝ => fun i => z_s x s i 0) :=
        continuous_pi fun i =>
          (Complex.continuous_ofReal.comp
            ((continuous_apply (0 : Fin 4)).comp (continuous_apply i))).add continuous_const
      exact (hE_diff.continuousOn.comp_continuous hc1 (fun x => hz_mem_ft x hs)).sub
        ((continuousOn_osMultiTimeTubeH hOS D_mt n α).comp_continuous
          (hc2.prodMk hc3) (fun x => ⟨trivial, hz0_mem_os x hs⟩))
    have hg_holo : DifferentiableOn ℂ g_rhp {s : ℂ | 0 < s.re} := by
      intro s₀ hs₀
      change 0 < s₀.re at hs₀
      let r₀ : ℝ := s₀.re / 4
      have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
      obtain ⟨B_s, hBs_nn, hBs_bd⟩ := hK_bd_ball hs₀
      let r₁ : ℝ := r₀ / 2
      have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
      have h_nhds : Metric.ball s₀ r₁ ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hr₁_pos
      have h_ev_g : g_rhp =ᶠ[𝓝 s₀]
          fun s => ∫ x : Fin n → Fin 4 → ℝ, K_fn x s * f x := by
        filter_upwards [h_nhds] with s hs_b
        rw [Metric.mem_ball, dist_eq_norm] at hs_b
        have h_re : |s.re - s₀.re| < r₁ := by
          rw [← Complex.sub_re]
          exact (Complex.abs_re_le_norm (s - s₀)).trans_lt hs_b
        have hs_pos : 0 < s.re := by
          have h1 := (abs_lt.mp h_re).1
          dsimp [r₁, r₀] at h1
          linarith
        exact ite_eq_left hs_pos
      have h_int_at : HasDerivAt
          (fun s : ℂ => ∫ x : Fin n → Fin 4 → ℝ, K_fn x s * f x)
          (∫ x : Fin n → Fin 4 → ℝ, deriv (K_fn x) s₀ * f x) s₀ := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ)
          (F := fun s x => K_fn x s * f x)
          (F' := fun s x => deriv (K_fn x) s * f x)
          (bound := fun x => (B_s / r₁) * ((1 + ‖x‖) ^ M_tot * ‖f x‖))
          h_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
        · filter_upwards [h_nhds] with s hs_b
          rw [Metric.mem_ball, dist_eq_norm] at hs_b
          have h_re : |s.re - s₀.re| < r₁ := by
            rw [← Complex.sub_re]
            exact (Complex.abs_re_le_norm (s - s₀)).trans_lt hs_b
          have hs_pos : 0 < s.re := by
            have h1 := (abs_lt.mp h_re).1
            dsimp [r₁, r₀] at h1
            linarith
          exact ((hK_cont_x hs_pos).mul f.continuous).aestronglyMeasurable
        · refine ((integrable_one_add_norm_pow_mul_schwartz n M_tot f).const_mul B_s).mono'
            ((hK_cont_x hs₀).mul f.continuous).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => ?_)
          rw [norm_mul]
          calc ‖K_fn x s₀‖ * ‖f x‖
              ≤ (B_s * (1 + ‖x‖) ^ M_tot) * ‖f x‖ :=
                mul_le_mul_of_nonneg_right
                  (hBs_bd x (Metric.mem_ball_self (by linarith))) (norm_nonneg _)
            _ = B_s * ((1 + ‖x‖) ^ M_tot * ‖f x‖) := by ring
        · let eps_q : ℕ → ℝ := fun k => (r₁ / 2) / ((k : ℝ) + 1)
          have heps_pos : ∀ k, 0 < eps_q k := fun k => by dsimp [eps_q]; positivity
          have heps_tend : Tendsto eps_q atTop (𝓝 0) := by
            have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa [eps_q, div_eq_mul_inv] using h1.const_mul (r₁ / 2)
          have h_meas_d : AEStronglyMeasurable (fun x => deriv (K_fn x) s₀) volume := by
            refine aestronglyMeasurable_of_tendsto_ae atTop
              (f := fun k x => ((eps_q k : ℂ))⁻¹ * (K_fn x (s₀ + eps_q k) - K_fn x s₀))
              (fun k => ?_) (Filter.Eventually.of_forall fun x => ?_)
            · have hs_k : 0 < (s₀ + (eps_q k : ℂ)).re := by
                simp only [Complex.add_re, Complex.ofReal_re]
                linarith [heps_pos k]
              exact (continuous_const.mul
                ((hK_cont_x hs_k).sub (hK_cont_x hs₀))).aestronglyMeasurable
            · have hd_at : HasDerivAt (K_fn x) (deriv (K_fn x) s₀) s₀ :=
                ((hK_diff_s x).differentiableAt
                  ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀)).hasDerivAt
              have hc_tend : Tendsto (fun k : ℕ => (eps_q k : ℂ)) atTop (𝓝[≠] (0 : ℂ)) :=
                tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                  (by simpa [Function.comp_def] using
                    (Complex.continuous_ofReal.tendsto 0).comp heps_tend)
                  (Filter.Eventually.of_forall fun k =>
                    Complex.ofReal_ne_zero.mpr (heps_pos k).ne')
              exact (hd_at.tendsto_slope_zero.comp hc_tend).congr (fun k => by
                dsimp [Function.comp_def])
          exact h_meas_d.mul f.continuous.aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun x s hs_b => ?_
          rw [Metric.mem_ball, dist_eq_norm] at hs_b
          have h_sub_2r : Metric.ball s r₀ ⊆ Metric.ball s₀ (2 * r₀) := by
            intro w hw
            rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
            have h_tri : ‖w - s₀‖ ≤ ‖w - s‖ + ‖s - s₀‖ := by
              simpa using norm_add_le (w - s) (s - s₀)
            dsimp [r₁] at hs_b
            linarith
          have h_re_sub : Metric.ball s r₀ ⊆ {w : ℂ | 0 < w.re} := by
            intro w hw
            have hw2 := h_sub_2r hw
            rw [Metric.mem_ball, dist_eq_norm] at hw2
            have h1 : |w.re - s₀.re| < 2 * r₀ := by
              rw [← Complex.sub_re]
              exact (Complex.abs_re_le_norm (w - s₀)).trans_lt hw2
            have h2 := (abs_lt.mp h1).1
            change 0 < w.re
            dsimp [r₀] at h2
            linarith
          have h_dc : DiffContOnCl ℂ (K_fn x) (Metric.ball s r₁) := by
            have h_diff_r₀ : DifferentiableOn ℂ (K_fn x) (Metric.ball s r₀) :=
              (hK_diff_s x).mono h_re_sub
            have h_cl : closure (Metric.ball s r₁) ⊆ Metric.ball s r₀ :=
              Metric.closure_ball_subset_closedBall.trans
                (Metric.closedBall_subset_ball (by dsimp [r₁]; linarith))
            exact ⟨h_diff_r₀.mono (Metric.ball_subset_ball (by dsimp [r₁]; linarith)),
              h_diff_r₀.continuousOn.mono h_cl⟩
          have h_sph : ∀ w ∈ Metric.sphere s r₁, ‖K_fn x w‖ ≤ B_s * (1 + ‖x‖) ^ M_tot := by
            intro w hw
            have hw_n : dist w s = r₁ := Metric.mem_sphere.mp hw
            exact hBs_bd x (h_sub_2r (Metric.mem_ball.mpr (by dsimp [r₁] at hw_n; linarith)))
          have h_cau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr₁_pos h_dc h_sph
          rw [norm_mul]
          calc ‖deriv (K_fn x) s‖ * ‖f x‖
              ≤ (B_s * (1 + ‖x‖) ^ M_tot / r₁) * ‖f x‖ :=
                mul_le_mul_of_nonneg_right h_cau (norm_nonneg _)
            _ = (B_s / r₁) * ((1 + ‖x‖) ^ M_tot * ‖f x‖) := by ring
        · exact (integrable_one_add_norm_pow_mul_schwartz n M_tot f).const_mul (B_s / r₁)
        · refine Filter.Eventually.of_forall fun x s hs_b => ?_
          rw [Metric.mem_ball, dist_eq_norm] at hs_b
          have h_re : |s.re - s₀.re| < r₁ := by
            rw [← Complex.sub_re]
            exact (Complex.abs_re_le_norm (s - s₀)).trans_lt hs_b
          have hs_pos : 0 < s.re := by
            have h1 := (abs_lt.mp h_re).1
            dsimp [r₁, r₀] at h1
            linarith
          exact (((hK_diff_s x).differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
              hs_pos)).hasDerivAt).mul_const (f x)
      exact (h_int_at.congr_of_eventuallyEq h_ev_g).differentiableAt.differentiableWithinAt
    have hg_cont : ContinuousOn g_rhp rightHalfPlane := by
      intro s₀ hs₀
      change 0 ≤ s₀.re at hs₀
      rcases eq_or_lt_of_le hs₀ with hs₀_zero | hs₀_pos
      · rw [Metric.continuousWithinAt_iff]
        have hg_s0 : g_rhp s₀ = 0 := ite_eq_right (by linarith)
        rw [hg_s0]
        intro ε hε
        let B_im : ℝ := (|s₀.im| + 1) * ‖d_0‖
        have hB_im_nn : 0 ≤ B_im := by dsimp [B_im]; positivity
        let P_int := (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower
        let S_cone : ℕ → ℝ := fun j =>
          let gj := ((schwartzDirDerivCLM n (-d_0))^[j]) f
          C_H * (1 + (n : ℝ) * ‖unit_time_vector‖) ^ M_c *
            (1 + (coneGap unit_time_vector)⁻¹) ^ ((n - 1) * N_c) *
            ((2 * (1 + B_im)) ^ (M_c + P_int) * 6 * schwartzPolyWeightConst n M_c *
              (SchwartzMap.seminorm ℝ 0 0 gj +
                SchwartzMap.seminorm ℝ P_int 0 gj +
                SchwartzMap.seminorm ℝ (M_c + P_int) 0 gj))
        let S_os : ℕ → ℝ := fun j =>
          let gj := ((schwartzDirDerivCLM n (-d_0))^[j]) f
          C_n * (4 * ((n : ℝ) + 1)) ^ ((n - 1) * M_n) *
            ((2 * (1 + B_im)) ^ ((n - 1) * M_n + P_int) * 6 *
              schwartzPolyWeightConst n ((n - 1) * M_n) *
              (SchwartzMap.seminorm ℝ 0 0 gj +
                SchwartzMap.seminorm ℝ P_int 0 gj +
                SchwartzMap.seminorm ℝ ((n - 1) * M_n + P_int) 0 gj))
        let L_tot : ℝ := Distribution.odeLipschitzBound ((n - 1) * N_c) S_cone +
          Distribution.odeLipschitzBound ((n - 1) * M_n) S_os + 1
        have hL_pos : 0 < L_tot := by
          have h1 : 0 ≤ Distribution.odeLipschitzBound ((n - 1) * N_c) S_cone :=
            Distribution.odeLipschitzBound_nonneg _ (fun j => by
              dsimp [S_cone]
              have hcg := coneGap_pos _ hv_ut
              exact mul_nonneg (mul_nonneg (mul_nonneg hCH (by positivity)) (by positivity))
                (mul_nonneg (mul_nonneg (by positivity) (schwartzPolyWeightConst_nonneg n M_c))
                  (add_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
                    (apply_nonneg _ _))))
          have h2 : 0 ≤ Distribution.odeLipschitzBound ((n - 1) * M_n) S_os :=
            Distribution.odeLipschitzBound_nonneg _ (fun j => by
              dsimp [S_os]
              exact mul_nonneg (mul_nonneg hCn (by positivity))
                (mul_nonneg (mul_nonneg (by positivity)
                  (schwartzPolyWeightConst_nonneg n ((n - 1) * M_n)))
                  (add_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
                    (apply_nonneg _ _))))
          dsimp [L_tot]
          linarith
        let δ : ℝ := min (1 / 2) (ε / L_tot)
        refine ⟨δ, lt_min (by norm_num) (div_pos hε hL_pos), fun s hs_rhp hs_dist => ?_⟩
        rw [dist_zero_right]
        by_cases hs_pos : 0 < s.re
        · rw [dist_eq_norm] at hs_dist
          have hs_re_lt : s.re < δ := by
            have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
              simpa using Complex.abs_re_le_norm (s - s₀)
            have h2 := (abs_le.mp h1).2
            linarith
          have hs_ioc : s.re ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
            ⟨hs_pos, hs_re_lt.le.trans (min_le_left _ _)⟩
          have hs_im_le : |s.im| ≤ |s₀.im| + 1 := by
            have h1 : |s.im - s₀.im| ≤ ‖s - s₀‖ := by
              simpa using Complex.abs_im_le_norm (s - s₀)
            have h2 : |s.im| ≤ |s.im - s₀.im| + |s₀.im| := by
              simpa using abs_add_le (s.im - s₀.im) s₀.im
            have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
            linarith
          let v0 : Fin n → Fin 4 → ℝ := -(s.im • d_0)
          have hv0_le : ‖v0‖ ≤ B_im := by
            dsimp [v0, B_im]
            rw [norm_neg, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hs_im_le (norm_nonneg d_0)
          let f_s := schwartzTranslateN n v0 f
          have hg_s_eq : g_rhp s =
              (∫ x', E_cone.H n α (tubeBoundaryLine n x' unit_time_vector s.re) * f_s x') -
                (∫ x', osMultiTimeBoundaryH hOS D_mt n α x' s.re * f_s x') := by
            dsimp [g_rhp]
            rw [ite_eq_left hs_pos]
            have h_tr := MeasureTheory.integral_add_right_eq_self (μ := volume)
              (fun x : Fin n → Fin 4 → ℝ => K_fn x s * f x) (s.im • d_0)
            rw [← h_tr]
            have h_pt : (fun x' : Fin n → Fin 4 → ℝ =>
                K_fn (x' + s.im • d_0) s * f (x' + s.im • d_0)) =
                fun x' => E_cone.H n α (tubeBoundaryLine n x' unit_time_vector s.re) * f_s x' -
                  osMultiTimeBoundaryH hOS D_mt n α x' s.re * f_s x' := by
              ext x'
              rw [hK_shift, sub_mul]
              have hf_eq : f (x' + s.im • d_0) = f_s x' := by
                dsimp [f_s, v0]
                rw [schwartzTranslateN_apply, sub_neg_eq_add]
              rw [hf_eq]
            have h_ft0 : zImPoint n 0 (s.re • tubeImDir n unit_time_vector) ∈
                forward_tube_n n := by
              rw [← tubeBoundaryLine_eq_zImPoint]
              exact tubeBoundaryLine_mem_forward_tube n 0 unit_time_vector hv_ut hs_pos
            have hi1 := integrable_zImPoint_mul_schwartz (E_cone.analytic n α) hCH hE_bd h_ft0 f_s
            have hi1' : Integrable
                (fun x' => E_cone.H n α (tubeBoundaryLine n x' unit_time_vector s.re) * f_s x')
                volume := by
              refine hi1.congr (Filter.Eventually.of_forall fun x' => ?_)
              dsimp only
              rw [tubeBoundaryLine_eq_zImPoint]
            have hi2 := integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α
              (smul_osUnitTimeDir_mem_osTimeOrderedR n hs_pos) f_s
            have hi2' : Integrable
                (fun x' => osMultiTimeBoundaryH hOS D_mt n α x' s.re * f_s x') volume := by
              dsimp [osMultiTimeBoundaryH]
              exact hi2
            rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (congrFun h_pt))]
            exact MeasureTheory.integral_sub hi1' hi2'
          rw [hg_s_eq]
          have h_bdy_cone : Tendsto
              (fun t : ℝ => ∫ x', E_cone.H n α
                (tubeBoundaryLine n x' unit_time_vector t) * f_s x')
              (𝓝[>] 0) (𝓝 (W n α f_s)) :=
            E_cone.boundary n α f_s unit_time_vector hv_ut
          have h_r1 := norm_sub_tubeRayIterIntegral_limit_le (E_cone.analytic n α) hCH hE_bd hv_ut
            f_s h_bdy_cone hs_ioc
          have h_r2 := norm_sub_osReconstructedVal_le hOS D_mt n α f_s hs_ioc
          have h_c1_le : ∀ j : ℕ, tubeRayCoeff n M_c N_c C_H unit_time_vector f_s j ≤ S_cone j := by
            intro j
            unfold tubeRayCoeff
            dsimp [S_cone, f_s, d_0]
            rw [schwartzDirDerivCLM_iter_schwartzTranslateN]
            have hc_nn : 0 ≤ C_H * (1 + (n : ℝ) * ‖unit_time_vector‖) ^ M_c *
                (1 + (coneGap unit_time_vector)⁻¹) ^ ((n - 1) * N_c) := by
              have hcg := coneGap_pos _ hv_ut
              positivity
            exact mul_le_mul_of_nonneg_left
              (schwartzPolyIntegralBound_schwartzTranslateN_le n M_c hB_im_nn hv0_le _) hc_nn
          have h_c2_le : ∀ j : ℕ, osBoundaryRayCoeff n M_n C_n f_s j ≤ S_os j := by
            intro j
            unfold osBoundaryRayCoeff
            dsimp [S_os, f_s, d_0]
            rw [schwartzDirDerivCLM_iter_schwartzTranslateN]
            exact mul_le_mul_of_nonneg_left
              (schwartzPolyIntegralBound_schwartzTranslateN_le n ((n - 1) * M_n)
                hB_im_nn hv0_le _)
              (mul_nonneg hCn (by positivity))
          have hL1 := odeLipschitzBound_mono ((n - 1) * N_c) h_c1_le
          have hL2 := odeLipschitzBound_mono ((n - 1) * M_n) h_c2_le
          have h_diff_split :
              (∫ x', E_cone.H n α (tubeBoundaryLine n x' unit_time_vector s.re) * f_s x') -
                (∫ x', osMultiTimeBoundaryH hOS D_mt n α x' s.re * f_s x') =
              ((∫ x', E_cone.H n α (tubeBoundaryLine n x' unit_time_vector s.re) * f_s x') -
                W n α f_s) -
              ((∫ x', osMultiTimeBoundaryH hOS D_mt n α x' s.re * f_s x') -
                osReconstructedVal hOS D_mt n α f_s) := by
            change _ = (_ - osReconstructedVal hOS D_mt n α f_s) - _
            ring
          rw [h_diff_split]
          calc ‖((∫ x', E_cone.H n α (tubeBoundaryLine n x' unit_time_vector s.re) * f_s x') -
                  W n α f_s) -
                ((∫ x', osMultiTimeBoundaryH hOS D_mt n α x' s.re * f_s x') -
                  osReconstructedVal hOS D_mt n α f_s)‖
              ≤ ‖(∫ x', E_cone.H n α (tubeBoundaryLine n x' unit_time_vector s.re) * f_s x') -
                  W n α f_s‖ +
                ‖(∫ x', osMultiTimeBoundaryH hOS D_mt n α x' s.re * f_s x') -
                  osReconstructedVal hOS D_mt n α f_s‖ := norm_sub_le _ _
            _ ≤ Distribution.odeLipschitzBound ((n - 1) * N_c) S_cone * s.re +
                  Distribution.odeLipschitzBound ((n - 1) * M_n) S_os * s.re :=
                add_le_add (h_r1.trans (mul_le_mul_of_nonneg_right hL1 hs_pos.le))
                  (h_r2.trans (mul_le_mul_of_nonneg_right hL2 hs_pos.le))
            _ ≤ L_tot * s.re := by dsimp [L_tot]; nlinarith [hs_pos]
            _ < L_tot * (ε / L_tot) :=
                mul_lt_mul_of_pos_left (hs_re_lt.trans_le (min_le_right _ _)) hL_pos
            _ = ε := mul_div_cancel₀ ε hL_pos.ne'
        · dsimp [g_rhp]
          rw [ite_eq_right hs_pos, norm_zero]
          exact hε
      · exact ((hg_holo s₀ hs₀_pos).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            hs₀_pos)).continuousAt.continuousWithinAt
    have hg_imag : ∀ v_im : ℝ, g_rhp (Complex.I * (v_im : ℂ)) = 0 := by
      intro v_im
      have hre0 : ¬ (0 : ℝ) < (Complex.I * (v_im : ℂ)).re := by simp
      exact ite_eq_right hre0
    have h1 := eq_zero_on_rightHalfPlane_of_imag_zero hg_holo hg_cont hg_imag 1
      (by change (0 : ℝ) ≤ (1 : ℂ).re; norm_num)
    dsimp [g_rhp] at h1
    rw [ite_eq_left zero_lt_one] at h1
    rw [← h1]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h1_im : (1 : ℂ).im = 0 := Complex.one_im
    have h1_re : (1 : ℂ).re = 1 := Complex.one_re
    have hK1 : K_fn x 1 =
        E_cone.H n α (tubeBoundaryLine n x unit_time_vector 1) -
          osMultiTimeBoundaryH hOS D_mt n α x 1 := by
      have hs := hK_shift x 1
      simpa [h1_im, h1_re] using hs
    dsimp only
    rw [hK1]
  have h_bdy_one_pt : ∀ x : Fin n → Fin 4 → ℝ,
      E_cone.H n α (tubeBoundaryLine n x unit_time_vector 1) =
        osMultiTimeBoundaryH hOS D_mt n α x 1 := by
    let g_diff : (Fin (n * 4) → ℝ) → ℂ := fun u =>
      E_cone.H n α (tubeBoundaryLine n ((spacetimeFlatCLE n).symm u) unit_time_vector 1) -
        osMultiTimeBoundaryH hOS D_mt n α ((spacetimeFlatCLE n).symm u) 1
    have hg_cont : Continuous g_diff := by
      have hc_tbl : Continuous (fun u : Fin (n * 4) → ℝ =>
          tubeBoundaryLine n ((spacetimeFlatCLE n).symm u) unit_time_vector 1) :=
        continuous_pi fun i => continuous_pi fun μ =>
          (Complex.continuous_ofReal.comp
            ((continuous_apply μ).comp ((continuous_apply i).comp
              (spacetimeFlatCLE n).symm.continuous))).add continuous_const
      have hc1 : Continuous (fun u =>
          E_cone.H n α (tubeBoundaryLine n ((spacetimeFlatCLE n).symm u) unit_time_vector 1)) :=
        hE_diff.continuousOn.comp_continuous hc_tbl
          (fun _ => tubeBoundaryLine_mem_forward_tube n _ unit_time_vector hv_ut zero_lt_one)
      have hc2 : Continuous (fun u =>
          osMultiTimeBoundaryH hOS D_mt n α ((spacetimeFlatCLE n).symm u) 1) :=
        (continuous_osMultiTimeTubeH_zIm hOS D_mt n α
          (smul_osUnitTimeDir_mem_osTimeOrderedR n zero_lt_one)).comp
          (spacetimeFlatCLE n).symm.continuous
      exact hc1.sub hc2
    let Ω_top : TopologicalSpace.Opens (Fin (n * 4) → ℝ) := ⊤
    have hg_loc : LocallyIntegrableOn g_diff Ω_top volume :=
      hg_cont.continuousOn.locallyIntegrableOn Ω_top.isOpen.measurableSet
    have h0_loc : LocallyIntegrableOn (0 : (Fin (n * 4) → ℝ) → ℂ) Ω_top volume :=
      continuous_zero.continuousOn.locallyIntegrableOn Ω_top.isOpen.measurableSet
    have h_eq_dist : Distribution.EqualOn Ω_top
        (Distribution.ofLocallyIntegrableOn Ω_top g_diff)
        (Distribution.ofLocallyIntegrableOn Ω_top 0) Ω_top subset_rfl := by
      intro φ _
      rw [Distribution.ofLocallyIntegrableOn_apply hg_loc,
          Distribution.ofLocallyIntegrableOn_apply h0_loc,
          ← integral_comp_spacetimeFlatCLE n]
      let f_φ : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
        schwartzFlatCLM n (Distribution.testFunctionToSchwartzCLM Ω_top φ)
      have h_lhs : (∫ x : Fin n → Fin 4 → ℝ,
          g_diff (spacetimeFlatCLE n x) * (φ (spacetimeFlatCLE n x) : ℂ)) =
          ∫ x : Fin n → Fin 4 → ℝ,
            (E_cone.H n α (tubeBoundaryLine n x unit_time_vector 1) -
              osMultiTimeBoundaryH hOS D_mt n α x 1) * f_φ x := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp [g_diff, f_φ]
        rw [(spacetimeFlatCLE n).symm_apply_apply]
      have h_rhs :
          (∫ y : Fin (n * 4) → ℝ, (0 : (Fin (n * 4) → ℝ) → ℂ) y * (φ y : ℂ)) = 0 := by
        simp
      rw [h_lhs, h_rhs]
      exact h_bdy_one_int f_φ
    have h_eq_all := Distribution.eqOn_of_equalOn_continuousOn subset_rfl
      hg_loc h0_loc hg_cont.continuousOn continuous_zero.continuousOn h_eq_dist
    intro x
    have hx := h_eq_all (Set.mem_univ (spacetimeFlatCLE n x))
    dsimp [g_diff] at hx
    rw [(spacetimeFlatCLE n).symm_apply_apply] at hx
    exact sub_eq_zero.mp hx
  cases n with
  | zero =>
    have hy0 : wickEmbedN 0 y = tubeBoundaryLine 0 0 unit_time_vector 1 :=
      Subsingleton.elim _ _
    have h_s0 : 𝒮 0 α y = osMultiTimeBoundaryH hOS D_mt 0 α 0 1 := by
      have hy_eq : y = 0 := Subsingleton.elim y 0
      rw [hy_eq]
      refine (D_mt.real_eq_schwinger 0 α 0 (fun _ hi => by omega)).symm.trans ?_
      dsimp [osMultiTimeBoundaryH, osMultiTimeTubeH]
      congr 1
      ext k
      exact Fin.elim0 k
    rw [hy0, h_s0, h_bdy_one_pt 0]
  | succ m =>
    let x_sp : Fin (m + 1) → Fin 3 → ℝ := fun i => spatialPart (y i)
    let Z_tau : (Fin m → ℂ) → (Fin (m + 1) → Fin 4 → ℂ) := fun τ i μ =>
      if μ = 0 then
        Complex.I * ((y 0 0 : ℂ) + ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i.val), τ k)
      else
        (euclidSpatialVec (x_sp i) μ : ℂ)
    have hZ_diff_im : ∀ {τ : Fin m → ℂ} (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
        diff_im (m + 1) (Z_tau τ) i hi = (τ ⟨i.val, Nat.lt_of_succ_lt_succ hi⟩).re •
          unit_time_vector := by
      intro τ i hi
      let k₀ : Fin m := ⟨i.val, Nat.lt_of_succ_lt_succ hi⟩
      have h_filt : Finset.univ.filter (fun k : Fin m => k.val < i.val + 1) =
          insert k₀ (Finset.univ.filter (fun k : Fin m => k.val < i.val)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k₀]
        omega
      have hk₀_not : k₀ ∉ Finset.univ.filter (fun k : Fin m => k.val < i.val) := by
        simp [k₀]
      ext μ
      dsimp [diff_im, diff_z, Z_tau, unit_time_vector]
      by_cases hμ : μ = 0
      · subst hμ
        simp only [↓reduceIte, mul_one]
        rw [h_filt, Finset.sum_insert hk₀_not, ← Complex.sub_im]
        have h_sub2 : Complex.I * ((y 0 0 : ℂ) +
              ∑ x ∈ Finset.univ.filter (fun k : Fin m => k.val < i.val), τ x) -
            Complex.I * ((y 0 0 : ℂ) +
              (τ k₀ + ∑ x ∈ Finset.univ.filter (fun k : Fin m => k.val < i.val), τ x)) =
            -(Complex.I * τ k₀) := by ring
        rw [h_sub2]
        simp [Complex.mul_im, k₀]
      · simp [hμ]
    have hZ_mem : ∀ {τ : Fin m → ℂ}, (∀ k : Fin m, 0 < (τ k).re) →
        Z_tau τ ∈ forward_tube_n (m + 1) := by
      intro τ hτ i hi
      change diff_im (m + 1) (Z_tau τ) i hi ∈ forward_light_cone
      rw [hZ_diff_im i hi]
      exact forward_light_cone_smul _ (hτ _) _ hv_ut
    let L_Z : (Fin m → ℂ) →L[ℂ] (Fin (m + 1) → Fin 4 → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun τ i μ =>
            if μ = 0 then
              Complex.I * ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i.val), τ k
            else 0
          map_add' := fun u v => by
            ext i μ
            by_cases hμ : μ = 0
            · subst hμ; simp [Finset.sum_add_distrib, mul_add]
            · simp [hμ]
          map_smul' := fun c u => by
            ext i μ
            by_cases hμ : μ = 0
            · subst hμ
              simp only [↓reduceIte, RingHom.id_apply, smul_eq_mul, Pi.smul_apply]
              rw [← Finset.mul_sum]
              ring
            · simp [hμ] }
    have hZ_holo : Differentiable ℂ Z_tau := by
      have h_eq : Z_tau = fun τ => Z_tau 0 + L_Z τ := by
        ext τ i μ
        by_cases hμ : μ = 0
        · subst hμ
          dsimp [Z_tau, L_Z]
          simp [mul_add]
        · dsimp [Z_tau, L_Z]
          simp [hμ]
      rw [h_eq]
      exact (differentiable_const _).add L_Z.differentiable
    let G₁ : (Fin m → ℂ) → ℂ := fun τ => E_cone.H (m + 1) α (Z_tau τ)
    let G₂ : (Fin m → ℂ) → ℂ := D_mt.H (m + 1) α x_sp
    have hG₁_diff : DifferentiableOn ℂ G₁ {τ | ∀ k : Fin m, 0 < (τ k).re} :=
      hE_diff.comp hZ_holo.differentiableOn (fun _ hτ => hZ_mem hτ)
    have hG₂_diff : DifferentiableOn ℂ G₂ {τ | ∀ k : Fin m, 0 < (τ k).re} :=
      D_mt.differentiableOn (m + 1) α x_sp
    have h_eq_one : ∀ τ : Fin m → ℂ, (∀ k : Fin m, (τ k).re = 1) → G₁ τ = G₂ τ := by
      intro τ hτ1
      let x_τ : Fin (m + 1) → Fin 4 → ℝ := fun i' =>
        euclidTimeVec
          (-∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i'.val), (τ k).im) +
          euclidSpatialVec (x_sp i')
      let a_y0 : Fin 4 → ℂ := fun μ => if μ = 0 then Complex.I * (y 0 0 : ℂ) else 0
      have hZ_tbl : Z_tau τ =
          fun i' => tubeBoundaryLine (m + 1) x_τ unit_time_vector 1 i' + a_y0 := by
        ext i' μ
        have h_card : ((Finset.univ.filter (fun k : Fin m => k.val < i'.val)).card : ℂ) =
            (i'.val : ℂ) := by
          have hi_le : i'.val ≤ m := Nat.le_of_lt_succ i'.isLt
          have h_bij : (Finset.univ.filter (fun k : Fin m => k.val < i'.val)).card = i'.val := by
            refine (Finset.card_bij (t := (Finset.univ : Finset (Fin i'.val)))
              (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin i'.val))
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hi_le⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)).trans
              (Finset.card_fin i'.val)
          exact_mod_cast h_bij
        by_cases hμ : μ = 0
        · subst hμ
          let S_i' : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i'.val), (τ k).im
          have h_sum_re : (∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i'.val), τ k) =
              (i'.val : ℂ) + Complex.I * (S_i' : ℂ) := by
            have h_term : ∀ k : Fin m, τ k = 1 + Complex.I * ((τ k).im : ℂ) := by
              intro k
              apply Complex.ext
              · simp [hτ1 k]
              · simp
            conv_lhs => arg 2; ext k; rw [h_term k]
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, h_card,
                ← Finset.mul_sum]
            dsimp [S_i']
            push_cast
            rfl
          have hx_τ0 : x_τ i' 0 = -S_i' := by
            dsimp [x_τ, euclidTimeVec, euclidSpatialVec, S_i']
            simp
          dsimp [Z_tau, tubeBoundaryLine, a_y0, tubeImDir, unit_time_vector]
          rw [h_sum_re, hx_τ0]
          apply Complex.ext
          · simp [Complex.mul_re]
          · simp [Complex.mul_im]
            ring
        · dsimp [Z_tau, tubeBoundaryLine, x_τ, a_y0, euclidTimeVec, euclidSpatialVec,
            tubeImDir, unit_time_vector]
          simp [hμ]
      have h_tr := coneVladimirov_tubeTranslationInvariant R W hspec hP (m + 1) α
        (tubeBoundaryLine (m + 1) x_τ unit_time_vector 1) a_y0
        (tubeBoundaryLine_mem_forward_tube (m + 1) x_τ unit_time_vector hv_ut zero_lt_one)
      have hG₁_tbl : G₁ τ =
          E_cone.H (m + 1) α (tubeBoundaryLine (m + 1) x_τ unit_time_vector 1) := by
        dsimp [G₁, E_cone]
        rw [hZ_tbl]
        exact h_tr
      have h_sp_xτ : (fun i => spatialPart (x_τ i)) = x_sp := by
        ext i j
        simp [x_τ, spatialPart, euclidTimeVec, euclidSpatialVec]
      have h_tau_xτ : osTauOfTimeZ (m + 1)
          (osTimeZIm (m + 1) x_τ ((1 : ℝ) • osUnitTimeDir (m + 1))) = τ := by
        change (fun k : Fin m =>
          -Complex.I *
            (osTimeZIm (m + 1) x_τ ((1 : ℝ) • osUnitTimeDir (m + 1))
                ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ -
              osTimeZIm (m + 1) x_τ ((1 : ℝ) • osUnitTimeDir (m + 1))
                ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)) = τ
        ext k
        have h_filt : Finset.univ.filter (fun j : Fin m => j.val < k.val + 1) =
            insert k (Finset.univ.filter (fun j : Fin m => j.val < k.val)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hk_not : k ∉ Finset.univ.filter (fun j : Fin m => j.val < k.val) := by simp
        dsimp [osTimeZIm, x_τ, euclidTimeVec, osUnitTimeDir]
        simp only [add_zero]
        rw [h_filt, Finset.sum_insert hk_not]
        apply Complex.ext
        · simp [Complex.mul_re, hτ1 k]
        · simp [Complex.mul_im]
      rw [hG₁_tbl, h_bdy_one_pt x_τ]
      dsimp [osMultiTimeBoundaryH, osMultiTimeTubeH, G₂]
      rw [h_sp_xτ, h_tau_xτ]
    let τ_y : Fin m → ℂ := fun k =>
      ((y ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ 0 - y ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ 0 : ℝ) : ℂ)
    have hτ_y_pos : ∀ k : Fin m, 0 < (τ_y k).re := by
      intro k
      dsimp [τ_y]
      rw [sub_pos]
      exact hy ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ (Nat.succ_lt_succ k.isLt)
    have hZ_wick : Z_tau τ_y = wickEmbedN (m + 1) y := by
      have h_tel : ∀ (r : ℕ) (hr : r ≤ m),
          (y 0 0 : ℂ) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < r), τ_y k) =
            (y ⟨r, Nat.lt_succ_of_le hr⟩ 0 : ℂ) := by
        intro r
        induction r with
        | zero =>
          intro hr
          have hemp : Finset.univ.filter (fun k : Fin m => k.val < 0) = ∅ := by
            ext k
            simp
          rw [hemp, Finset.sum_empty, add_zero]
          rfl
        | succ r ih =>
          intro hr
          let k_r : Fin m := ⟨r, hr⟩
          have h_filt : Finset.univ.filter (fun k : Fin m => k.val < r + 1) =
              insert k_r (Finset.univ.filter (fun k : Fin m => k.val < r)) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, k_r]
            omega
          have hkr_not : k_r ∉ Finset.univ.filter (fun k : Fin m => k.val < r) := by simp [k_r]
          rw [h_filt, Finset.sum_insert hkr_not, ← add_assoc]
          have h_prev := ih (Nat.le_of_lt hr)
          have h_add_comm : (y 0 0 : ℂ) + τ_y k_r +
              (∑ x ∈ Finset.univ.filter (fun k : Fin m => k.val < r), τ_y x) =
              ((y 0 0 : ℂ) + ∑ x ∈ Finset.univ.filter (fun k : Fin m => k.val < r), τ_y x) +
                τ_y k_r := by ring
          rw [h_add_comm, h_prev]
          dsimp [τ_y, k_r]
          push_cast
          ring
      ext i μ
      by_cases hμ : μ = 0
      · subst hμ
        dsimp [Z_tau, wickEmbedN, wickEmbed]
        rw [h_tel i.val (Nat.le_of_lt_succ i.isLt)]
        simp [mul_comm]
      · fin_cases μ
        · exact False.elim (hμ rfl)
        · rfl
        · rfl
        · rfl
    have h_eq_y := differentiableOn_re_pos_eq_of_re_one_eq m hG₁_diff hG₂_diff h_eq_one τ_y hτ_y_pos
    dsimp [G₁, G₂, E_cone] at h_eq_y
    rw [hZ_wick] at h_eq_y
    have h_schw := D_mt.real_eq_schwinger (m + 1) α y hy
    exact h_schw.symm.trans h_eq_y.symm

noncomputable def osReconstructedTubeExtensionData_of_poincare
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (hP : PoincareCovariant R (osReconstructedWightmanFamily_of_data hOS D_mt)) :
    OSTubeExtensionData R 𝒮 where
  H := (coneVladimirovTubeExtension R
    (osReconstructedWightmanFamily_of_data hOS D_mt)
    (osReconstructed_spectrumCondition_of_poincare hOS D_mt hP) hP).H
  analytic := (coneVladimirovTubeExtension R
    (osReconstructedWightmanFamily_of_data hOS D_mt)
    (osReconstructed_spectrumCondition_of_poincare hOS D_mt hP) hP).analytic
  growth := coneVladimirov_ostubeGrowthBound R
    (osReconstructedWightmanFamily_of_data hOS D_mt)
    (osReconstructed_spectrumCondition_of_poincare hOS D_mt hP) hP
  schwinger_eq n α _ hy := coneVladimirov_H_wickEmbedN_eq_schwinger hOS D_mt hP n α hy
  tube_covariant := coneVladimirov_tubeCovariant R
    (osReconstructedWightmanFamily_of_data hOS D_mt)
    (osReconstructed_spectrumCondition_of_poincare hOS D_mt hP) hP

theorem osReconstructedTubeExtensionData_of_poincare_W_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (hP : PoincareCovariant R (osReconstructedWightmanFamily_of_data hOS D_mt)) :
    (osReconstructedTubeExtensionData_of_poincare hOS D_mt hP).W =
      osReconstructedWightmanFamily_of_data hOS D_mt := by
  let W := osReconstructedWightmanFamily_of_data hOS D_mt
  let hspec := osReconstructed_spectrumCondition_of_poincare hOS D_mt hP
  let E_cone := coneVladimirovTubeExtension R W hspec hP
  let T := osReconstructedTubeExtensionData_of_poincare hOS D_mt hP
  ext n α f
  have hv : unit_time_vector ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
  have hb₁ := T.E.boundary n α f unit_time_vector hv
  have hb₂ := E_cone.boundary n α f unit_time_vector hv
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique hb₁ hb₂

lemma eq_on_re_pos_of_real_gt_eq {f₁ f₂ : ℂ → ℂ} {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hf₁ : DifferentiableOn ℂ f₁ {s : ℂ | 0 < s.re})
    (hf₂ : DifferentiableOn ℂ f₂ {s : ℂ | 0 < s.re})
    (h_real : ∀ t : ℝ, T₀ < t → f₁ (t : ℂ) = f₂ (t : ℂ)) :
    ∀ s : ℂ, 0 < s.re → f₁ s = f₂ s := by
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_re_gt 0).isPreconnected
  let g : ℂ → ℂ := fun s => f₁ s - f₂ s
  have hg_ana : AnalyticOnNhd ℂ g U := (hf₁.sub hf₂).analyticOnNhd hU_open
  let s₀ : ℂ := ((T₀ + 1 : ℝ) : ℂ)
  have hs₀_mem : s₀ ∈ U := by
    change 0 < (((T₀ + 1 : ℝ) : ℂ)).re
    simp
    linarith
  let w_seq : ℕ → ℂ := fun k => ((T₀ + 1 + ((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hw_lim : Tendsto w_seq Filter.atTop (𝓝 s₀) := by
    have h_inv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h_r : Tendsto (fun k : ℕ => T₀ + 1 + ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (T₀ + 1)) := by
      simpa using (tendsto_const_nhds (x := T₀ + 1)).add h_inv
    exact (Complex.continuous_ofReal.tendsto (T₀ + 1)).comp h_r
  have hw_ne : ∀ k : ℕ, w_seq k ≠ s₀ := by
    intro k heq
    have hre := congrArg Complex.re heq
    dsimp [w_seq, s₀] at hre
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hw_nhds : Tendsto w_seq Filter.atTop (𝓝[≠] s₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw_lim, Filter.Eventually.of_forall hw_ne⟩
  have hw_zero : ∀ k : ℕ, g (w_seq k) = 0 := by
    intro k
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    dsimp [g, w_seq]
    exact sub_eq_zero.mpr (h_real (T₀ + 1 + ((k : ℝ) + 1)⁻¹) (by linarith))
  have h_freq : ∃ᶠ w in 𝓝[≠] s₀, g w = 0 :=
    hw_nhds.frequently (Filter.Eventually.of_forall hw_zero).frequently
  have h_eq0 := hg_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_pre hs₀_mem h_freq
  intro s hs
  exact sub_eq_zero.mp (h_eq0 hs)

lemma diagExpSL2C_add (w₁ w₂ : ℂ) :
    diagExpSL2C (w₁ + w₂) = diagExpSL2C w₁ * diagExpSL2C w₂ := by
  apply Subtype.ext
  change (diagExpSL2C (w₁ + w₂)).1 = (diagExpSL2C w₁).1 * (diagExpSL2C w₂).1
  ext i j
  fin_cases i <;> fin_cases j
  · simp [diagExpSL2C, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add]
  · simp [diagExpSL2C, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [diagExpSL2C, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [diagExpSL2C, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add, mul_comm]

lemma diagExpSL2C_inv (w : ℂ) :
    (diagExpSL2C w)⁻¹ = diagExpSL2C (-w) := by
  refine mul_eq_one_iff_inv_eq.mp ?_
  rw [← diagExpSL2C_add, add_neg_cancel, diagExpSL2C_zero]

lemma sl2c_conj_diagExpSL2C_real (r : ℝ) :
    sl2c_conj (diagExpSL2C (r : ℂ)) = diagExpSL2C (r : ℂ) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2c_conj, diagExpSL2C, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

lemma lorentzOfSL2C_diagExpSL2C_mulVec (χ : ℝ) (x : Fin 4 → ℝ) :
    (lorentzOfSL2C (diagExpSL2C ((χ / 2 : ℝ) : ℂ))).mulVec x =
      ![Real.cosh χ * x 0 + Real.sinh χ * x 3,
        x 1,
        x 2,
        Real.sinh χ * x 0 + Real.cosh χ * x 3] := by
  have h_coe : (fun μ =>
      (((lorentzOfSL2C (diagExpSL2C ((χ / 2 : ℝ) : ℂ))).mulVec x) μ : ℂ)) =
      fun μ =>
        ((![Real.cosh χ * x 0 + Real.sinh χ * x 3,
            x 1,
            x 2,
            Real.sinh χ * x 0 + Real.cosh χ * x 3] : Fin 4 → ℝ) μ : ℂ) := by
    rw [lorentzOfSL2C_mulVec_coe, sl2c_conj_diagExpSL2C_real]
    change (spinorPhi_matrix (diagExpSL2C ((χ / 2 : ℝ) : ℂ))
      (diagExpSL2C ((χ / 2 : ℝ) : ℂ))).mulVec (fun μ => (x μ : ℂ)) = _
    rw [spinorPhi_matrix_mulVec]
    change spinor_action !![Complex.exp ((χ / 2 : ℝ) : ℂ), 0; 0, Complex.exp (-((χ / 2 : ℝ) : ℂ))]
      !![Complex.exp ((χ / 2 : ℝ) : ℂ), 0; 0, Complex.exp (-((χ / 2 : ℝ) : ℂ))]
      (fun μ => (x μ : ℂ)) = _
    rw [spinor_action_diag]
    have he_pos : Complex.exp ((χ / 2 : ℝ) : ℂ) ^ 2 = (Real.exp χ : ℂ) := by
      rw [sq, ← Complex.exp_add, ← Complex.ofReal_add, add_halves, Complex.ofReal_exp]
    have he_neg : Complex.exp (-((χ / 2 : ℝ) : ℂ)) ^ 2 = (Real.exp (-χ) : ℂ) := by
      rw [sq, ← Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_add]
      have h_nh : -(χ / 2) + -(χ / 2) = -χ := by ring
      rw [h_nh, Complex.ofReal_exp]
    have he_one : Complex.exp ((χ / 2 : ℝ) : ℂ) * Complex.exp (-((χ / 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    ext μ
    fin_cases μ
    · dsimp
      rw [he_pos, he_neg, Real.cosh_eq, Real.sinh_eq]
      push_cast
      ring
    · dsimp
      rw [he_one, one_mul]
    · dsimp
      rw [he_one, one_mul]
    · dsimp
      rw [he_pos, he_neg, Real.cosh_eq, Real.sinh_eq]
      push_cast
      ring
  ext μ
  exact Complex.ofReal_inj.mp (congrFun h_coe μ)

noncomputable def schwartzCoordLinear (n : ℕ) (i : Fin n) (μ : Fin 4) :
    (Fin n → Fin 4 → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin 4 → ℝ) i))

noncomputable def schwartzCoordMulCLM (n : ℕ) (i : Fin n) (μ : Fin 4) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.smulLeftCLM ℂ (schwartzCoordLinear n i μ)

@[simp]
lemma schwartzCoordMulCLM_apply (n : ℕ) (i : Fin n) (μ : Fin 4)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (x : Fin n → Fin 4 → ℝ) :
    schwartzCoordMulCLM n i μ f x = (x i μ : ℂ) * f x := by
  dsimp [schwartzCoordMulCLM]
  rw [SchwartzMap.smulLeftCLM_apply_apply (schwartzCoordLinear n i μ).hasTemperateGrowth]
  rfl

def minkSingleVec (n : ℕ) (i : Fin n) (μ : Fin 4) : Fin n → Fin 4 → ℝ :=
  Pi.single i (Pi.single μ 1)

@[simp]
lemma minkSingleVec_apply (n : ℕ) (i j : Fin n) (μ ν : Fin 4) :
    minkSingleVec n i μ j ν = if j = i then (if ν = μ then 1 else 0) else 0 := by
  dsimp [minkSingleVec]
  by_cases hj : j = i
  · subst hj
    simp [Pi.single_apply]
  · simp [hj]

noncomputable def schwartzBoostZGenCLM (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  -∑ i : Fin n,
    ((schwartzCoordMulCLM n i 3).comp (schwartzDirDerivCLM n (minkSingleVec n i 0)) +
      (schwartzCoordMulCLM n i 0).comp (schwartzDirDerivCLM n (minkSingleVec n i 3)))

lemma schwartzBoostZGenCLM_apply (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (x : Fin n → Fin 4 → ℝ) :
    schwartzBoostZGenCLM n f x =
      -∑ i : Fin n,
        ((x i 3 : ℂ) * fderiv ℝ (f : (Fin n → Fin 4 → ℝ) → ℂ) x (minkSingleVec n i 0) +
          (x i 0 : ℂ) *
            fderiv ℝ (f : (Fin n → Fin 4 → ℝ) → ℂ) x (minkSingleVec n i 3)) := by
  dsimp [schwartzBoostZGenCLM]
  rw [_root_.neg_apply, _root_.sum_apply, _root_.neg_apply, _root_.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [schwartzDirDerivCLM_apply]

noncomputable def schwartzBoostShiftZCLM (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  -∑ i : Fin n, (i.val : ℂ) • schwartzDirDerivCLM n (minkSingleVec n i 3)

lemma schwartzBoostShiftZCLM_apply (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (x : Fin n → Fin 4 → ℝ) :
    schwartzBoostShiftZCLM n f x =
      -∑ i : Fin n,
        (i.val : ℂ) * fderiv ℝ (f : (Fin n → Fin 4 → ℝ) → ℂ) x (minkSingleVec n i 3) := by
  dsimp [schwartzBoostShiftZCLM]
  rw [_root_.neg_apply, _root_.sum_apply, _root_.neg_apply, _root_.sum_apply]
  rfl

def iterProdSpaceFDeriv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ℕ → (ℝ × E → ℂ) → (ℝ × E → ℂ)
  | 0, F => F
  | j + 1, F => fun p => fderiv ℝ (iterProdSpaceFDeriv E v j F) p (0, v)

lemma contDiff_iterProdSpaceFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (j : ℕ) {F : ℝ × E → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (iterProdSpaceFDeriv E v j F) := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × E => (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), v))
        (fderiv ℝ (iterProdSpaceFDeriv E v j F) p))
    exact (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), v)).contDiff.comp (ih.fderiv_right (by simp))

lemma fderiv_slice_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (h : ℝ) (x v : E) :
    fderiv ℝ (fun y : E => F (h, y)) x v = fderiv ℝ F (h, x) (0, v) := by
  have hd : HasFDerivAt (fun y : E => F (h, y))
      ((fderiv ℝ F (h, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
    have h_pair : HasFDerivAt (fun y : E => (h, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      (hasFDerivAt_const h x).prodMk (hasFDerivAt_id x)
    exact (hF.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp x h_pair
  rw [hd.fderiv]
  rfl

lemma deriv_slice_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (h : ℝ) (x : E) :
    deriv (fun u : ℝ => F (u, x)) h = fderiv ℝ F (h, x) (1, 0) := by
  have hd : HasDerivAt (fun u : ℝ => F (u, x)) (fderiv ℝ F (h, x) (1, 0)) h := by
    have h_pair : HasDerivAt (fun u : ℝ => (u, x)) (1, 0) h :=
      (hasDerivAt_id h).prodMk (hasDerivAt_const h x)
    exact (hF.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt h h_pair
  exact hd.deriv

lemma fderiv_time_iterProdSpaceFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {F : ℝ × E → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (j : ℕ) (h : ℝ) :
    (fun x : E => fderiv ℝ (iterProdSpaceFDeriv E v j F) (h, x) (1, 0)) =
      (fun G : E → ℂ => fun x : E => fderiv ℝ G x v)^[j]
        (fun x : E => fderiv ℝ F (h, x) (1, 0)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    ext x
    let Fj := iterProdSpaceFDeriv E v j F
    have hFj : ContDiff ℝ (⊤ : ℕ∞) Fj := contDiff_iterProdSpaceFDeriv v j hF
    have hFj' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Fj) := hFj.fderiv_right le_rfl
    have h_ft_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E => fderiv ℝ Fj p (1, 0)) :=
      (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : E))).contDiff.comp hFj'
    have h_lhs : fderiv ℝ (iterProdSpaceFDeriv E v (j + 1) F) (h, x) (1, 0) =
        ((fderiv ℝ (fderiv ℝ Fj) (h, x)) (1, 0)) (0, v) := by
      change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℂ (0, v)) ∘ fderiv ℝ Fj)
        (h, x) (1, 0) = _
      have hd := (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), v)).hasFDerivAt.comp (h, x)
        (hFj'.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      rw [hd.fderiv]
      rfl
    have h_rhs : fderiv ℝ (fun y : E => fderiv ℝ Fj (h, y) (1, 0)) x v =
        ((fderiv ℝ (fderiv ℝ Fj) (h, x)) (0, v)) (1, 0) := by
      rw [fderiv_slice_eq_prod h_ft_cd h x v]
      change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℂ (1, 0)) ∘ fderiv ℝ Fj)
        (h, x) (0, v) = _
      have hd := (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : E))).hasFDerivAt.comp (h, x)
        (hFj'.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      rw [hd.fderiv]
      rfl
    have h_symm : ((fderiv ℝ (fderiv ℝ Fj) (h, x)) (1, 0)) (0, v) =
        ((fderiv ℝ (fderiv ℝ Fj) (h, x)) (0, v)) (1, 0) :=
      second_derivative_symmetric
        (fun y => (hFj.contDiffAt.differentiableAt (by simp)).hasFDerivAt)
        (hFj'.contDiffAt.differentiableAt (by simp)).hasFDerivAt (1, 0) (0, v)
    rw [← ih, h_lhs, h_rhs, h_symm]

lemma hasDerivAt_osReconstructed_diagBoost_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    {n : ℕ} (γ : Fin n → ι) (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hg_comp : HasCompactSupport (g : (Fin n → Fin 4 → ℝ) → ℂ)) :
    HasDerivAt
      (fun h : ℝ => osReconstructedVal hOS D_mt n γ
        (schwartzLorentzCLM n (diagExpSL2C ((h / 2 : ℝ) : ℂ))⁻¹ g))
      (osReconstructedVal hOS D_mt n γ (schwartzBoostZGenCLM n g)) 0 := by
  let L_W := osReconstructedCLM hOS D_mt n γ
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hg0 : schwartzLorentzCLM n (diagExpSL2C (((0 : ℝ) / 2 : ℝ) : ℂ))⁻¹ g = g := by
    have h1 : (diagExpSL2C (((0 : ℝ) / 2 : ℝ) : ℂ))⁻¹ = 1 := by
      have hz : (((0 : ℝ) / 2 : ℝ) : ℂ) = 0 := by norm_num
      rw [hz, diagExpSL2C_zero, inv_one]
    rw [h1]
    ext x
    simp [schwartzLorentzCLM_apply, lorentzOfSL2C_one]
  let u_fn : ℝ → SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := fun h =>
    h⁻¹ • (schwartzLorentzCLM n (diagExpSL2C ((h / 2 : ℝ) : ℂ))⁻¹ g - g) -
      schwartzBoostZGenCLM n g
  have h_slope_eq : (fun t : ℝ => t⁻¹ •
      (osReconstructedVal hOS D_mt n γ
          (schwartzLorentzCLM n (diagExpSL2C (((0 + t) / 2 : ℝ) : ℂ))⁻¹ g) -
        osReconstructedVal hOS D_mt n γ
          (schwartzLorentzCLM n (diagExpSL2C (((0 : ℝ) / 2 : ℝ) : ℂ))⁻¹ g))) =
      fun t : ℝ => L_W (u_fn t) + L_W (schwartzBoostZGenCLM n g) := by
    ext t
    simp only [zero_add, hg0]
    change t⁻¹ • (L_W _ - L_W g) =
      L_W (u_fn t) + L_W (schwartzBoostZGenCLM n g)
    dsimp [u_fn]
    have h_sm : L_W (t⁻¹ • (schwartzLorentzCLM n (diagExpSL2C ((t / 2 : ℝ) : ℂ))⁻¹ g - g)) =
        t⁻¹ • L_W (schwartzLorentzCLM n (diagExpSL2C ((t / 2 : ℝ) : ℂ))⁻¹ g - g) :=
      (L_W.restrictScalars ℝ).map_smul t⁻¹ _
    rw [map_sub, h_sm, map_sub, sub_add_cancel, Complex.real_smul]
  rw [h_slope_eq]
  suffices h_lim0 : Tendsto (fun t : ℝ => L_W (u_fn t)) (𝓝[≠] 0) (𝓝 0) by
    have h_add := h_lim0.add_const (L_W (schwartzBoostZGenCLM n g))
    rwa [zero_add] at h_add
  let C_n := (D_mt.growth_bound n).choose
  let M_n := (D_mt.growth_bound n).choose_spec.choose
  have hCn : 0 ≤ C_n :=
    (D_mt.growth_bound n).choose_spec.choose_spec.1
  have h_bd :=
    (D_mt.growth_bound n).choose_spec.choose_spec.2
  obtain ⟨R_g, hRg_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin n → Fin 4 → ℝ))
    |>.mp hg_comp.isBounded
  let R_pos : ℝ := max R_g 1
  let R_big : ℝ := 8 * (R_pos + 1)
  have hR_big_pos : 0 < R_big := by dsimp [R_big, R_pos]; positivity
  let boostAct : ℝ × (Fin n → Fin 4 → ℝ) → (Fin n → Fin 4 → ℝ) := fun p i =>
    ![Real.cosh p.1 * p.2 i 0 - Real.sinh p.1 * p.2 i 3,
      p.2 i 1,
      p.2 i 2,
      -Real.sinh p.1 * p.2 i 0 + Real.cosh p.1 * p.2 i 3]
  have h_boost_eq : ∀ (h : ℝ) (x : Fin n → Fin 4 → ℝ),
      (schwartzLorentzCLM n (diagExpSL2C ((h / 2 : ℝ) : ℂ))⁻¹ g) x = g (boostAct (h, x)) := by
    intro h x
    rw [schwartzLorentzCLM_apply, diagExpSL2C_inv]
    have h_neg : -((h / 2 : ℝ) : ℂ) = (((-h) / 2 : ℝ) : ℂ) := by push_cast; ring
    congr 1
    ext i μ
    rw [h_neg, lorentzOfSL2C_diagExpSL2C_mulVec (-h) (x i), Real.cosh_neg, Real.sinh_neg]
    fin_cases μ
    · dsimp [boostAct]; ring
    · rfl
    · rfl
    · rfl
  have h_boost_cd : ContDiff ℝ (⊤ : ℕ∞) boostAct := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun μ => ?_
    have hc_h : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin n → Fin 4 → ℝ) => p.1) := contDiff_fst
    have hc_x : ∀ ν : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin n → Fin 4 → ℝ) => p.2 i ν) :=
      fun ν => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n => Fin 4 → ℝ) i)).contDiff.comp contDiff_snd
    fin_cases μ
    · exact ((Real.contDiff_cosh.comp hc_h).mul (hc_x 0)).sub
        ((Real.contDiff_sinh.comp hc_h).mul (hc_x 3))
    · exact hc_x 1
    · exact hc_x 2
    · exact ((Real.contDiff_sinh.comp hc_h).neg.mul (hc_x 0)).add
        ((Real.contDiff_cosh.comp hc_h).mul (hc_x 3))
  let F₀ : ℝ × (Fin n → Fin 4 → ℝ) → ℂ := (g : (Fin n → Fin 4 → ℝ) → ℂ) ∘ boostAct
  have hF₀_cd : ContDiff ℝ (⊤ : ℕ∞) F₀ := (g.smooth ⊤).comp h_boost_cd
  let d_0 : Fin n → Fin 4 → ℝ := -tubeImDir n unit_time_vector
  have hF₀_val : ∀ (j : ℕ) (h : ℝ) (x : Fin n → Fin 4 → ℝ),
      iterProdSpaceFDeriv (Fin n → Fin 4 → ℝ) d_0 j F₀ (h, x) =
        (((schwartzDirDerivCLM n d_0)^[j])
          (schwartzLorentzCLM n (diagExpSL2C ((h / 2 : ℝ) : ℂ))⁻¹ g)) x := by
    intro j
    induction j with
    | zero =>
      intro h x
      exact (h_boost_eq h x).symm
    | succ j ih =>
      intro h x
      rw [Function.iterate_succ_apply', schwartzDirDerivCLM_apply]
      have h_slice : (fun y => iterProdSpaceFDeriv (Fin n → Fin 4 → ℝ) d_0 j F₀ (h, y)) =
          (((schwartzDirDerivCLM n d_0)^[j])
            (schwartzLorentzCLM n (diagExpSL2C ((h / 2 : ℝ) : ℂ))⁻¹ g) :
              (Fin n → Fin 4 → ℝ) → ℂ) :=
        funext (ih h)
      rw [← h_slice]
      exact (fderiv_slice_eq_prod (contDiff_iterProdSpaceFDeriv d_0 j hF₀_cd) h x d_0).symm
  have hF₀_time0 : ∀ x : Fin n → Fin 4 → ℝ,
      fderiv ℝ F₀ (0, x) (1, 0) = schwartzBoostZGenCLM n g x := by
    intro x
    rw [← deriv_slice_eq_prod hF₀_cd 0 x, schwartzBoostZGenCLM_apply]
    have hd_b : HasDerivAt (fun h : ℝ => boostAct (h, x))
        (-∑ i : Fin n,
          (x i 3 • minkSingleVec n i 0 + x i 0 • minkSingleVec n i 3)) 0 := by
      rw [hasDerivAt_pi]
      intro i
      rw [hasDerivAt_pi]
      intro μ
      have h_sum_eval : (-∑ k : Fin n,
          (x k 3 • minkSingleVec n k 0 + x k 0 • minkSingleVec n k 3)) i μ =
          if μ = 0 then -(x i 3) else if μ = 3 then -(x i 0) else 0 := by
        fin_cases μ <;> simp [Finset.sum_apply]
      rw [h_sum_eval]
      fin_cases μ
      · dsimp [boostAct]
        have h1 := (Real.hasDerivAt_cosh 0).mul_const (x i 0)
        have h2 := (Real.hasDerivAt_sinh 0).mul_const (x i 3)
        exact (h1.sub h2).congr_deriv (by simp)
      · simpa [boostAct] using hasDerivAt_const (0 : ℝ) (x i 1)
      · simpa [boostAct] using hasDerivAt_const (0 : ℝ) (x i 2)
      · dsimp [boostAct]
        have h1 := (Real.hasDerivAt_sinh 0).neg.mul_const (x i 0)
        have h2 := (Real.hasDerivAt_cosh 0).mul_const (x i 3)
        exact (h1.add h2).congr_deriv (by simp)
    have hb0 : boostAct (0, x) = x := by
      ext i μ
      fin_cases μ <;> simp [boostAct]
    have hdf_g : HasFDerivAt (g : (Fin n → Fin 4 → ℝ) → ℂ)
        (fderiv ℝ (g : (Fin n → Fin 4 → ℝ) → ℂ) x) (boostAct (0, x)) :=
      hb0.symm ▸ g.differentiableAt.hasFDerivAt
    have hd_comp := hdf_g.comp_hasDerivAt 0 hd_b
    change deriv ((g : (Fin n → Fin 4 → ℝ) → ℂ) ∘ fun u : ℝ => boostAct (u, x)) 0 = _
    rw [hd_comp.deriv, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have hF_j_time0 : ∀ (j : ℕ) (x : Fin n → Fin 4 → ℝ),
      fderiv ℝ (iterProdSpaceFDeriv (Fin n → Fin 4 → ℝ) d_0 j F₀) (0, x) (1, 0) =
        (((schwartzDirDerivCLM n d_0)^[j]) (schwartzBoostZGenCLM n g)) x := by
    intro j
    have h_eq_fn := fderiv_time_iterProdSpaceFDeriv d_0 hF₀_cd j 0
    have h_iter_eq : ∀ k : ℕ,
        ((fun G : (Fin n → Fin 4 → ℝ) → ℂ =>
            fun y : Fin n → Fin 4 → ℝ => fderiv ℝ G y d_0)^[k])
          (fun y => fderiv ℝ F₀ (0, y) (1, 0)) =
        (((schwartzDirDerivCLM n d_0)^[k]) (schwartzBoostZGenCLM n g) :
          (Fin n → Fin 4 → ℝ) → ℂ) := by
      intro k
      induction k with
      | zero => exact funext hF₀_time0
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        rfl
    intro x
    exact (congrFun h_eq_fn x).trans (congrFun (h_iter_eq j) x)
  have hF_j_zero_outside : ∀ (j : ℕ) {h : ℝ} {x : Fin n → Fin 4 → ℝ},
      |h| ≤ 1 → R_big < ‖x‖ →
      iterProdSpaceFDeriv (Fin n → Fin 4 → ℝ) d_0 j F₀ (h, x) = 0 := by
    intro j h x hh hx
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, norm_zero] at hx
      linarith [hR_big_pos]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
    have h_ev0 : F₀ =ᶠ[𝓝 (h, x)] 0 := by
      have h_open : IsOpen {p : ℝ × (Fin n → Fin 4 → ℝ) | |p.1| < 2 ∧ R_big < ‖p.2‖} :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
      have hp_mem : (h, x) ∈ {p : ℝ × (Fin n → Fin 4 → ℝ) | |p.1| < 2 ∧ R_big < ‖p.2‖} :=
        ⟨by linarith, hx⟩
      filter_upwards [h_open.mem_nhds hp_mem] with p ⟨hp1, hp2⟩
      have h_norm_b : R_g < ‖boostAct p‖ := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup'
          (Finset.univ_nonempty : (Finset.univ : Finset (Fin n)).Nonempty) (fun i => ‖p.2 i‖)
        have h_pi : ‖p.2‖ = ‖p.2 i₀‖ :=
          le_antisymm
            ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
              hi₀ ▸ Finset.le_sup' (fun j : Fin n => ‖p.2 j‖) (Finset.mem_univ i))
            (norm_le_pi_norm p.2 i₀)
        obtain ⟨μ₀, _, hμ₀⟩ := Finset.exists_mem_eq_sup'
          (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty) (fun μ => ‖p.2 i₀ μ‖)
        have h_pi4 : ‖p.2 i₀‖ = |p.2 i₀ μ₀| :=
          (le_antisymm
            ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun μ =>
              hμ₀ ▸ Finset.le_sup' (fun ν : Fin 4 => ‖p.2 i₀ ν‖) (Finset.mem_univ μ))
            (norm_le_pi_norm (p.2 i₀) μ₀)).trans (Real.norm_eq_abs _)
        have hx_big : R_big < |p.2 i₀ μ₀| := by rwa [← h_pi4, ← h_pi]
        have hexp_lt : Real.exp |p.1| < 8 := by
          have h_e2 : Real.exp |p.1| < Real.exp 2 := Real.exp_lt_exp.mpr hp1
          have h_e1 : Real.exp 1 < 11 / 4 := Real.exp_one_lt_d9.trans (by norm_num)
          have h_sq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 1]
        have hp_recover : p.2 i₀ =
            ![Real.cosh p.1 * boostAct p i₀ 0 + Real.sinh p.1 * boostAct p i₀ 3,
              boostAct p i₀ 1,
              boostAct p i₀ 2,
              Real.sinh p.1 * boostAct p i₀ 0 + Real.cosh p.1 * boostAct p i₀ 3] := by
          ext ν
          have hcs := Real.cosh_sq_sub_sinh_sq p.1
          fin_cases ν
          · dsimp [boostAct]; linear_combination -(p.2 i₀ 0) * hcs
          · dsimp [boostAct]
          · dsimp [boostAct]
          · dsimp [boostAct]; linear_combination -(p.2 i₀ 3) * hcs
        have h_cs_sum : Real.cosh p.1 + |Real.sinh p.1| = Real.exp |p.1| := by
          rcases le_total 0 p.1 with hp_nn | hp_np
          · rw [abs_of_nonneg hp_nn, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hp_nn),
                Real.cosh_add_sinh]
          · have h_sn : Real.sinh p.1 ≤ 0 := Real.sinh_nonpos_iff.mpr hp_np
            rw [abs_of_nonpos hp_np, abs_of_nonpos h_sn, ← Real.cosh_neg p.1, ← Real.sinh_neg p.1,
                Real.cosh_add_sinh]
        have hb_ge : |p.2 i₀ μ₀| ≤ Real.exp |p.1| * ‖boostAct p‖ := by
          have hb0 : |boostAct p i₀ 0| ≤ ‖boostAct p‖ := by
            simpa [Real.norm_eq_abs] using
              (norm_le_pi_norm (boostAct p i₀) 0).trans (norm_le_pi_norm (boostAct p) i₀)
          have hb1 : |boostAct p i₀ 1| ≤ ‖boostAct p‖ := by
            simpa [Real.norm_eq_abs] using
              (norm_le_pi_norm (boostAct p i₀) 1).trans (norm_le_pi_norm (boostAct p) i₀)
          have hb2 : |boostAct p i₀ 2| ≤ ‖boostAct p‖ := by
            simpa [Real.norm_eq_abs] using
              (norm_le_pi_norm (boostAct p i₀) 2).trans (norm_le_pi_norm (boostAct p) i₀)
          have hb3 : |boostAct p i₀ 3| ≤ ‖boostAct p‖ := by
            simpa [Real.norm_eq_abs] using
              (norm_le_pi_norm (boostAct p i₀) 3).trans (norm_le_pi_norm (boostAct p) i₀)
          have he_ge1 : 1 ≤ Real.exp |p.1| := Real.one_le_exp (abs_nonneg _)
          have hch_pos : 0 ≤ Real.cosh p.1 := (Real.cosh_pos p.1).le
          rw [congrFun hp_recover μ₀]
          fin_cases μ₀
          · dsimp
            calc |Real.cosh p.1 * boostAct p i₀ 0 + Real.sinh p.1 * boostAct p i₀ 3|
                ≤ |Real.cosh p.1 * boostAct p i₀ 0| + |Real.sinh p.1 * boostAct p i₀ 3| :=
                  abs_add_le _ _
              _ = Real.cosh p.1 * |boostAct p i₀ 0| + |Real.sinh p.1| * |boostAct p i₀ 3| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hch_pos]
              _ ≤ Real.cosh p.1 * ‖boostAct p‖ + |Real.sinh p.1| * ‖boostAct p‖ :=
                  add_le_add (mul_le_mul_of_nonneg_left hb0 hch_pos)
                    (mul_le_mul_of_nonneg_left hb3 (abs_nonneg _))
              _ = Real.exp |p.1| * ‖boostAct p‖ := by rw [← add_mul, h_cs_sum]
          · dsimp
            nlinarith [norm_nonneg (boostAct p)]
          · dsimp
            nlinarith [norm_nonneg (boostAct p)]
          · dsimp
            calc |Real.sinh p.1 * boostAct p i₀ 0 + Real.cosh p.1 * boostAct p i₀ 3|
                ≤ |Real.sinh p.1 * boostAct p i₀ 0| + |Real.cosh p.1 * boostAct p i₀ 3| :=
                  abs_add_le _ _
              _ = |Real.sinh p.1| * |boostAct p i₀ 0| + Real.cosh p.1 * |boostAct p i₀ 3| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hch_pos]
              _ ≤ |Real.sinh p.1| * ‖boostAct p‖ + Real.cosh p.1 * ‖boostAct p‖ :=
                  add_le_add (mul_le_mul_of_nonneg_left hb0 (abs_nonneg _))
                    (mul_le_mul_of_nonneg_left hb3 hch_pos)
              _ = Real.exp |p.1| * ‖boostAct p‖ := by rw [← add_mul, add_comm, h_cs_sum]
        have h_gt_rp : R_pos + 1 < ‖boostAct p‖ := by
          dsimp [R_big] at hx_big
          nlinarith [norm_nonneg (boostAct p)]
        have hRg_le : R_g ≤ R_pos := le_max_left _ _
        linarith
      by_contra hne
      have h_in_ts : boostAct p ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) :=
        subset_tsupport _ (Function.mem_support.mpr hne)
      have h_cb := hRg_sub h_in_ts
      rw [Metric.mem_closedBall, dist_zero_right] at h_cb
      linarith
    have h_ind_zero : ∀ m_j : ℕ,
        iterProdSpaceFDeriv (Fin n → Fin 4 → ℝ) d_0 m_j F₀ =ᶠ[𝓝 (h, x)] 0 := by
      intro m_j
      induction m_j with
      | zero => exact h_ev0
      | succ m_j ih =>
        filter_upwards [ih.eventually_nhds] with q hq
        change fderiv ℝ (iterProdSpaceFDeriv (Fin n → Fin 4 → ℝ) d_0 m_j F₀) q (0, d_0) = 0
        rw [Filter.EventuallyEq.fderiv_eq hq]
        simp
    exact h_ind_zero j |>.eq_of_nhds
  let K_box : Set (ℝ × (Fin n → Fin 4 → ℝ)) :=
    Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin n → Fin 4 → ℝ) R_big
  have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK_nonemp : K_box.Nonempty :=
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, Metric.mem_closedBall_self hR_big_pos.le⟩
  have h_snd_bd : ∀ j : ℕ, ∃ M_j : ℝ, 0 ≤ M_j ∧
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ 1 → ∀ x : Fin n → Fin 4 → ℝ,
        ‖(((schwartzDirDerivCLM n d_0)^[j]) (u_fn h)) x‖ ≤ M_j * |h| ∧
          (R_big < ‖x‖ → (((schwartzDirDerivCLM n d_0)^[j]) (u_fn h)) x = 0) := by
    intro j
    let Fj := iterProdSpaceFDeriv (Fin n → Fin 4 → ℝ) d_0 j F₀
    have hFj_cd : ContDiff ℝ (⊤ : ℕ∞) Fj := contDiff_iterProdSpaceFDeriv d_0 j hF₀_cd
    let Fj_t : ℝ × (Fin n → Fin 4 → ℝ) → ℂ := fun p => fderiv ℝ Fj p (1, 0)
    have hFjt_cd : ContDiff ℝ (⊤ : ℕ∞) Fj_t :=
      (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Fin n → Fin 4 → ℝ))).contDiff.comp
        (hFj_cd.fderiv_right (by simp))
    let Fj_tt : ℝ × (Fin n → Fin 4 → ℝ) → ℂ := fun p => fderiv ℝ Fj_t p (1, 0)
    have hFjtt_cd : ContDiff ℝ (⊤ : ℕ∞) Fj_tt :=
      (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : Fin n → Fin 4 → ℝ))).contDiff.comp
        (hFjt_cd.fderiv_right (by simp))
    obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn hK_nonemp
      (continuous_norm.comp hFjtt_cd.continuous).continuousOn
    let M_j : ℝ := ‖Fj_tt p_max‖
    refine ⟨M_j, norm_nonneg _, fun {h} hh_ne hh_le x => ?_⟩
    have hu_eval : (((schwartzDirDerivCLM n d_0)^[j]) (u_fn h)) x =
        ((h⁻¹ : ℝ) : ℂ) * (Fj (h, x) - Fj (0, x)) - Fj_t (0, x) := by
      have h_lin : ∀ (L : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ]
            SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (k : ℕ)
          (a b c : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (r : ℝ),
          (L^[k]) (r • (a - b) - c) = r • ((L^[k]) a - (L^[k]) b) - (L^[k]) c := by
        intro L k a b c r
        induction k with
        | zero => rfl
        | succ k ih =>
          have h_rsm : L (r • ((L^[k]) a - (L^[k]) b)) = r • L ((L^[k]) a - (L^[k]) b) :=
            (L.restrictScalars ℝ).map_smul r _
          rw [Function.iterate_succ_apply', ih, map_sub, h_rsm, map_sub,
              Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply']
      have h_lin_app := congrArg (fun φ : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ => φ x)
        (h_lin (schwartzDirDerivCLM n d_0) j
          (schwartzLorentzCLM n (diagExpSL2C ((h / 2 : ℝ) : ℂ))⁻¹ g) g
          (schwartzBoostZGenCLM n g) h⁻¹)
      dsimp [u_fn]
      rw [h_lin_app, _root_.sub_apply, _root_.smul_apply, _root_.sub_apply]
      have h1 := hF₀_val j h x
      have h2 := hF₀_val j 0 x
      rw [hg0] at h2
      have h3 := hF_j_time0 j x
      dsimp [Fj, Fj_t]
      rw [← h1, ← h2, ← h3]
    have h_out : R_big < ‖x‖ → (((schwartzDirDerivCLM n d_0)^[j]) (u_fn h)) x = 0 := by
      intro hx_out
      rw [hu_eval]
      have hz_h := hF_j_zero_outside j hh_le hx_out
      have hz_0 := hF_j_zero_outside j (by norm_num : |(0 : ℝ)| ≤ 1) hx_out
      have hz_t0 : Fj_t (0, x) = 0 := by
        dsimp [Fj_t]
        rw [← deriv_slice_eq_prod hFj_cd 0 x]
        have h_ev_u : (fun u : ℝ => Fj (u, x)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℂ) := by
          filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
            with u hu
          exact hF_j_zero_outside j (abs_le.mpr ⟨hu.1.le, hu.2.le⟩) hx_out
        rw [h_ev_u.deriv_eq, deriv_const]
      dsimp [Fj] at hz_h hz_0 ⊢
      rw [hz_h, hz_0, hz_t0, sub_self, mul_zero, sub_self]
    refine ⟨?_, h_out⟩
    by_cases hx_cb : x ∈ Metric.closedBall (0 : Fin n → Fin 4 → ℝ) R_big
    · rw [hu_eval]
      let φ : ℝ → ℂ := fun r => Fj (r, x) - (r : ℂ) * Fj_t (0, x)
      have hφ_0 : φ 0 = Fj (0, x) := by simp [φ]
      have hφ_deriv : ∀ r : ℝ, |r| ≤ 1 →
          HasDerivAt φ (Fj_t (r, x) - Fj_t (0, x)) r ∧
            ‖Fj_t (r, x) - Fj_t (0, x)‖ ≤ M_j * |r| := by
        intro r hr_abs
        have hd1 : HasDerivAt (fun u : ℝ => Fj (u, x)) (Fj_t (r, x)) r := by
          have hd := (hFj_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
            ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))
          exact hd
        have hd2 : HasDerivAt (fun u : ℝ => (u : ℂ) * Fj_t (0, x)) (Fj_t (0, x)) r := by
          simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := r)).mul_const (Fj_t (0, x))
        refine ⟨hd1.sub hd2, ?_⟩
        let a_l := min 0 r
        let b_r := max 0 r
        have h_dt : ∀ s ∈ Set.Icc a_l b_r,
            HasDerivWithinAt (fun u : ℝ => Fj_t (u, x)) (Fj_tt (s, x)) (Set.Icc a_l b_r) s ∧
              ‖Fj_tt (s, x)‖ ≤ M_j := by
          intro s hs_icc
          have hs_abs : |s| ≤ 1 := by
            rcases le_total 0 r with hr0 | hr0
            · have h0s : 0 ≤ s := by simpa [a_l, hr0] using hs_icc.1
              have hsr : s ≤ r := by simpa [b_r, hr0] using hs_icc.2
              rw [abs_of_nonneg h0s]
              rw [abs_of_nonneg hr0] at hr_abs
              linarith
            · have hrs : r ≤ s := by simpa [a_l, hr0] using hs_icc.1
              have hs0 : s ≤ 0 := by simpa [b_r, hr0] using hs_icc.2
              rw [abs_of_nonpos hs0]
              rw [abs_of_nonpos hr0] at hr_abs
              linarith
          have hs_K : (s, x) ∈ K_box := ⟨abs_le.mp hs_abs, hx_cb⟩
          have hd_s : HasDerivAt (fun u : ℝ => Fj_t (u, x)) (Fj_tt (s, x)) s :=
            (hFjt_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
              ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
          exact ⟨hd_s.hasDerivWithinAt, hp_max hs_K⟩
        have hm := (convex_Icc a_l b_r).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs => (h_dt s hs).1) (fun s hs => (h_dt s hs).2)
          ⟨min_le_left 0 r, le_max_left 0 r⟩ ⟨min_le_right 0 r, le_max_right 0 r⟩
        simpa [sub_zero, Real.norm_eq_abs] using hm
      let a_h := min 0 h
      let b_h := max 0 h
      have h_abs_seg : ∀ r ∈ Set.Icc a_h b_h, |r| ≤ |h| := by
        intro r hr_s
        rcases le_total 0 h with hh0 | hh0
        · have h0r : 0 ≤ r := by simpa [a_h, hh0] using hr_s.1
          have hrh : r ≤ h := by simpa [b_h, hh0] using hr_s.2
          rw [abs_of_nonneg h0r, abs_of_nonneg hh0]
          exact hrh
        · have hhr : h ≤ r := by simpa [a_h, hh0] using hr_s.1
          have hr0 : r ≤ 0 := by simpa [b_h, hh0] using hr_s.2
          rw [abs_of_nonpos hr0, abs_of_nonpos hh0]
          linarith
      have hφ_diff_le : ‖φ h - φ 0‖ ≤ (M_j * |h|) * |h| := by
        have hm := (convex_Icc a_h b_h).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr => (hφ_deriv r ((h_abs_seg r hr).trans hh_le)).1.hasDerivWithinAt)
          (fun r hr => ((hφ_deriv r ((h_abs_seg r hr).trans hh_le)).2).trans
            (mul_le_mul_of_nonneg_left (h_abs_seg r hr) (norm_nonneg _)))
          ⟨min_le_left 0 h, le_max_left 0 h⟩ ⟨min_le_right 0 h, le_max_right 0 h⟩
        simpa [sub_zero, Real.norm_eq_abs] using hm
      have h_alg : ((h⁻¹ : ℝ) : ℂ) * (Fj (h, x) - Fj (0, x)) - Fj_t (0, x) =
          ((h⁻¹ : ℝ) : ℂ) * (φ h - φ 0) := by
        dsimp [φ]
        have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_ne
        push_cast
        field_simp [hh_c]
        ring
      rw [h_alg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      have hh_abs_pos : 0 < |h| := abs_pos.mpr hh_ne
      calc |h|⁻¹ * ‖φ h - φ 0‖
          ≤ |h|⁻¹ * ((M_j * |h|) * |h|) :=
            mul_le_mul_of_nonneg_left hφ_diff_le (inv_nonneg.mpr hh_abs_pos.le)
        _ = M_j * |h| := by field_simp [hh_abs_pos.ne']
    · have hx_out : R_big < ‖x‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_cb
        exact hx_cb
      rw [h_out hx_out, norm_zero]
      exact mul_nonneg (norm_nonneg _) (abs_nonneg h)
  let P_int := (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower
  let P_m : ℕ := (n - 1) * M_n
  let M_seq : ℕ → ℝ := fun j => (h_snd_bd j).choose
  have hM_nn : ∀ j, 0 ≤ M_seq j := fun j => (h_snd_bd j).choose_spec.1
  let B_coeff : ℕ → ℝ := fun j =>
    C_n * (4 * ((n : ℝ) + 1)) ^ P_m *
      (schwartzPolyWeightConst n P_m *
        (2 + R_big ^ P_m + R_big ^ P_int + R_big ^ (P_m + P_int)) * M_seq j)
  have hB_nn : ∀ j, 0 ≤ B_coeff j := fun j =>
    mul_nonneg (mul_nonneg hCn (by positivity))
      (mul_nonneg (mul_nonneg (schwartzPolyWeightConst_nonneg n P_m) (by positivity)) (hM_nn j))
  have h_coeff_le : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ 1 → ∀ j : ℕ,
      osBoundaryRayCoeff n M_n C_n (u_fn h) j ≤ B_coeff j * |h| := by
    intro h hh_ne hh_le j
    have hj_spec := (h_snd_bd j).choose_spec.2 hh_ne hh_le
    let uj := ((schwartzDirDerivCLM n d_0)^[j]) (u_fn h)
    have h_sem_k : ∀ k : ℕ, SchwartzMap.seminorm ℝ k 0 uj ≤ R_big ^ k * (M_seq j * |h|) := by
      intro k
      have hR_pow_nn : 0 ≤ R_big ^ k := pow_nonneg hR_big_pos.le k
      refine SchwartzMap.seminorm_le_bound ℝ k 0 uj
        (mul_nonneg hR_pow_nn (mul_nonneg (hM_nn j) (abs_nonneg h))) (fun x => ?_)
      rw [norm_iteratedFDeriv_zero]
      by_cases hx : ‖x‖ ≤ R_big
      · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hx k) (hj_spec x).1
          (norm_nonneg _) hR_pow_nn
      · push Not at hx
        change ‖x‖ ^ k * ‖uj x‖ ≤ _
        rw [(hj_spec x).2 hx, norm_zero, mul_zero]
        exact mul_nonneg hR_pow_nn (mul_nonneg (hM_nn j) (abs_nonneg h))
    have h_sem0 : SchwartzMap.seminorm ℝ 0 0 uj ≤ M_seq j * |h| := by
      simpa [pow_zero, one_mul] using h_sem_k 0
    have h_semPm := h_sem_k P_m
    have h_semP := h_sem_k P_int
    have h_semTot := h_sem_k (P_m + P_int)
    unfold osBoundaryRayCoeff schwartzPolyIntegralBound
    dsimp [B_coeff, P_m, d_0] at hj_spec h_sem0 h_semPm h_semP h_semTot ⊢
    have h_comb : 2 * SchwartzMap.seminorm ℝ 0 0 uj +
        SchwartzMap.seminorm ℝ P_int 0 uj +
        SchwartzMap.seminorm ℝ ((n - 1) * M_n + P_int) 0 uj ≤
        (2 + R_big ^ ((n - 1) * M_n) + R_big ^ P_int +
          R_big ^ ((n - 1) * M_n + P_int)) * (M_seq j * |h|) := by
      have hnn : 0 ≤ M_seq j * |h| := mul_nonneg (hM_nn j) (abs_nonneg h)
      have hR_nn : 0 ≤ R_big ^ ((n - 1) * M_n) * (M_seq j * |h|) :=
        mul_nonneg (pow_nonneg hR_big_pos.le _) hnn
      linarith
    calc C_n * (4 * ((n : ℝ) + 1)) ^ ((n - 1) * M_n) *
          (schwartzPolyWeightConst n ((n - 1) * M_n) *
            (2 * SchwartzMap.seminorm ℝ 0 0 uj +
              SchwartzMap.seminorm ℝ P_int 0 uj +
              SchwartzMap.seminorm ℝ ((n - 1) * M_n + P_int) 0 uj))
        ≤ C_n * (4 * ((n : ℝ) + 1)) ^ ((n - 1) * M_n) *
            (schwartzPolyWeightConst n ((n - 1) * M_n) *
              ((2 + R_big ^ ((n - 1) * M_n) + R_big ^ P_int +
                R_big ^ ((n - 1) * M_n + P_int)) * (M_seq j * |h|))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_comb (schwartzPolyWeightConst_nonneg n ((n - 1) * M_n)))
            (mul_nonneg hCn (by positivity))
      _ = C_n * (4 * ((n : ℝ) + 1)) ^ ((n - 1) * M_n) *
            (schwartzPolyWeightConst n ((n - 1) * M_n) *
              (2 + R_big ^ ((n - 1) * M_n) + R_big ^ P_int +
                R_big ^ ((n - 1) * M_n + P_int)) * M_seq j) * |h| := by ring
  let U_maj : ℝ → ℝ := fun r =>
    (2 : ℝ) ^ ((n - 1) * M_n) * (B_coeff 0 * |r|) +
      Distribution.odeLipschitzBound ((n - 1) * M_n) (fun j => B_coeff j * |r|) * (1 / 2)
  have hU_maj_cont : Continuous U_maj := by
    dsimp [U_maj]
    have h_abs_coeff : ∀ j, Continuous (fun r : ℝ => B_coeff j * |r|) :=
      fun j => continuous_const.mul continuous_abs
    exact (continuous_const.mul (h_abs_coeff 0)).add
      ((continuous_odeLipschitzBound ((n - 1) * M_n) h_abs_coeff).mul continuous_const)
  have hU_maj_zero : U_maj 0 = 0 := by
    dsimp [U_maj]
    have h0_fn : (fun j : ℕ => B_coeff j * |(0 : ℝ)|) = fun _ => 0 := by
      ext j
      simp
    rw [h0_fn, odeLipschitzBound_zero]
    simp
  have hU_lim : Tendsto U_maj (𝓝[≠] 0) (𝓝 0) :=
    (hU_maj_zero ▸ hU_maj_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hU_lim)
  have h_nhds_w : Set.Ioo (-1 : ℝ) 1 \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
    sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds (by norm_num) (by norm_num)) {0}
  filter_upwards [h_nhds_w] with h ⟨hh_ioo, hh_ne⟩
  have hh_abs : |h| ≤ 1 := abs_le.mpr ⟨hh_ioo.1.le, hh_ioo.2.le⟩
  have h_w_bd : ‖osReconstructedVal hOS D_mt n γ (u_fn h)‖ ≤
      (2 : ℝ) ^ ((n - 1) * M_n) * osBoundaryRayCoeff n M_n C_n (u_fn h) 0 +
        Distribution.odeLipschitzBound ((n - 1) * M_n)
          (osBoundaryRayCoeff n M_n C_n (u_fn h)) * (1 / 2) :=
    (exists_tendsto_osMultiTimeBoundaryH hOS D_mt hCn h_bd γ (u_fn h)).choose_spec.2.2
  have hL_mono := odeLipschitzBound_mono ((n - 1) * M_n) (h_coeff_le hh_ne hh_abs)
  have hc0 := h_coeff_le hh_ne hh_abs 0
  change ‖osReconstructedVal hOS D_mt n γ (u_fn h)‖ ≤ U_maj h
  dsimp [U_maj]
  have h_p2_pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((n - 1) * M_n) := by positivity
  linarith [mul_le_mul_of_nonneg_left hc0 h_p2_pos]


lemma differentiableOn_polydisc_eq_of_real_eq :
    ∀ (m : ℕ) {c : Fin m → ℝ} {ρ : ℝ} (_hρ : 0 < ρ) {G₁ G₂ : (Fin m → ℂ) → ℂ},
      DifferentiableOn ℂ G₁ (Metric.ball (fun j => (c j : ℂ)) ρ) →
      DifferentiableOn ℂ G₂ (Metric.ball (fun j => (c j : ℂ)) ρ) →
      (∀ x : Fin m → ℝ, (fun j => (x j : ℂ)) ∈ Metric.ball (fun j => (c j : ℂ)) ρ →
        G₁ (fun j => (x j : ℂ)) = G₂ (fun j => (x j : ℂ))) →
      ∀ z ∈ Metric.ball (fun j => (c j : ℂ)) ρ, G₁ z = G₂ z
  | 0, c, ρ, hρ, G₁, G₂, _, _, h_real, z, _ => by
    have hz : z = fun j => (c j : ℂ) := Subsingleton.elim _ _
    rw [hz]
    exact h_real c (Metric.mem_ball_self hρ)
  | m + 1, c, ρ, hρ, G₁, G₂, h₁, h₂, h_real, z, hz => by
    have h_cons_mem : ∀ {w : ℂ} {v : Fin m → ℂ},
        ‖w - (c 0 : ℂ)‖ < ρ →
        v ∈ Metric.ball (fun j : Fin m => (c j.succ : ℂ)) ρ →
        @Fin.cons m (fun _ => ℂ) w v ∈ Metric.ball (fun j => (c j : ℂ)) ρ := by
      intro w v hw hv
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ] at hv ⊢
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hw
      · simpa using hv j
    have hz_split : ‖z 0 - (c 0 : ℂ)‖ < ρ ∧
        Fin.tail z ∈ Metric.ball (fun j : Fin m => (c j.succ : ℂ)) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ] at hz
      refine ⟨by simpa using hz 0, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]
      intro j
      simpa [Fin.tail] using hz j.succ
    have h_cons_diff : ∀ (G : (Fin (m + 1) → ℂ) → ℂ),
        DifferentiableOn ℂ G (Metric.ball (fun j => (c j : ℂ)) ρ) →
        ∀ w : ℂ, ‖w - (c 0 : ℂ)‖ < ρ →
          DifferentiableOn ℂ (fun v : Fin m → ℂ => G (@Fin.cons m (fun _ => ℂ) w v))
            (Metric.ball (fun j : Fin m => (c j.succ : ℂ)) ρ) := by
      intro G hG w hw
      let L : (Fin m → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v => @Fin.cons m (fun _ => ℂ) w v - @Fin.cons m (fun _ => ℂ) w 0
            map_add' := fun u v => by
              ext i
              refine Fin.cases (by simp) (fun j => by simp) i
            map_smul' := fun s u => by
              ext i
              refine Fin.cases (by simp) (fun j => by simp) i }
      have h_aff : Differentiable ℂ (fun v : Fin m → ℂ => @Fin.cons m (fun _ => ℂ) w v) := by
        have h_eq : (fun v : Fin m → ℂ => @Fin.cons m (fun _ => ℂ) w v) =
            fun v => L v + @Fin.cons m (fun _ => ℂ) w 0 := by
          ext v i
          simp [L]
        rw [h_eq]
        exact L.differentiable.add (differentiable_const _)
      exact hG.comp h_aff.differentiableOn (fun v hv => h_cons_mem hw hv)
    have h_real_slice : ∀ r : ℝ, |r - c 0| < ρ →
        G₁ (@Fin.cons m (fun _ => ℂ) (r : ℂ) (Fin.tail z)) =
          G₂ (@Fin.cons m (fun _ => ℂ) (r : ℂ) (Fin.tail z)) := by
      intro r hr
      have hr_c : ‖(r : ℂ) - (c 0 : ℂ)‖ < ρ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hr
      exact differentiableOn_polydisc_eq_of_real_eq m hρ
        (h_cons_diff G₁ h₁ (r : ℂ) hr_c)
        (h_cons_diff G₂ h₂ (r : ℂ) hr_c)
        (fun x hx => by
          have h_coe : (@Fin.cons m (fun _ => ℂ) (r : ℂ) (fun j => (x j : ℂ))) =
              fun i => ((@Fin.cons m (fun _ => ℝ) r x) i : ℂ) := by
            ext i
            refine Fin.cases rfl (fun _ => rfl) i
          rw [h_coe]
          exact h_real (@Fin.cons m (fun _ => ℝ) r x) (h_coe ▸ h_cons_mem hr_c hx))
        (Fin.tail z) hz_split.2
    let D₀ : Set ℂ := Metric.ball (c 0 : ℂ) ρ
    have hD₀_open : IsOpen D₀ := Metric.isOpen_ball
    have hD₀_pre : IsPreconnected D₀ := (convex_ball (c 0 : ℂ) ρ).isPreconnected
    let L₀ : ℂ →L[ℂ] (Fin (m + 1) → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w => @Fin.cons m (fun _ => ℂ) w 0
          map_add' := fun a b => by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          map_smul' := fun s a => by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    have h_aff₀ : Differentiable ℂ (fun w : ℂ => @Fin.cons m (fun _ => ℂ) w (Fin.tail z)) := by
      have h_eq : (fun w : ℂ => @Fin.cons m (fun _ => ℂ) w (Fin.tail z)) =
          fun w => L₀ w + @Fin.cons m (fun _ => ℂ) 0 (Fin.tail z) := by
        ext w i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [L₀]
      rw [h_eq]
      exact L₀.differentiable.add (differentiable_const _)
    have h_maps₀ : Set.MapsTo (fun w : ℂ => @Fin.cons m (fun _ => ℂ) w (Fin.tail z)) D₀
        (Metric.ball (fun j => (c j : ℂ)) ρ) := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact h_cons_mem hw hz_split.2
    let φ : ℂ → ℂ := fun w =>
      G₁ (@Fin.cons m (fun _ => ℂ) w (Fin.tail z)) -
        G₂ (@Fin.cons m (fun _ => ℂ) w (Fin.tail z))
    have hφ_ana : AnalyticOnNhd ℂ φ D₀ :=
      ((h₁.comp h_aff₀.differentiableOn h_maps₀).sub
        (h₂.comp h_aff₀.differentiableOn h_maps₀)).analyticOnNhd hD₀_open
    let δ : ℝ := min (ρ / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hρ) zero_lt_one
    let r_seq : ℕ → ℝ := fun k => c 0 + δ / ((k : ℝ) + 1)
    let w_seq : ℕ → ℂ := fun k => (r_seq k : ℂ)
    have hw_tend : Tendsto w_seq atTop (𝓝 (c 0 : ℂ)) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto r_seq atTop (𝓝 (c 0)) := by
        simpa [r_seq, div_eq_mul_inv] using (h1.const_mul δ).const_add (c 0)
      exact (Complex.continuous_ofReal.tendsto (c 0)).comp h2
    have hw_ne : ∀ k : ℕ, w_seq k ≠ (c 0 : ℂ) := by
      intro k hk
      have hre := Complex.ofReal_inj.mp hk
      dsimp [r_seq] at hre
      have hpos : 0 < δ / ((k : ℝ) + 1) := div_pos hδ_pos (by positivity)
      linarith
    have hw_nhds : Tendsto w_seq atTop (𝓝[≠] (c 0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w_seq hw_tend
        (Filter.Eventually.of_forall hw_ne)
    have hw_zero : ∀ k : ℕ, φ (w_seq k) = 0 := by
      intro k
      have hr_lt : |r_seq k - c 0| < ρ := by
        have hpos : 0 < δ / ((k : ℝ) + 1) := div_pos hδ_pos (by positivity)
        have hle : δ / ((k : ℝ) + 1) ≤ δ :=
          div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hδ_lt : δ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
        dsimp [r_seq]
        rw [add_sub_cancel_left, abs_of_pos hpos]
        linarith
      exact sub_eq_zero.mpr (h_real_slice (r_seq k) hr_lt)
    have h_freq : ∃ᶠ w in 𝓝[≠] (c 0 : ℂ), φ w = 0 :=
      hw_nhds.frequently (Filter.Eventually.of_forall hw_zero).frequently
    have hc0_mem : (c 0 : ℂ) ∈ D₀ := Metric.mem_ball_self hρ
    have hz0_mem : z 0 ∈ D₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hz_split.1
    have h0_z := hφ_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hD₀_pre hc0_mem h_freq
      hz0_mem
    have h_cons_self : @Fin.cons m (fun _ => ℂ) (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
    dsimp [φ] at h0_z
    rw [h_cons_self] at h0_z
    exact sub_eq_zero.mp h0_z

def osComplexTimeZ (n : ℕ) (x : Fin n → Fin 4 → ℝ) (s : ℂ) : Fin n → ℂ :=
  fun i => (x i 0 : ℂ) + Complex.I * (i.val : ℂ) * s

lemma osComplexTimeZ_eq_osTimeZIm (n : ℕ) (x : Fin n → Fin 4 → ℝ) (s : ℂ) :
    osComplexTimeZ n x s =
      osTimeZIm n (x - s.im • tubeImDir n unit_time_vector) (s.re • osUnitTimeDir n) := by
  ext i
  dsimp [osComplexTimeZ, osTimeZIm, tubeImDir, unit_time_vector, osUnitTimeDir]
  conv_lhs => rw [← Complex.re_add_im s]
  push_cast
  have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  linear_combination (s.im : ℂ) * (i.val : ℂ) * hI2

lemma osComplexTimeZ_ofReal (n : ℕ) (x : Fin n → Fin 4 → ℝ) (t : ℝ) :
    osComplexTimeZ n x (t : ℂ) = osTimeZIm n x (t • osUnitTimeDir n) := by
  ext i
  dsimp [osComplexTimeZ, osTimeZIm, osUnitTimeDir]
  push_cast
  ring

lemma osComplexTimeZ_mem_osTimeOrderedC (n : ℕ) (x : Fin n → Fin 4 → ℝ) {s : ℂ} (hs : 0 < s.re) :
    osComplexTimeZ n x s ∈ osTimeOrderedC n := by
  rw [osComplexTimeZ_eq_osTimeZIm]
  exact osTimeZIm_mem_osTimeOrderedC _ (smul_osUnitTimeDir_mem_osTimeOrderedR n hs)

noncomputable def osComplexRayIntegral
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (s : ℂ) : ℂ :=
  ∫ x : Fin n → Fin 4 → ℝ,
    osMultiTimeTubeH hOS D_mt n α
      (fun i => spatialPart (x i)) (osComplexTimeZ n x s) * g x

lemma osComplexRayIntegral_ofReal
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (t : ℝ) :
    osComplexRayIntegral hOS D_mt n α g (t : ℂ) =
      ∫ x : Fin n → Fin 4 → ℝ, osMultiTimeBoundaryH hOS D_mt n α x t * g x := by
  dsimp [osComplexRayIntegral, osMultiTimeBoundaryH]
  simp_rw [osComplexTimeZ_ofReal]

lemma differentiableOn_osComplexRayIntegral
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    DifferentiableOn ℂ (osComplexRayIntegral hOS D_mt n α g)
      { s : ℂ | 0 < s.re } := by
  obtain ⟨C_n, M_n, hCn, h_os_bd⟩ := D_mt.growth_bound n
  let K_fn : (Fin n → Fin 4 → ℝ) → ℂ → ℂ := fun x s =>
    osMultiTimeTubeH hOS D_mt n α
      (fun i => spatialPart (x i)) (osComplexTimeZ n x s)
  have hK_diff_s : ∀ x : Fin n → Fin 4 → ℝ,
      DifferentiableOn ℂ (K_fn x) { s : ℂ | 0 < s.re } := by
    intro x
    let L_t : ℂ →L[ℂ] (Fin n → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun s i => Complex.I * (i.val : ℂ) * s
          map_add' := fun a b => by ext i; simp only [Pi.add_apply]; ring
          map_smul' := fun c a => by
            ext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
    have ht_diff : Differentiable ℂ (osComplexTimeZ n x) := by
      have h_eq : osComplexTimeZ n x = fun s => (fun i => (x i 0 : ℂ)) + L_t s := by
        ext s i; rfl
      rw [h_eq]
      exact (differentiable_const _).add L_t.differentiable
    exact (differentiableOn_osMultiTimeTubeH hOS D_mt n α
      (fun i => spatialPart (x i))).comp ht_diff.differentiableOn
        (fun s hs => osComplexTimeZ_mem_osTimeOrderedC n x hs)
  have hK_cont_x : ∀ {s : ℂ}, 0 < s.re → Continuous (fun x => K_fn x s) := by
    intro s hs
    have hc1 : Continuous (fun x : Fin n → Fin 4 → ℝ => fun i => spatialPart (x i)) :=
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply j.succ).comp (continuous_apply i)
    have hc2 : Continuous (fun x : Fin n → Fin 4 → ℝ => osComplexTimeZ n x s) :=
      continuous_pi fun i =>
        (Complex.continuous_ofReal.comp
          ((continuous_apply (0 : Fin 4)).comp (continuous_apply i))).add continuous_const
    exact (continuousOn_osMultiTimeTubeH hOS D_mt n α).comp_continuous
      (hc1.prodMk hc2) (fun x => ⟨trivial, osComplexTimeZ_mem_osTimeOrderedC n x hs⟩)
  intro s₀ hs₀
  change 0 < s₀.re at hs₀
  let r₀ : ℝ := s₀.re / 4
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  let u_min : ℝ := s₀.re / 2
  have hu_min_pos : 0 < u_min := half_pos hs₀
  let S_rad : ℝ := ‖s₀‖ + 2 * r₀
  let B_s : ℝ := C_n * ((1 + u_min⁻¹) * (2 * (1 + (n : ℝ) * S_rad))) ^ ((n - 1) * M_n)
  have hBs_bd : ∀ (x : Fin n → Fin 4 → ℝ) {s : ℂ},
      s ∈ Metric.ball s₀ (2 * r₀) → ‖K_fn x s‖ ≤ B_s * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
    intro x s hs_ball
    rw [Metric.mem_ball, dist_eq_norm] at hs_ball
    have hs_re_gt : u_min ≤ s.re := by
      have h1 : |s.re - s₀.re| < 2 * r₀ := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm (s - s₀)).trans_lt hs_ball
      have h2 := (abs_lt.mp h1).1
      dsimp [u_min, r₀] at h2 ⊢
      linarith
    have hs_pos : 0 < s.re := lt_of_lt_of_le hu_min_pos hs_re_gt
    have hs_norm : ‖s‖ ≤ S_rad := by
      have h1 : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by simpa using norm_add_le (s - s₀) s₀
      dsimp [S_rad]; linarith
    have h_zt_norm : ‖osComplexTimeZ n x s‖ ≤ ‖x‖ + (n : ℝ) * S_rad := by
      refine (pi_norm_le_iff_of_nonneg (by dsimp [S_rad]; positivity)).mpr fun i => ?_
      dsimp [osComplexTimeZ]
      have h1 : ‖(x i 0 : ℂ)‖ ≤ ‖x‖ := by
        rw [Complex.norm_real]
        exact (norm_le_pi_norm (x i) 0).trans (norm_le_pi_norm x i)
      have h2 : ‖Complex.I * (i.val : ℂ) * s‖ ≤ (n : ℝ) * S_rad := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
        exact mul_le_mul (by exact_mod_cast i.isLt.le) hs_norm (norm_nonneg s) (Nat.cast_nonneg n)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have h_mem := osComplexTimeZ_mem_osTimeOrderedC n x hs_pos
    have hb := norm_osMultiTimeTubeH_le hOS D_mt h_os_bd α (fun i => spatialPart (x i)) h_mem
    have h_gap : osTimeGapFactor n (osComplexTimeZ n x s) ≤ (1 + u_min⁻¹) ^ (n - 1) := by
      rw [osComplexTimeZ_eq_osTimeZIm]
      unfold osTimeGapFactor
      calc ∏ k : Fin (n - 1),
            (1 + ((osTimeZIm n (x - s.im • tubeImDir n unit_time_vector)
              (s.re • osUnitTimeDir n) ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im -
            (osTimeZIm n (x - s.im • tubeImDir n unit_time_vector)
              (s.re • osUnitTimeDir n) ⟨k.val, fin_sub_one_lt k⟩).im)⁻¹)
          ≤ ∏ _k : Fin (n - 1), (1 + u_min⁻¹) := by
            refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
            · have hk := sub_pos.mpr (osTimeZIm_mem_osTimeOrderedC
                (x - s.im • tubeImDir n unit_time_vector)
                (smul_osUnitTimeDir_mem_osTimeOrderedR n hs_pos) k)
              positivity
            · have h_df : (osTimeZIm n (x - s.im • tubeImDir n unit_time_vector)
                  (s.re • osUnitTimeDir n) ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im -
                (osTimeZIm n (x - s.im • tubeImDir n unit_time_vector)
                  (s.re • osUnitTimeDir n) ⟨k.val, fin_sub_one_lt k⟩).im = s.re := by
                dsimp [osTimeZIm, osUnitTimeDir]
                push_cast
                simp
                ring
              rw [h_df]
              gcongr
        _ = (1 + u_min⁻¹) ^ (n - 1) := by rw [Finset.prod_const, Finset.card_fin]
    have h_poly : osTimePolyFactor n (osComplexTimeZ n x s) ≤
        ((1 + u_min⁻¹) * (2 * (1 + (n : ℝ) * S_rad))) ^ (n - 1) * (1 + ‖x‖) ^ (n - 1) := by
      have h1 : 1 + 2 * ‖osComplexTimeZ n x s‖ ≤ (2 * (1 + (n : ℝ) * S_rad)) * (1 + ‖x‖) := by
        have hS_nn : 0 ≤ (n : ℝ) * S_rad := by dsimp [S_rad]; positivity
        nlinarith [norm_nonneg x]
      have h2 := pow_le_pow_left₀ (by positivity) h1 (n - 1)
      rw [mul_pow] at h2
      calc osTimePolyFactor n (osComplexTimeZ n x s)
          ≤ osTimeGapFactor n (osComplexTimeZ n x s) *
              (1 + 2 * ‖osComplexTimeZ n x s‖) ^ (n - 1) :=
            osTimePolyFactor_le_gap_mul_norm h_mem
        _ ≤ (1 + u_min⁻¹) ^ (n - 1) *
              ((2 * (1 + (n : ℝ) * S_rad)) ^ (n - 1) * (1 + ‖x‖) ^ (n - 1)) :=
            mul_le_mul h_gap h2 (by positivity) (by positivity)
        _ = ((1 + u_min⁻¹) * (2 * (1 + (n : ℝ) * S_rad))) ^ (n - 1) * (1 + ‖x‖) ^ (n - 1) := by
            rw [← mul_assoc, ← mul_pow]
    have h_pow := pow_le_pow_left₀ (osTimePolyFactor_nonneg h_mem) h_poly M_n
    rw [mul_pow, ← pow_mul, ← pow_mul] at h_pow
    calc ‖K_fn x s‖
        ≤ C_n * (osTimePolyFactor n (osComplexTimeZ n x s)) ^ M_n := hb
      _ ≤ C_n * (((1 + u_min⁻¹) * (2 * (1 + (n : ℝ) * S_rad))) ^ ((n - 1) * M_n) *
            (1 + ‖x‖) ^ ((n - 1) * M_n)) := mul_le_mul_of_nonneg_left h_pow hCn
      _ = B_s * (1 + ‖x‖) ^ ((n - 1) * M_n) := by dsimp [B_s]; ring
  have h_nhds : Metric.ball s₀ r₁ ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hr₁_pos
  have h_int_at : HasDerivAt (osComplexRayIntegral hOS D_mt n α g)
      (∫ x : Fin n → Fin 4 → ℝ, deriv (K_fn x) s₀ * g x) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ)
      (F := fun s x => K_fn x s * g x)
      (F' := fun s x => deriv (K_fn x) s * g x)
      (bound := fun x => (B_s / r₁) * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖))
      h_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [h_nhds] with s hs_b
      rw [Metric.mem_ball, dist_eq_norm] at hs_b
      have h_re : |s.re - s₀.re| < r₁ := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm (s - s₀)).trans_lt hs_b
      have hs_pos : 0 < s.re := by
        have h1 := (abs_lt.mp h_re).1
        dsimp [r₁, r₀] at h1
        linarith
      exact ((hK_cont_x hs_pos).mul g.continuous).aestronglyMeasurable
    · refine ((integrable_one_add_norm_pow_mul_schwartz n ((n - 1) * M_n) g).const_mul B_s).mono'
        ((hK_cont_x hs₀).mul g.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      calc ‖K_fn x s₀‖ * ‖g x‖
          ≤ (B_s * (1 + ‖x‖) ^ ((n - 1) * M_n)) * ‖g x‖ :=
            mul_le_mul_of_nonneg_right
              (hBs_bd x (Metric.mem_ball_self (by linarith))) (norm_nonneg _)
        _ = B_s * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖) := by ring
    · let eps_q : ℕ → ℝ := fun k => (r₁ / 2) / ((k : ℝ) + 1)
      have heps_pos : ∀ k, 0 < eps_q k := fun k => by dsimp [eps_q]; positivity
      have heps_tend : Tendsto eps_q atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [eps_q, div_eq_mul_inv] using h1.const_mul (r₁ / 2)
      have h_meas_d : AEStronglyMeasurable (fun x => deriv (K_fn x) s₀) volume := by
        refine aestronglyMeasurable_of_tendsto_ae atTop
          (f := fun k x => ((eps_q k : ℂ))⁻¹ * (K_fn x (s₀ + eps_q k) - K_fn x s₀))
          (fun k => ?_) (Filter.Eventually.of_forall fun x => ?_)
        · have hs_k : 0 < (s₀ + (eps_q k : ℂ)).re := by
            simp only [Complex.add_re, Complex.ofReal_re]
            linarith [heps_pos k]
          exact (continuous_const.mul
            ((hK_cont_x hs_k).sub (hK_cont_x hs₀))).aestronglyMeasurable
        · have hd_at : HasDerivAt (K_fn x) (deriv (K_fn x) s₀) s₀ :=
            ((hK_diff_s x).differentiableAt
              ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀)).hasDerivAt
          have hc_tend : Tendsto (fun k : ℕ => (eps_q k : ℂ)) atTop (𝓝[≠] (0 : ℂ)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by simpa [Function.comp_def] using
                (Complex.continuous_ofReal.tendsto 0).comp heps_tend)
              (Filter.Eventually.of_forall fun k => Complex.ofReal_ne_zero.mpr (heps_pos k).ne')
          exact (hd_at.tendsto_slope_zero.comp hc_tend).congr (fun k => by
            dsimp [Function.comp_def])
      exact h_meas_d.mul g.continuous.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x s hs_b => ?_
      rw [Metric.mem_ball, dist_eq_norm] at hs_b
      have h_sub_2r : Metric.ball s r₀ ⊆ Metric.ball s₀ (2 * r₀) := by
        intro w hw
        rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
        have h_tri : ‖w - s₀‖ ≤ ‖w - s‖ + ‖s - s₀‖ := by
          simpa using norm_add_le (w - s) (s - s₀)
        dsimp [r₁] at hs_b
        linarith
      have h_re_sub : Metric.ball s r₀ ⊆ { w : ℂ | 0 < w.re } := by
        intro w hw
        have hw2 := h_sub_2r hw
        rw [Metric.mem_ball, dist_eq_norm] at hw2
        have h1 : |w.re - s₀.re| < 2 * r₀ := by
          rw [← Complex.sub_re]
          exact (Complex.abs_re_le_norm (w - s₀)).trans_lt hw2
        have h2 := (abs_lt.mp h1).1
        change 0 < w.re
        dsimp [r₀] at h2
        linarith
      have h_dc : DiffContOnCl ℂ (K_fn x) (Metric.ball s r₁) := by
        have h_diff_r₀ : DifferentiableOn ℂ (K_fn x) (Metric.ball s r₀) :=
          (hK_diff_s x).mono h_re_sub
        have h_cl : closure (Metric.ball s r₁) ⊆ Metric.ball s r₀ :=
          Metric.closure_ball_subset_closedBall.trans
            (Metric.closedBall_subset_ball (by dsimp [r₁]; linarith))
        exact ⟨h_diff_r₀.mono (Metric.ball_subset_ball (by dsimp [r₁]; linarith)),
          h_diff_r₀.continuousOn.mono h_cl⟩
      have h_sph : ∀ w ∈ Metric.sphere s r₁, ‖K_fn x w‖ ≤ B_s * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
        intro w hw
        have hw_n : dist w s = r₁ := Metric.mem_sphere.mp hw
        exact hBs_bd x (h_sub_2r (Metric.mem_ball.mpr (by dsimp [r₁] at hw_n; linarith)))
      have h_cau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr₁_pos h_dc h_sph
      rw [norm_mul]
      calc ‖deriv (K_fn x) s‖ * ‖g x‖
          ≤ (B_s * (1 + ‖x‖) ^ ((n - 1) * M_n) / r₁) * ‖g x‖ :=
            mul_le_mul_of_nonneg_right h_cau (norm_nonneg _)
        _ = (B_s / r₁) * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖) := by ring
    · exact (integrable_one_add_norm_pow_mul_schwartz n ((n - 1) * M_n) g).const_mul (B_s / r₁)
    · refine Filter.Eventually.of_forall fun x s hs_b => ?_
      rw [Metric.mem_ball, dist_eq_norm] at hs_b
      have h_re : |s.re - s₀.re| < r₁ := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm (s - s₀)).trans_lt hs_b
      have hs_pos : 0 < s.re := by
        have h1 := (abs_lt.mp h_re).1
        dsimp [r₁, r₀] at h1
        linarith
      exact (((hK_diff_s x).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          hs_pos)).hasDerivAt).mul_const (g x)
  exact h_int_at.differentiableAt.differentiableWithinAt

noncomputable def repDiagEntry (R : HolomorphicLorentzRep ι) (n : ℕ)
    (α β : Fin n → ι) (w : ℂ) : ℂ :=
  repTensorHom R n (diagExpSL2C w, diagExpSL2C w) α β

lemma repDiagEntry_zero (R : HolomorphicLorentzRep ι) (n : ℕ) (α β : Fin n → ι) :
    repDiagEntry R n α β 0 = if α = β then 1 else 0 := by
  dsimp [repDiagEntry]
  rw [diagExpSL2C_zero, Prod.mk_one_one, map_one, Matrix.one_apply]

lemma repDiagEntry_add (R : HolomorphicLorentzRep ι) (n : ℕ) (α γ : Fin n → ι) (w₁ w₂ : ℂ) :
    repDiagEntry R n α γ (w₁ + w₂) =
      ∑ β : Fin n → ι, repDiagEntry R n α β w₁ * repDiagEntry R n β γ w₂ := by
  dsimp [repDiagEntry]
  have h_prod : (diagExpSL2C (w₁ + w₂), diagExpSL2C (w₁ + w₂)) =
      (diagExpSL2C w₁, diagExpSL2C w₁) * (diagExpSL2C w₂, diagExpSL2C w₂) := by
    rw [diagExpSL2C_add]
    rfl
  rw [h_prod, map_mul, Matrix.mul_apply]

lemma repDiagEntry_real_eq_rep (R : HolomorphicLorentzRep ι) (n : ℕ) (α β : Fin n → ι) (r : ℝ) :
    repDiagEntry R n α β (r : ℂ) = ∏ i : Fin n, R.rep (diagExpSL2C (r : ℂ)) (α i) (β i) := by
  dsimp [repDiagEntry, repTensorHom]
  change (∏ i : Fin n, R.σ (diagExpSL2C (r : ℂ), diagExpSL2C (r : ℂ)) (α i) (β i)) = _
  refine Finset.prod_congr (M := ℂ) rfl fun i _ => ?_
  rw [HolomorphicLorentzRep.rep_apply, sl2c_conj_diagExpSL2C_real]

lemma repDiagEntry_boostHalf_eq (R : HolomorphicLorentzRep ι) (n : ℕ) (α β : Fin n → ι) (θ : ℝ) :
    repDiagEntry R n α β (-(Complex.I * (θ : ℂ) / 2)) =
      ∏ i : Fin n, R.σ (su2ToSL2C (boostHalfSU2 θ), su2ToSL2C (boostHalfSU2 θ)) (α i) (β i) := by
  dsimp [repDiagEntry, repTensorHom]
  change (∏ i : Fin n, R.σ (diagExpSL2C (-(Complex.I * (θ : ℂ) / 2)),
    diagExpSL2C (-(Complex.I * (θ : ℂ) / 2))) (α i) (β i)) = _
  refine Finset.prod_congr (M := ℂ) rfl fun i _ => ?_
  rw [su2ToSL2C_boostHalfSU2]
  rfl

lemma differentiable_repDiagEntry (R : HolomorphicLorentzRep ι) (n : ℕ) (α β : Fin n → ι) :
    Differentiable ℂ (repDiagEntry R n α β) := by
  have hd_ent : ∀ r s : Fin 2,
      Differentiable ℂ (fun w : ℂ => ((diagExpSL2C w : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) r s) := by
    intro r s
    fin_cases r <;> fin_cases s <;> dsimp [diagExpSL2C]
    · exact Complex.differentiable_exp
    · exact differentiable_const (0 : ℂ)
    · exact differentiable_const (0 : ℂ)
    · exact Complex.differentiable_exp.comp differentiable_neg
  exact differentiable_isPoly_comp (isPoly_repTensorHom_entry R n α β)
    (g := fun w => (diagExpSL2C w, diagExpSL2C w)) hd_ent hd_ent

noncomputable def dRepDiag (R : HolomorphicLorentzRep ι) (n : ℕ) (α β : Fin n → ι) : ℂ :=
  deriv (repDiagEntry R n α β) 0

lemma hasDerivAt_repDiagEntry_neg_real_half (R : HolomorphicLorentzRep ι) (n : ℕ)
    (α β : Fin n → ι) :
    HasDerivAt (fun h : ℝ => repDiagEntry R n α β ((-h / 2 : ℝ) : ℂ))
      (-((2 : ℂ)⁻¹ * dRepDiag R n α β)) 0 := by
  let g_in : ℝ → ℂ := fun h => ((-h / 2 : ℝ) : ℂ)
  have hdf : HasFDerivAt (repDiagEntry R n α β)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dRepDiag R n α β)) (g_in 0) := by
    have hz : g_in 0 = 0 := by dsimp [g_in]; norm_num
    rw [hz]
    exact (differentiable_repDiagEntry R n α β 0).hasDerivAt.hasFDerivAt
  have hd_in : HasDerivAt g_in (-(2 : ℂ)⁻¹) 0 := by
    have hc1 : HasDerivAt (fun h : ℝ => (h : ℂ)) 1 0 :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have h_eq : g_in = fun h : ℝ => -(h : ℂ) / 2 := by
      ext h
      dsimp [g_in]
      push_cast
      ring
    rw [h_eq]
    exact ((hc1.neg).div_const (2 : ℂ)).congr_deriv (by ring)
  have h_comp := (hdf.restrictScalars ℝ).comp_hasDerivAt 0 hd_in
  exact h_comp.congr_deriv (by
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul]
    ring)

lemma hasDerivAt_repDiagEntry_boostHalf (R : HolomorphicLorentzRep ι) (n : ℕ)
    (α β : Fin n → ι) :
    HasDerivAt (fun θ : ℝ => repDiagEntry R n α β (-(Complex.I * (θ : ℂ) / 2)))
      (-(Complex.I * (2 : ℂ)⁻¹ * dRepDiag R n α β)) 0 := by
  let g_in : ℝ → ℂ := fun θ => -(Complex.I * (θ : ℂ) / 2)
  have hdf : HasFDerivAt (repDiagEntry R n α β)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dRepDiag R n α β)) (g_in 0) := by
    have hz : g_in 0 = 0 := by dsimp [g_in]; simp
    rw [hz]
    exact (differentiable_repDiagEntry R n α β 0).hasDerivAt.hasFDerivAt
  have hd_in : HasDerivAt g_in (-(Complex.I * (2 : ℂ)⁻¹)) 0 := by
    have hc1 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 0 :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    exact (((hc1.const_mul Complex.I).div_const (2 : ℂ)).neg).congr_deriv (by ring)
  have h_comp := (hdf.restrictScalars ℝ).comp_hasDerivAt 0 hd_in
  exact h_comp.congr_deriv (by
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul]
    ring)

lemma mzCrossRadius_scale (N : ℕ) {r : ℝ} (hr : 0 < r) :
    mzCrossRadius N r r = r * mzCrossRadius N 1 1 := by
  dsimp [mzCrossRadius]
  have hdiv : r / (2 * r) = (1 : ℝ) / (2 * 1) := by
    field_simp [hr.ne']
  rw [hdiv, one_mul]

lemma integral_dirDeriv_compact_schwartz_eq {n P_B : ℕ}
    {B dB : (Fin n → Fin 4 → ℝ) → ℂ} (hB_cont : Continuous B)
    {M_B : ℝ} (hMB_nn : 0 ≤ M_B)
    (hB_bound : ∀ x : Fin n → Fin 4 → ℝ, ‖B x‖ ≤ M_B * (1 + ‖x‖) ^ P_B)
    (v : Fin n → Fin 4 → ℝ) (hv_norm : ‖v‖ ≤ 1)
    {R_box C_d : ℝ} (_hR_pos : 0 < R_box) (hCd_nn : 0 ≤ C_d)
    (hB_deriv : ∀ x : Fin n → Fin 4 → ℝ, ‖x‖ ≤ R_box + 1 →
      HasDerivAt (fun u : ℝ => B (x + u • v)) (dB x) 0 ∧ ‖dB x‖ ≤ C_d)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hg_supp : tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Metric.closedBall 0 R_box) :
    (∫ x : Fin n → Fin 4 → ℝ, (if ‖x‖ ≤ R_box then dB x else 0) * g x) =
      -∫ x : Fin n → Fin 4 → ℝ, B x * schwartzDirDerivCLM n v g x := by
  let φ : ℝ → ℂ := fun u => ∫ x : Fin n → Fin 4 → ℝ, B (x + u • v) * g x
  have hφ_shift : ∀ u : ℝ, φ u = ∫ x : Fin n → Fin 4 → ℝ, B x * g (x - u • v) := by
    intro u
    dsimp [φ]
    have h_eq : (fun x : Fin n → Fin 4 → ℝ => B (x + u • v) * g x) =
        fun x => B (x + u • v) * g ((x + u • v) - u • v) := by
      ext x
      rw [add_sub_cancel_right]
    rw [h_eq]
    exact MeasureTheory.integral_add_right_eq_self
      (fun y => B y * g (y - u • v)) (u • v)
  have h_nhds : Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have h_d1 : HasDerivAt φ
      (∫ x : Fin n → Fin 4 → ℝ, (if ‖x‖ ≤ R_box then dB x else 0) * g x) 0 := by
    have h_d0 : (∫ x : Fin n → Fin 4 → ℝ, (if ‖x‖ ≤ R_box then dB x else 0) * g x) =
        ∫ x : Fin n → Fin 4 → ℝ,
          (if ‖x‖ ≤ R_box then dB (x + (0 : ℝ) • v) else 0) * g x := by
      simp only [zero_smul, add_zero]
    rw [h_d0]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℝ)
      (F := fun u x => B (x + u • v) * g x)
      (F' := fun u x => (if ‖x‖ ≤ R_box then dB (x + u • v) else 0) * g x)
      (bound := fun x => C_d * ‖g x‖)
      h_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [h_nhds] with u _
      exact ((hB_cont.comp (continuous_id.add continuous_const)).mul
        g.continuous).aestronglyMeasurable
    · have hc_0 : Continuous (fun x => B (x + (0 : ℝ) • v) * g x) :=
        (hB_cont.comp (continuous_id.add continuous_const)).mul g.continuous
      refine ((integrable_one_add_norm_pow_mul_schwartz n P_B g).const_mul M_B).mono'
        hc_0.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      simp only [zero_smul, add_zero, norm_mul]
      calc ‖B x‖ * ‖g x‖ ≤ (M_B * (1 + ‖x‖) ^ P_B) * ‖g x‖ :=
            mul_le_mul_of_nonneg_right (hB_bound x) (norm_nonneg _)
        _ = M_B * ((1 + ‖x‖) ^ P_B * ‖g x‖) := by ring
    · let eps_q : ℕ → ℝ := fun k => (1 / 4 : ℝ) / ((k : ℝ) + 1)
      have heps_pos : ∀ k, 0 < eps_q k := fun k => by dsimp [eps_q]; positivity
      have heps_tend : Tendsto eps_q atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [eps_q, div_eq_mul_inv] using h1.const_mul (1 / 4 : ℝ)
      have h_meas_ind : AEStronglyMeasurable
          (fun x : Fin n → Fin 4 → ℝ => if ‖x‖ ≤ R_box then dB x else 0) volume := by
        have h_closed : MeasurableSet {x : Fin n → Fin 4 → ℝ | ‖x‖ ≤ R_box} :=
          (isClosed_le continuous_norm continuous_const).measurableSet
        refine aestronglyMeasurable_of_tendsto_ae atTop
          (f := fun k x => Set.indicator {y | ‖y‖ ≤ R_box}
            (fun y => ((eps_q k)⁻¹ : ℝ) • (B (y + eps_q k • v) - B y)) x)
          (fun k => ?_) (Filter.Eventually.of_forall fun x => ?_)
        · have hc_k : Continuous
              (fun y => ((eps_q k)⁻¹ : ℝ) • (B (y + eps_q k • v) - B y)) := by fun_prop
          exact hc_k.aestronglyMeasurable.indicator h_closed
        · by_cases hx : ‖x‖ ≤ R_box
          · have hx_mem : x ∈ {y : Fin n → Fin 4 → ℝ | ‖y‖ ≤ R_box} := hx
            simp only [hx, ↓reduceIte, Set.indicator_of_mem hx_mem]
            have hd0 := (hB_deriv x (by linarith)).1
            have hc_nhds : Tendsto eps_q atTop (𝓝[≠] (0 : ℝ)) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within eps_q heps_tend
                (Filter.Eventually.of_forall fun k => (heps_pos k).ne')
            exact (hd0.tendsto_slope_zero.comp hc_nhds).congr (fun k => by
              dsimp [Function.comp_def]
              simp)
          · have hx_nmem : x ∉ {y : Fin n → Fin 4 → ℝ | ‖y‖ ≤ R_box} := hx
            simp only [hx, ↓reduceIte, Set.indicator_of_notMem hx_nmem]
            exact tendsto_const_nhds
      simp only [zero_smul, add_zero]
      exact h_meas_ind.mul g.continuous.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x u hu => ?_
      rw [norm_mul]
      by_cases hx : ‖x‖ ≤ R_box
      · simp only [hx, ↓reduceIte]
        have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h_xu : ‖x + u • v‖ ≤ R_box + 1 := by
          calc ‖x + u • v‖ ≤ ‖x‖ + ‖u • v‖ := norm_add_le _ _
            _ = ‖x‖ + |u| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ R_box + (1 / 2) * 1 :=
                add_le_add hx (mul_le_mul hu_abs hv_norm (norm_nonneg v) (by norm_num))
            _ ≤ R_box + 1 := by linarith
        exact mul_le_mul_of_nonneg_right (hB_deriv (x + u • v) h_xu).2 (norm_nonneg _)
      · simp only [hx, ↓reduceIte, norm_zero, zero_mul]
        exact mul_nonneg hCd_nn (norm_nonneg _)
    · exact g.integrable.norm.const_mul C_d
    · refine Filter.Eventually.of_forall fun x u hu => ?_
      by_cases hx : ‖x‖ ≤ R_box
      · simp only [hx, ↓reduceIte]
        have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h_xu : ‖x + u • v‖ ≤ R_box + 1 := by
          calc ‖x + u • v‖ ≤ ‖x‖ + ‖u • v‖ := norm_add_le _ _
            _ = ‖x‖ + |u| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ R_box + (1 / 2) * 1 :=
                add_le_add hx (mul_le_mul hu_abs hv_norm (norm_nonneg v) (by norm_num))
            _ ≤ R_box + 1 := by linarith
        have hd0 := (hB_deriv (x + u • v) h_xu).1
        have hd_in : HasDerivAt (fun s : ℝ => s - u) 1 u := by
          simpa using (hasDerivAt_id u).sub_const u
        have hd_comp := hd0.scomp_of_eq u hd_in (sub_self u).symm
        have h_fn_eq : ((fun w : ℝ => B ((x + u • v) + w • v)) ∘ (fun s : ℝ => s - u)) =
            fun s => B (x + s • v) := by
          ext s
          dsimp [Function.comp_def]
          congr 1
          rw [sub_smul]
          abel
        rw [h_fn_eq, one_smul] at hd_comp
        exact hd_comp.mul_const (g x)
      · simp only [hx, ↓reduceIte, zero_mul]
        have hgx : g x = 0 := by
          by_contra hne
          have hm := hg_supp (subset_tsupport _ (Function.mem_support.mpr hne))
          rw [Metric.mem_closedBall, dist_zero_right] at hm
          exact hx hm
        simp only [hgx, mul_zero]
        exact hasDerivAt_const u (0 : ℂ)
  let dg := schwartzDirDerivCLM n (-v) g
  let P_int : ℕ := (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower
  let P_tot : ℕ := P_B + P_int
  let S_dg : ℝ := (2 : ℝ) ^ P_tot *
    (SchwartzMap.seminorm ℝ 0 0 dg + SchwartzMap.seminorm ℝ P_tot 0 dg)
  have h_d2 : HasDerivAt φ (∫ x : Fin n → Fin 4 → ℝ, B x * dg x) 0 := by
    rw [funext hφ_shift]
    have h_val0 : (∫ x : Fin n → Fin 4 → ℝ, B x * dg x) =
        ∫ x : Fin n → Fin 4 → ℝ, B x * dg (x - (0 : ℝ) • v) := by
      simp only [zero_smul, sub_zero]
    rw [h_val0]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℝ)
      (F := fun u x => B x * g (x - u • v))
      (F' := fun u x => B x * dg (x - u • v))
      (bound := fun x => (M_B * S_dg * (2 : ℝ) ^ P_tot) * (1 + ‖x‖) ^ (-(P_int : ℝ)))
      h_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [h_nhds] with u _
      exact (hB_cont.mul (g.continuous.comp
        (continuous_id.sub continuous_const))).aestronglyMeasurable
    · refine ((integrable_one_add_norm_pow_mul_schwartz n P_B g).const_mul M_B).mono'
        (hB_cont.mul (g.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [zero_smul, sub_zero, norm_mul]
      calc ‖B x‖ * ‖g x‖ ≤ (M_B * (1 + ‖x‖) ^ P_B) * ‖g x‖ :=
            mul_le_mul_of_nonneg_right (hB_bound x) (norm_nonneg _)
        _ = M_B * ((1 + ‖x‖) ^ P_B * ‖g x‖) := by ring
    · simp only [zero_smul, sub_zero]
      exact (Continuous.mul hB_cont dg.continuous :
        Continuous (fun x => B x * dg x)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x u hu => ?_
      have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      let y := x - u • v
      have hy_dg : (1 + ‖y‖) ^ P_tot * ‖dg y‖ ≤ S_dg := by
        have h00 : ‖y‖ ^ 0 * ‖dg y‖ ≤ SchwartzMap.seminorm ℝ 0 0 dg := by
          simpa [norm_iteratedFDeriv_zero] using dg.le_seminorm ℝ 0 0 y
        have hP0 : ‖y‖ ^ P_tot * ‖dg y‖ ≤ SchwartzMap.seminorm ℝ P_tot 0 dg := by
          simpa [norm_iteratedFDeriv_zero] using dg.le_seminorm ℝ P_tot 0 y
        calc (1 + ‖y‖) ^ P_tot * ‖dg y‖
            ≤ ((2 : ℝ) ^ P_tot * (‖y‖ ^ 0 + ‖y‖ ^ P_tot)) * ‖dg y‖ :=
              mul_le_mul_of_nonneg_right (one_add_norm_pow_le_two_pow_mul P_tot y) (norm_nonneg _)
          _ = (2 : ℝ) ^ P_tot * (‖y‖ ^ 0 * ‖dg y‖ + ‖y‖ ^ P_tot * ‖dg y‖) := by ring
          _ ≤ S_dg := mul_le_mul_of_nonneg_left (add_le_add h00 hP0) (by positivity)
      have hx_le : 1 + ‖x‖ ≤ 2 * (1 + ‖y‖) := by
        have hx_eq : x = y + u • v := by simp [y]
        have h1 : ‖x‖ ≤ ‖y‖ + ‖u • v‖ := hx_eq ▸ norm_add_le y (u • v)
        have h2 : ‖u • v‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left hv_norm (abs_nonneg u)).trans
            ((mul_one |u|).symm ▸ hu_abs)
        nlinarith [norm_nonneg y]
      have h_pow : (1 + ‖x‖) ^ P_tot ≤ (2 : ℝ) ^ P_tot * (1 + ‖y‖) ^ P_tot :=
        (pow_le_pow_left₀ (by positivity) hx_le P_tot).trans_eq (mul_pow _ _ P_tot)
      have h_dg_le : (1 + ‖x‖) ^ P_B * ‖dg y‖ ≤
          (S_dg * (2 : ℝ) ^ P_tot) * (1 + ‖x‖) ^ (-(P_int : ℝ)) := by
        have h1x_pos : (0 : ℝ) < (1 + ‖x‖) ^ P_int := by positivity
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ h1x_pos]
        have h_exp : (1 + ‖x‖) ^ P_B * ‖dg y‖ * (1 + ‖x‖) ^ P_int =
            (1 + ‖x‖) ^ P_tot * ‖dg y‖ := by dsimp [P_tot]; rw [pow_add]; ring
        rw [h_exp]
        calc (1 + ‖x‖) ^ P_tot * ‖dg y‖
            ≤ ((2 : ℝ) ^ P_tot * (1 + ‖y‖) ^ P_tot) * ‖dg y‖ :=
              mul_le_mul_of_nonneg_right h_pow (norm_nonneg _)
          _ = (2 : ℝ) ^ P_tot * ((1 + ‖y‖) ^ P_tot * ‖dg y‖) := by ring
          _ ≤ (2 : ℝ) ^ P_tot * S_dg := mul_le_mul_of_nonneg_left hy_dg (by positivity)
          _ = S_dg * (2 : ℝ) ^ P_tot := mul_comm _ _
      rw [norm_mul]
      calc ‖B x‖ * ‖dg y‖
          ≤ (M_B * (1 + ‖x‖) ^ P_B) * ‖dg y‖ :=
            mul_le_mul_of_nonneg_right (hB_bound x) (norm_nonneg _)
        _ = M_B * ((1 + ‖x‖) ^ P_B * ‖dg y‖) := by ring
        _ ≤ M_B * ((S_dg * (2 : ℝ) ^ P_tot) * (1 + ‖x‖) ^ (-(P_int : ℝ))) :=
            mul_le_mul_of_nonneg_left h_dg_le hMB_nn
        _ = (M_B * S_dg * (2 : ℝ) ^ P_tot) * (1 + ‖x‖) ^ (-(P_int : ℝ)) := by ring
    · exact ((volume : Measure (Fin n → Fin 4 → ℝ)).integrable_pow_neg_integrablePower).const_mul _
    · refine Filter.Eventually.of_forall fun x u _ => ?_
      have hd_sub : HasDerivAt (fun r : ℝ => x - r • v) (-v) u := by
        rw [hasDerivAt_pi]
        intro i
        rw [hasDerivAt_pi]
        intro μ
        simpa using ((hasDerivAt_id u).mul_const (v i μ)).const_sub (x i μ)
      have hd_g : HasDerivAt (fun r : ℝ => g (x - r • v)) (dg (x - u • v)) u :=
        g.differentiableAt.hasFDerivAt.comp_hasDerivAt u hd_sub
      exact hd_g.const_mul (B x)
  have h_eq := h_d1.unique h_d2
  have h_neg : (∫ x : Fin n → Fin 4 → ℝ, B x * dg x) =
      -∫ x : Fin n → Fin 4 → ℝ, B x * schwartzDirDerivCLM n v g x := by
    have h_pt : (fun x : Fin n → Fin 4 → ℝ => B x * dg x) =
        fun x => -(B x * schwartzDirDerivCLM n v g x) := by
      ext x
      change B x * (schwartzDirDerivCLM n (-v) g) x = _
      rw [schwartzDirDerivCLM_apply, schwartzDirDerivCLM_apply, map_neg, mul_neg]
    rw [h_pt, MeasureTheory.integral_neg]
  exact h_eq.trans h_neg


def mzIdxP (n : ℕ) (i : Fin n) : Fin (2 * n) :=
  ⟨i.val, by omega⟩

def mzIdxQ (n : ℕ) (i : Fin n) : Fin (2 * n) :=
  ⟨n + i.val, by omega⟩

def mzCombinePQ (n : ℕ) {α_t : Type*} (p q : Fin n → α_t) : Fin (2 * n) → α_t :=
  fun m => if hm : m.val < n then p ⟨m.val, hm⟩ else q ⟨m.val - n, by omega⟩

@[simp]
lemma mzCombinePQ_idxP (n : ℕ) {α_t : Type*} (p q : Fin n → α_t) (i : Fin n) :
    mzCombinePQ n p q (mzIdxP n i) = p i := by
  dsimp [mzCombinePQ, mzIdxP]
  rw [dite_eq_left i.isLt]

@[simp]
lemma mzCombinePQ_idxQ (n : ℕ) {α_t : Type*} (p q : Fin n → α_t) (i : Fin n) :
    mzCombinePQ n p q (mzIdxQ n i) = q i := by
  dsimp [mzCombinePQ, mzIdxQ]
  rw [dite_eq_right (by omega)]
  congr 1
  ext
  dsimp
  omega

lemma mzCombinePQ_eta (n : ℕ) {α_t : Type*} (z : Fin (2 * n) → α_t) :
    mzCombinePQ n (fun i => z (mzIdxP n i)) (fun i => z (mzIdxQ n i)) = z := by
  ext m
  dsimp [mzCombinePQ, mzIdxP, mzIdxQ]
  split_ifs with hm
  · rfl
  · congr 1
    ext
    dsimp
    omega

noncomputable def mzCenterPQ (n : ℕ) (t : ℝ) : Fin (2 * n) → ℝ :=
  mzCombinePQ n (fun _ => 0) (fun i => (i.val : ℝ) * t / Real.sqrt 2)

noncomputable def mzW0 (n : ℕ) (z : Fin (2 * n) → ℂ) (i : Fin n) : ℂ :=
  (Real.sqrt 2 : ℂ) * z (mzIdxQ n i) - z (mzIdxP n i)

def mzW3 (n : ℕ) (z : Fin (2 * n) → ℂ) (i : Fin n) : ℂ :=
  z (mzIdxP n i)

noncomputable def mzRotW0 (n : ℕ) (z : Fin (2 * n) → ℂ) (i : Fin n) : ℂ :=
  z (mzIdxQ n i) - (Real.sqrt 2 : ℂ) * z (mzIdxP n i)

def mzRotW3 (n : ℕ) (z : Fin (2 * n) → ℂ) (i : Fin n) : ℂ :=
  z (mzIdxQ n i)

noncomputable def mzTauOrig (n : ℕ) (z : Fin (2 * n) → ℂ) : Fin (n - 1) → ℂ :=
  fun k => mzW0 n z ⟨k.val + 1, fin_sub_one_succ_lt k⟩ - mzW0 n z ⟨k.val, fin_sub_one_lt k⟩

noncomputable def mzTauRot (n : ℕ) (z : Fin (2 * n) → ℂ) : Fin (n - 1) → ℂ :=
  fun k => mzRotW0 n z ⟨k.val + 1, fin_sub_one_succ_lt k⟩ -
    mzRotW0 n z ⟨k.val, fin_sub_one_lt k⟩

noncomputable def mzPointPQ (n : ℕ) (t : ℝ) (x : Fin n → Fin 4 → ℝ) : Fin (2 * n) → ℂ :=
  mzCombinePQ n (fun i => (x i 3 : ℂ))
    (fun i => (((i.val : ℂ) * (t : ℂ) - Complex.I * (x i 0 : ℂ)) + (x i 3 : ℂ)) /
      (Real.sqrt 2 : ℂ))

noncomputable def mzEuclidOrig (n : ℕ) (x_perp : Fin n → ℝ × ℝ) (u : Fin (2 * n) → ℝ) :
    Fin n → Fin 4 → ℝ :=
  fun i => ![Real.sqrt 2 * u (mzIdxQ n i) - u (mzIdxP n i),
    (x_perp i).1, (x_perp i).2, u (mzIdxP n i)]

noncomputable def mzEuclidRot (n : ℕ) (x_perp : Fin n → ℝ × ℝ) (u : Fin (2 * n) → ℝ) :
    Fin n → Fin 4 → ℝ :=
  fun i => ![u (mzIdxQ n i) - Real.sqrt 2 * u (mzIdxP n i),
    (x_perp i).1, (x_perp i).2, u (mzIdxQ n i)]

lemma mzEuclidRot_eq_rotN (n : ℕ) (x_perp : Fin n → ℝ × ℝ) (u : Fin (2 * n) → ℝ) :
    euclidRotN n (boostHalfSU2 (Real.pi / 4)) (boostHalfSU2 (Real.pi / 4))
        (mzEuclidOrig n x_perp u) =
      mzEuclidRot n x_perp u := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i μ
  change ((euclidRotOfSU2 (boostHalfSU2 (Real.pi / 4))
    (boostHalfSU2 (Real.pi / 4))).mulVec (mzEuclidOrig n x_perp u i)) μ = _
  rw [euclidRotOfSU2_mulVec, euclidRotApply_boostHalfSU2,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  fin_cases μ
  · dsimp [mzEuclidOrig, mzEuclidRot]
    linear_combination ((2 : ℝ)⁻¹ * u (mzIdxQ n i)) * hs2
  · rfl
  · rfl
  · dsimp [mzEuclidOrig, mzEuclidRot]
    linear_combination ((2 : ℝ)⁻¹ * u (mzIdxQ n i)) * hs2

lemma mzTauOrig_and_Rot_re_gt (n : ℕ) {t : ℝ} (ht : 0 < t) {z : Fin (2 * n) → ℂ}
    (hz : ∀ m : Fin (2 * n), |(z m).re - mzCenterPQ n t m| < t / 16) (k : Fin (n - 1)) :
    t / 4 < (mzTauOrig n z k).re ∧ t / 4 < (mzTauRot n z k).re := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ub : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have ht_s2 : 2 * t / 3 < t / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hs2_pos]
    nlinarith
  let i0 : Fin n := ⟨k.val, fin_sub_one_lt k⟩
  let i1 : Fin n := ⟨k.val + 1, fin_sub_one_succ_lt k⟩
  have hp0 := abs_lt.mp (hz (mzIdxP n i0))
  have hp1 := abs_lt.mp (hz (mzIdxP n i1))
  have hq0 := abs_lt.mp (hz (mzIdxQ n i0))
  have hq1 := abs_lt.mp (hz (mzIdxQ n i1))
  simp only [mzCenterPQ, mzCombinePQ_idxP, sub_zero] at hp0 hp1
  simp only [mzCenterPQ, mzCombinePQ_idxQ] at hq0 hq1
  have hc_diff : ((i1.val : ℝ) * t / Real.sqrt 2) - ((i0.val : ℝ) * t / Real.sqrt 2) =
      t / Real.sqrt 2 := by
    dsimp [i0, i1]
    push_cast
    ring
  have hq_diff : t / Real.sqrt 2 - t / 8 < (z (mzIdxQ n i1)).re - (z (mzIdxQ n i0)).re := by
    linarith
  have hp_abs : |(z (mzIdxP n i1)).re - (z (mzIdxP n i0)).re| < t / 8 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hp_lb := (abs_lt.mp hp_abs).1
  have hp_ub := (abs_lt.mp hp_abs).2
  have h_orig_re : (mzTauOrig n z k).re =
      Real.sqrt 2 * ((z (mzIdxQ n i1)).re - (z (mzIdxQ n i0)).re) -
        ((z (mzIdxP n i1)).re - (z (mzIdxP n i0)).re) := by
    dsimp [mzTauOrig, mzW0, i0, i1]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have h_rot_re : (mzTauRot n z k).re =
      ((z (mzIdxQ n i1)).re - (z (mzIdxQ n i0)).re) -
        Real.sqrt 2 * ((z (mzIdxP n i1)).re - (z (mzIdxP n i0)).re) := by
    dsimp [mzTauRot, mzRotW0, i0, i1]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hs2_t : Real.sqrt 2 * (t / Real.sqrt 2) = t := mul_div_cancel₀ t hs2_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [h_orig_re]
    have hm1 : Real.sqrt 2 * (t / Real.sqrt 2 - t / 8) <
        Real.sqrt 2 * ((z (mzIdxQ n i1)).re - (z (mzIdxQ n i0)).re) :=
      mul_lt_mul_of_pos_left hq_diff hs2_pos
    nlinarith
  · rw [h_rot_re]
    have hm2 : Real.sqrt 2 * ((z (mzIdxP n i1)).re - (z (mzIdxP n i0)).re) <
        (3 / 2) * (t / 8) := by nlinarith
    linarith

noncomputable def mzDir0 (n : ℕ) (i : Fin n) : Fin (2 * n) → ℂ :=
  mzCombinePQ n 0 (Pi.single i (-Complex.I / (Real.sqrt 2 : ℂ)))

noncomputable def mzDir3 (n : ℕ) (i : Fin n) : Fin (2 * n) → ℂ :=
  mzCombinePQ n (Pi.single i 1) (Pi.single i (1 / (Real.sqrt 2 : ℂ)))

noncomputable def mzRotPQ (n : ℕ) (θ : ℝ) (z : Fin (2 * n) → ℂ) : Fin (2 * n) → ℂ :=
  let w0' : Fin n → ℂ := fun i =>
    (Real.cos θ : ℂ) * mzW0 n z i - (Real.sin θ : ℂ) * mzW3 n z i
  let w3' : Fin n → ℂ := fun i =>
    (Real.sin θ : ℂ) * mzW0 n z i + (Real.cos θ : ℂ) * mzW3 n z i
  mzCombinePQ n w3' (fun i => (w0' i + w3' i) / (Real.sqrt 2 : ℂ))

lemma mzRotPQ_clm_differentiable (n : ℕ) (θ : ℝ) :
    Differentiable ℂ (mzRotPQ n θ) := by
  let L : (Fin (2 * n) → ℂ) →L[ℂ] (Fin (2 * n) → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := mzRotPQ n θ
        map_add' := fun u v => by
          ext m
          dsimp [mzRotPQ, mzCombinePQ, mzW0, mzW3]
          split_ifs with hm <;> ring
        map_smul' := fun c u => by
          ext m
          dsimp [mzRotPQ, mzCombinePQ, mzW0, mzW3]
          split_ifs with hm <;> ring }
  exact L.differentiable

lemma exists_mz_slice_holomorphic
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    {n : ℕ} (_hn : 2 ≤ n) [Nonempty (Fin n → ι)] {t : ℝ} (ht : 0 < t) :
    ∃ M_mz : ℝ, 0 ≤ M_mz ∧
      ∀ (x_perp : Fin n → ℝ × ℝ) (β : Fin n → ι),
        ∃ H : (Fin (2 * n) → ℂ) → ℂ,
          DifferentiableOn ℂ H
            (Metric.ball (fun m => (mzCenterPQ n t m : ℂ))
              (mzCrossRadius (2 * n) (t / 16) (t / 16))) ∧
          (∀ z ∈ Metric.ball (fun m => (mzCenterPQ n t m : ℂ))
              (mzCrossRadius (2 * n) (t / 16) (t / 16)), ‖H z‖ ≤ M_mz) ∧
          (∀ u : Fin (2 * n) → ℝ,
            (fun m => (u m : ℂ)) ∈ Metric.ball (fun m => (mzCenterPQ n t m : ℂ))
              (mzCrossRadius (2 * n) (t / 16) (t / 16)) →
            H (fun m => (u m : ℂ)) = 𝒮 n β (mzEuclidOrig n x_perp u)) ∧
          (∀ y : Fin n → Fin 4 → ℝ, (∀ i, (y i 1, y i 2) = x_perp i) →
            mzPointPQ n t y ∈ Metric.ball (fun m => (mzCenterPQ n t m : ℂ))
              (mzCrossRadius (2 * n) (t / 16) (t / 16)) →
            H (mzPointPQ n t y) = osMultiTimeBoundaryH hOS D_mt n β y t) := by
  obtain ⟨C_n, M_n, hCn, h_os_bd⟩ := D_mt.growth_bound n
  let r : ℝ := t / 16
  have hr : 0 < r := by dsimp [r]; positivity
  let ρ : ℝ := mzCrossRadius (2 * n) r r
  have hρ : 0 < ρ := mzCrossRadius_pos (2 * n) hr hr
  have hρ_le_r : ρ ≤ r := by
    dsimp [ρ, mzCrossRadius]
    have hm : min (1 / 4 : ℝ) (min (Real.pi / 8) (r / (2 * r)) / (2 * ((2 * n : ℕ) + 1))) ≤ 1 :=
      (min_le_left _ _).trans (by norm_num)
    nlinarith
  let U_pi4 : SU2 := boostHalfSU2 (Real.pi / 4)
  obtain ⟨C_rot, hC_rot_nn, hC_rot_le⟩ : ∃ C_rot : ℝ, 0 ≤ C_rot ∧
      ∀ β : Fin n → ι,
        (∑ δ : Fin n → ι,
          ‖∏ i : Fin n, R.σ (su2ToSL2C U_pi4⁻¹, su2ToSL2C U_pi4⁻¹) (β i) (δ i)‖) ≤ C_rot := by
    refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun β : Fin n → ι =>
      ∑ δ : Fin n → ι,
        ‖∏ i : Fin n, R.σ (su2ToSL2C U_pi4⁻¹, su2ToSL2C U_pi4⁻¹) (β i) (δ i)‖), ?_, ?_⟩
    · obtain ⟨α₀⟩ := ‹Nonempty (Fin n → ι)›
      exact le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.le_sup' (fun β : Fin n → ι =>
          ∑ δ : Fin n → ι,
            ‖∏ i : Fin n, R.σ (su2ToSL2C U_pi4⁻¹, su2ToSL2C U_pi4⁻¹) (β i) (δ i)‖)
          (Finset.mem_univ α₀))
    · intro β
      exact Finset.le_sup' (fun β' : Fin n → ι =>
        ∑ δ : Fin n → ι,
          ‖∏ i : Fin n, R.σ (su2ToSL2C U_pi4⁻¹, su2ToSL2C U_pi4⁻¹) (β' i) (δ i)‖)
        (Finset.mem_univ β)
  let R_tau : ℝ := 6 * (Real.sqrt 2 * (n : ℝ) * t + 2 * r)
  let M_base : ℝ := C_n * (1 + (t / 4)⁻¹ + R_tau) ^ ((n - 1) * M_n)
  have hM_base_nn : 0 ≤ M_base := by dsimp [M_base]; positivity
  let M_mz : ℝ := (1 + C_rot) * M_base
  have hM_mz_nn : 0 ≤ M_mz := mul_nonneg (by linarith) hM_base_nn
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2_pos.ne'
  refine ⟨M_mz, hM_mz_nn, fun x_perp β => ?_⟩
  let f₀ : (Fin (2 * n) → ℝ) → ℂ := fun u => 𝒮 n β (mzEuclidOrig n x_perp u)
  let f_br : Fin (2 * n) → (Fin (2 * n) → ℂ) → ℂ := fun m z =>
    if m.val < n then
      ∑ δ : Fin n → ι,
        (∏ i : Fin n, R.σ (su2ToSL2C U_pi4⁻¹, su2ToSL2C U_pi4⁻¹) (β i) (δ i)) *
          D_mt.H n δ
            (fun i => ![(x_perp i).1, (x_perp i).2, (z (mzIdxQ n i)).re]) (mzTauRot n z)
    else
      D_mt.H n β
        (fun i => ![(x_perp i).1, (x_perp i).2, (z (mzIdxP n i)).re]) (mzTauOrig n z)
  have h_tau_orig_clm : Differentiable ℂ (mzTauOrig n) ∧ Continuous (mzTauOrig n) := by
    let L : (Fin (2 * n) → ℂ) →L[ℂ] (Fin (n - 1) → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := mzTauOrig n
          map_add' := fun a b => by ext k; dsimp [mzTauOrig, mzW0]; ring
          map_smul' := fun c a => by ext k; dsimp [mzTauOrig, mzW0]; ring }
    exact ⟨L.differentiable, L.continuous⟩
  have h_tau_rot_clm : Differentiable ℂ (mzTauRot n) ∧ Continuous (mzTauRot n) := by
    let L : (Fin (2 * n) → ℂ) →L[ℂ] (Fin (n - 1) → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := mzTauRot n
          map_add' := fun a b => by ext k; dsimp [mzTauRot, mzRotW0]; ring
          map_smul' := fun c a => by ext k; dsimp [mzTauRot, mzRotW0]; ring }
    exact ⟨L.differentiable, L.continuous⟩
  have h_real_agree : ∀ (m : Fin (2 * n)) (u : Fin (2 * n) → ℝ),
      u ∈ RealCube (2 * n) (mzCenterPQ n t) r →
      f_br m (fun j => (u j : ℂ)) = f₀ u := by
    intro m u hu
    have hz_re : ∀ j : Fin (2 * n), |(((u j : ℂ)).re) - mzCenterPQ n t j| < t / 16 := by
      intro j
      simpa [r] using hu j
    have hu_orig_ord : mzEuclidOrig n x_perp u ∈ orderedEuclidN n := by
      intro i hi
      let k : Fin (n - 1) := ⟨i.val, by omega⟩
      have hgt := (mzTauOrig_and_Rot_re_gt n ht hz_re k).1
      dsimp [mzTauOrig, mzW0, k] at hgt
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hgt
      dsimp [mzEuclidOrig]
      linarith
    have hu_rot_ord : mzEuclidRot n x_perp u ∈ orderedEuclidN n := by
      intro i hi
      let k : Fin (n - 1) := ⟨i.val, by omega⟩
      have hgt := (mzTauOrig_and_Rot_re_gt n ht hz_re k).2
      dsimp [mzTauRot, mzRotW0, k] at hgt
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hgt
      dsimp [mzEuclidRot]
      linarith
    dsimp [f_br, f₀]
    split_ifs with hm
    · have h_rot_inv : euclidRotN n U_pi4⁻¹ U_pi4⁻¹ (mzEuclidRot n x_perp u) =
          mzEuclidOrig n x_perp u := by
        rw [← mzEuclidRot_eq_rotN]
        ext i μ
        change ((euclidRotOfSU2 U_pi4⁻¹ U_pi4⁻¹).mulVec
          ((euclidRotOfSU2 U_pi4 U_pi4).mulVec (mzEuclidOrig n x_perp u i))) μ = _
        rw [euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec, ← euclidRotApply_mul,
            inv_mul_cancel, euclidRotApply_one]
      have h_os_rot := hOS.os1_rotation n U_pi4⁻¹ U_pi4⁻¹ (mzEuclidRot n x_perp u)
        hu_rot_ord (by rwa [h_rot_inv]) β
      rw [h_rot_inv] at h_os_rot
      rw [h_os_rot]
      refine Finset.sum_congr rfl fun δ _ => ?_
      congr 1
      have h_schw := D_mt.real_eq_schwinger n δ
        (mzEuclidRot n x_perp u) hu_rot_ord
      convert h_schw using 2
      · ext i j
        fin_cases j <;> rfl
      · ext k
        dsimp [mzTauRot, mzRotW0, mzEuclidRot]
        push_cast
        ring
    · have h_schw := D_mt.real_eq_schwinger n β
        (mzEuclidOrig n x_perp u) hu_orig_ord
      convert h_schw using 2
      · ext i j
        fin_cases j <;> rfl
      · ext k
        dsimp [mzTauOrig, mzW0, mzEuclidOrig]
        push_cast
        ring
  have h_br_re : ∀ {m : Fin (2 * n)} {z : Fin (2 * n) → ℂ},
      z ∈ LocalCrossBranch (2 * n) (mzCenterPQ n t) r r m →
      ∀ j : Fin (2 * n), |(z j).re - mzCenterPQ n t j| < t / 16 := by
    intro m z hz j
    by_cases hjm : j = m
    · subst hjm; exact hz.1
    · exact (hz.2.2 j hjm).2
  have h_cont_br : ∀ m : Fin (2 * n),
      ContinuousOn (f_br m) (LocalCrossBranch (2 * n) (mzCenterPQ n t) r r m) := by
    intro m
    dsimp [f_br]
    split_ifs with hm
    · refine continuousOn_finsetSum Finset.univ fun δ _ => continuousOn_const.mul ?_
      have hc_sp : Continuous (fun z : Fin (2 * n) → ℂ =>
          fun i : Fin n => ![(x_perp i).1, (x_perp i).2, (z (mzIdxQ n i)).re]) :=
        continuous_pi fun i => continuous_pi fun j => by
          fin_cases j
          · exact continuous_const
          · exact continuous_const
          · exact Complex.continuous_re.comp (continuous_apply (mzIdxQ n i))
      exact (D_mt.continuousOn n δ).comp
        (hc_sp.prodMk h_tau_rot_clm.2).continuousOn
        (fun z hz => ⟨trivial, fun k =>
          lt_trans (by positivity) (mzTauOrig_and_Rot_re_gt n ht (h_br_re hz) k).2⟩)
    · have hc_sp : Continuous (fun z : Fin (2 * n) → ℂ =>
          fun i : Fin n => ![(x_perp i).1, (x_perp i).2, (z (mzIdxP n i)).re]) :=
        continuous_pi fun i => continuous_pi fun j => by
          fin_cases j
          · exact continuous_const
          · exact continuous_const
          · exact Complex.continuous_re.comp (continuous_apply (mzIdxP n i))
      exact (D_mt.continuousOn n β).comp
        (hc_sp.prodMk h_tau_orig_clm.2).continuousOn
        (fun z hz => ⟨trivial, fun k =>
          lt_trans (by positivity) (mzTauOrig_and_Rot_re_gt n ht (h_br_re hz) k).1⟩)
  have h_bdd_br : ∀ (m : Fin (2 * n)) (z : Fin (2 * n) → ℂ),
      z ∈ LocalCrossBranch (2 * n) (mzCenterPQ n t) r r m → ‖f_br m z‖ ≤ M_mz := by
    intro m z hz
    have h_z_norm : ∀ j : Fin (2 * n), ‖z j‖ ≤ Real.sqrt 2 * (n : ℝ) * t + 2 * r := by
      intro j
      have hre : |(z j).re - mzCenterPQ n t j| < r := h_br_re hz j
      have him : |(z j).im| < r := by
        by_cases hjm : j = m
        · subst hjm; exact hz.2.1
        · rw [(hz.2.2 j hjm).1, abs_zero]; exact hr
      have hc : |mzCenterPQ n t j| ≤ Real.sqrt 2 * (n : ℝ) * t := by
        have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        dsimp [mzCenterPQ, mzCombinePQ]
        split_ifs with hj
        · rw [abs_zero]
          positivity
        · rw [abs_of_nonneg (by positivity)]
          have hle : ((j.val - n : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : j.val - n ≤ n)
          have h1 : ((j.val - n : ℕ) : ℝ) * t / Real.sqrt 2 ≤ (n : ℝ) * t := by
            exact (div_le_self (by positivity) hs2_ge1).trans
              (mul_le_mul_of_nonneg_right hle ht.le)
          have h2 : (n : ℝ) * t ≤ Real.sqrt 2 * (n : ℝ) * t := by
            have := mul_le_mul_of_nonneg_right hs2_ge1 (mul_nonneg (Nat.cast_nonneg n) ht.le)
            linarith
          exact h1.trans h2
      have hre_abs : |(z j).re| ≤ Real.sqrt 2 * (n : ℝ) * t + r := by
        have h1 := (abs_lt.mp hre).1
        have h2 := (abs_lt.mp hre).2
        rw [abs_le]
        constructor <;> linarith [abs_le.mp hc]
      have h_norm : ‖z j‖ ≤ |(z j).re| + |(z j).im| := by
        have h_eq : z j = ((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        calc ‖z j‖ = ‖((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I‖ := by rw [← h_eq]
          _ ≤ ‖((z j).re : ℂ)‖ + ‖((z j).im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |(z j).re| + |(z j).im| := by simp [Complex.norm_real]
      linarith
    have h_tau_norm : ∀ (k : Fin (n - 1)),
        ‖mzTauOrig n z k‖ ≤ R_tau ∧ ‖mzTauRot n z k‖ ≤ R_tau := by
      intro k
      have hs2_le2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h_lin : ∀ a b : ℂ, ‖(Real.sqrt 2 : ℂ) * a - b‖ ≤ 2 * ‖a‖ + ‖b‖ := by
        intro a b
        calc ‖(Real.sqrt 2 : ℂ) * a - b‖
            ≤ ‖(Real.sqrt 2 : ℂ) * a‖ + ‖b‖ := norm_sub_le _ _
          _ = Real.sqrt 2 * ‖a‖ + ‖b‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs2_pos.le]
          _ ≤ 2 * ‖a‖ + ‖b‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hs2_le2 (norm_nonneg a)) le_rfl
      have h_lin2 : ∀ a b : ℂ, ‖a - (Real.sqrt 2 : ℂ) * b‖ ≤ ‖a‖ + 2 * ‖b‖ := by
        intro a b
        calc ‖a - (Real.sqrt 2 : ℂ) * b‖
            ≤ ‖a‖ + ‖(Real.sqrt 2 : ℂ) * b‖ := norm_sub_le _ _
          _ = ‖a‖ + Real.sqrt 2 * ‖b‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs2_pos.le]
          _ ≤ ‖a‖ + 2 * ‖b‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hs2_le2 (norm_nonneg b))
      constructor
      · dsimp [mzTauOrig, mzW0]
        calc ‖((Real.sqrt 2 : ℂ) * z (mzIdxQ n ⟨k.val + 1, fin_sub_one_succ_lt k⟩) -
                z (mzIdxP n ⟨k.val + 1, fin_sub_one_succ_lt k⟩)) -
              ((Real.sqrt 2 : ℂ) * z (mzIdxQ n ⟨k.val, fin_sub_one_lt k⟩) -
                z (mzIdxP n ⟨k.val, fin_sub_one_lt k⟩))‖
            ≤ ‖(Real.sqrt 2 : ℂ) * z (mzIdxQ n ⟨k.val + 1, fin_sub_one_succ_lt k⟩) -
                z (mzIdxP n ⟨k.val + 1, fin_sub_one_succ_lt k⟩)‖ +
              ‖(Real.sqrt 2 : ℂ) * z (mzIdxQ n ⟨k.val, fin_sub_one_lt k⟩) -
                z (mzIdxP n ⟨k.val, fin_sub_one_lt k⟩)‖ := norm_sub_le _ _
          _ ≤ (2 * ‖z _‖ + ‖z _‖) + (2 * ‖z _‖ + ‖z _‖) :=
              add_le_add (h_lin _ _) (h_lin _ _)
          _ ≤ R_tau := by
              dsimp [R_tau]
              linarith [h_z_norm (mzIdxP n ⟨k.val + 1, fin_sub_one_succ_lt k⟩),
                h_z_norm (mzIdxQ n ⟨k.val + 1, fin_sub_one_succ_lt k⟩),
                h_z_norm (mzIdxP n ⟨k.val, fin_sub_one_lt k⟩),
                h_z_norm (mzIdxQ n ⟨k.val, fin_sub_one_lt k⟩)]
      · dsimp [mzTauRot, mzRotW0]
        calc ‖(z (mzIdxQ n ⟨k.val + 1, fin_sub_one_succ_lt k⟩) -
                (Real.sqrt 2 : ℂ) * z (mzIdxP n ⟨k.val + 1, fin_sub_one_succ_lt k⟩)) -
              (z (mzIdxQ n ⟨k.val, fin_sub_one_lt k⟩) -
                (Real.sqrt 2 : ℂ) * z (mzIdxP n ⟨k.val, fin_sub_one_lt k⟩))‖
            ≤ ‖z (mzIdxQ n ⟨k.val + 1, fin_sub_one_succ_lt k⟩) -
                (Real.sqrt 2 : ℂ) * z (mzIdxP n ⟨k.val + 1, fin_sub_one_succ_lt k⟩)‖ +
              ‖z (mzIdxQ n ⟨k.val, fin_sub_one_lt k⟩) -
                (Real.sqrt 2 : ℂ) * z (mzIdxP n ⟨k.val, fin_sub_one_lt k⟩)‖ := norm_sub_le _ _
          _ ≤ (‖z _‖ + 2 * ‖z _‖) + (‖z _‖ + 2 * ‖z _‖) :=
              add_le_add (h_lin2 _ _) (h_lin2 _ _)
          _ ≤ R_tau := by
              dsimp [R_tau]
              linarith [h_z_norm (mzIdxP n ⟨k.val + 1, fin_sub_one_succ_lt k⟩),
                h_z_norm (mzIdxQ n ⟨k.val + 1, fin_sub_one_succ_lt k⟩),
                h_z_norm (mzIdxP n ⟨k.val, fin_sub_one_lt k⟩),
                h_z_norm (mzIdxQ n ⟨k.val, fin_sub_one_lt k⟩)]
    have h_prod_le : ∀ {τ : Fin (n - 1) → ℂ}, (∀ k, t / 4 < (τ k).re) →
        (∀ k, ‖τ k‖ ≤ R_tau) →
        (∏ k : Fin (n - 1), (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ M_n) ≤
          (1 + (t / 4)⁻¹ + R_tau) ^ ((n - 1) * M_n) := by
      intro τ hτ hτn
      calc (∏ k : Fin (n - 1), (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ M_n)
          ≤ ∏ _k : Fin (n - 1), (1 + (t / 4)⁻¹ + R_tau) ^ M_n := by
            refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
            · have hk : 0 < (τ k).re := lt_trans (by positivity) (hτ k)
              positivity
            · refine pow_le_pow_left₀ ?_ (add_le_add (add_le_add le_rfl
                (inv_anti₀ (by positivity) (hτ k).le)) (hτn k)) M_n
              have hk : 0 < (τ k).re := lt_trans (by positivity) (hτ k)
              positivity
        _ = (1 + (t / 4)⁻¹ + R_tau) ^ ((n - 1) * M_n) := by
            rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    dsimp [f_br]
    split_ifs with hm
    · have h_sum_le : ‖∑ δ : Fin n → ι,
          (∏ i : Fin n, R.σ (su2ToSL2C U_pi4⁻¹, su2ToSL2C U_pi4⁻¹) (β i) (δ i)) *
            D_mt.H n δ
              (fun i => ![(x_perp i).1, (x_perp i).2, (z (mzIdxQ n i)).re]) (mzTauRot n z)‖ ≤
          C_rot * M_base := by
        calc _ ≤ ∑ δ : Fin n → ι,
              ‖(∏ i : Fin n, R.σ (su2ToSL2C U_pi4⁻¹, su2ToSL2C U_pi4⁻¹) (β i) (δ i)) *
                D_mt.H n δ
                  (fun i => ![(x_perp i).1, (x_perp i).2, (z (mzIdxQ n i)).re])
                  (mzTauRot n z)‖ := norm_sum_le _ _
          _ ≤ ∑ δ : Fin n → ι,
                ‖∏ i : Fin n, R.σ (su2ToSL2C U_pi4⁻¹, su2ToSL2C U_pi4⁻¹) (β i) (δ i)‖ *
                  M_base := by
              refine Finset.sum_le_sum fun δ _ => ?_
              rw [norm_mul]
              have h_re_gt : ∀ k, t / 4 < (mzTauRot n z k).re :=
                fun k => (mzTauOrig_and_Rot_re_gt n ht (h_br_re hz) k).2
              have hb := h_os_bd δ
                (fun i => ![(x_perp i).1, (x_perp i).2, (z (mzIdxQ n i)).re])
                (mzTauRot n z) (fun k => lt_trans (by positivity) (h_re_gt k))
              exact mul_le_mul_of_nonneg_left
                (hb.trans (mul_le_mul_of_nonneg_left
                  (h_prod_le h_re_gt fun k => (h_tau_norm k).2) hCn)) (norm_nonneg _)
          _ = (∑ δ : Fin n → ι,
                ‖∏ i : Fin n, R.σ (su2ToSL2C U_pi4⁻¹, su2ToSL2C U_pi4⁻¹) (β i) (δ i)‖) *
                M_base := (Finset.sum_mul _ _ _).symm
          _ ≤ C_rot * M_base := mul_le_mul_of_nonneg_right (hC_rot_le β) hM_base_nn
      dsimp [M_mz]
      nlinarith [hM_base_nn]
    · have h_re_gt : ∀ k, t / 4 < (mzTauOrig n z k).re :=
        fun k => (mzTauOrig_and_Rot_re_gt n ht (h_br_re hz) k).1
      have hb := h_os_bd β
        (fun i => ![(x_perp i).1, (x_perp i).2, (z (mzIdxP n i)).re])
        (mzTauOrig n z) (fun k => lt_trans (by positivity) (h_re_gt k))
      have h1 : ‖D_mt.H n β
          (fun i => ![(x_perp i).1, (x_perp i).2, (z (mzIdxP n i)).re]) (mzTauOrig n z)‖ ≤
          M_base :=
        hb.trans (mul_le_mul_of_nonneg_left
          (h_prod_le h_re_gt fun k => (h_tau_norm k).1) hCn)
      dsimp [M_mz]
      nlinarith [hC_rot_nn, hM_base_nn]
  have hm0_lt : (0 : ℕ) < 2 * n := by omega
  let m0 : Fin (2 * n) := ⟨0, hm0_lt⟩
  have h_emb_real : Continuous (fun u : Fin (2 * n) → ℝ => (fun j => (u j : ℂ))) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have h_maps_cube : ∀ {u : Fin (2 * n) → ℝ},
      u ∈ RealCube (2 * n) (mzCenterPQ n t) r →
      (fun j => (u j : ℂ)) ∈ LocalCrossBranch (2 * n) (mzCenterPQ n t) r r m0 := by
    intro u hu
    refine ⟨by simpa using hu m0, by simpa using hr, fun j _ => ⟨Complex.ofReal_im _, ?_⟩⟩
    simpa using hu j
  have hf₀_cont : ContinuousOn f₀ (RealCube (2 * n) (mzCenterPQ n t) r) :=
    ((h_cont_br m0).comp h_emb_real.continuousOn (fun _ hu => h_maps_cube hu)).congr
      (fun u hu => (h_real_agree m0 u hu).symm)
  have hf₀_bdd : ∀ u ∈ RealCube (2 * n) (mzCenterPQ n t) r, ‖f₀ u‖ ≤ M_mz := by
    intro u hu
    rw [← h_real_agree m0 u hu]
    exact h_bdd_br m0 (fun j => (u j : ℂ)) (h_maps_cube hu)
  have h_holo_br : ∀ (m : Fin (2 * n)), ∀ u ∈ RealCube (2 * n) (mzCenterPQ n t) r,
      DifferentiableOn ℂ (fun w => f_br m (Function.update (fun j => (u j : ℂ)) m w))
        { w : ℂ | |w.re - mzCenterPQ n t m| < r ∧ |w.im| < r } := by
    intro m u hu
    have h_upd_aff : Differentiable ℂ
        (fun w : ℂ => Function.update (fun j => (u j : ℂ)) m w) := by
      let L_u : ℂ →L[ℂ] (Fin (2 * n) → ℂ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun w => Pi.single m w
            map_add' := fun a b => by simp [Pi.single_add]
            map_smul' := fun c a => by
              ext j
              by_cases hjm : j = m <;> simp [hjm] }
      have h_eq : (fun w : ℂ => Function.update (fun j => (u j : ℂ)) m w) =
          fun w => Function.update (fun j => (u j : ℂ)) m 0 + L_u w := by
        ext w j
        by_cases hjm : j = m
        · subst hjm; simp [L_u]
        · simp [L_u, hjm]
      rw [h_eq]
      exact (differentiable_const _).add L_u.differentiable
    have h_upd_mem : ∀ {w : ℂ},
        w ∈ { w : ℂ | |w.re - mzCenterPQ n t m| < r ∧ |w.im| < r } →
        Function.update (fun j => (u j : ℂ)) m w ∈
          LocalCrossBranch (2 * n) (mzCenterPQ n t) r r m := by
      intro w hw
      refine ⟨by simpa using hw.1, by simpa using hw.2, fun j hjm => ?_⟩
      simp only [Function.update_of_ne hjm, Complex.ofReal_im, Complex.ofReal_re, true_and]
      exact hu j
    dsimp [f_br]
    split_ifs with hm
    · have h_eq_fn : (fun w : ℂ => ∑ δ : Fin n → ι,
          (∏ i : Fin n, R.σ (su2ToSL2C U_pi4⁻¹, su2ToSL2C U_pi4⁻¹) (β i) (δ i)) *
            D_mt.H n δ
              (fun i => ![(x_perp i).1, (x_perp i).2,
                (Function.update (fun j => (u j : ℂ)) m w (mzIdxQ n i)).re])
              (mzTauRot n (Function.update (fun j => (u j : ℂ)) m w))) =
          fun w => ∑ δ : Fin n → ι,
            (∏ i : Fin n, R.σ (su2ToSL2C U_pi4⁻¹, su2ToSL2C U_pi4⁻¹) (β i) (δ i)) *
              D_mt.H n δ
                (fun i => ![(x_perp i).1, (x_perp i).2, u (mzIdxQ n i)])
                (mzTauRot n (Function.update (fun j => (u j : ℂ)) m w)) := by
        ext w
        refine Finset.sum_congr rfl fun δ _ => ?_
        congr 2
        ext i j
        fin_cases j <;> dsimp
        have hne : mzIdxQ n i ≠ m := by
          intro hc
          have hv := congrArg Fin.val hc
          dsimp [mzIdxQ] at hv
          omega
        rw [Function.update_of_ne hne, Complex.ofReal_re]
      rw [h_eq_fn]
      refine DifferentiableOn.fun_sum fun δ _ => (differentiableOn_const _).mul ?_
      exact (D_mt.differentiableOn n δ _).comp
        (h_tau_rot_clm.1.comp h_upd_aff).differentiableOn
        (fun w hw k =>
          lt_trans (by positivity) (mzTauOrig_and_Rot_re_gt n ht (h_br_re (h_upd_mem hw)) k).2)
    · have h_eq_fn : (fun w : ℂ => D_mt.H n β
          (fun i => ![(x_perp i).1, (x_perp i).2,
            (Function.update (fun j => (u j : ℂ)) m w (mzIdxP n i)).re])
          (mzTauOrig n (Function.update (fun j => (u j : ℂ)) m w))) =
          fun w => D_mt.H n β
            (fun i => ![(x_perp i).1, (x_perp i).2, u (mzIdxP n i)])
            (mzTauOrig n (Function.update (fun j => (u j : ℂ)) m w)) := by
        ext w
        congr 1
        ext i j
        fin_cases j <;> dsimp
        have hne : mzIdxP n i ≠ m := by
          intro hc
          have hv := congrArg Fin.val hc
          dsimp [mzIdxP] at hv
          omega
        rw [Function.update_of_ne hne, Complex.ofReal_re]
      rw [h_eq_fn]
      exact (D_mt.differentiableOn n β _).comp
        (h_tau_orig_clm.1.comp h_upd_aff).differentiableOn
        (fun w hw k =>
          lt_trans (by positivity) (mzTauOrig_and_Rot_re_gt n ht (h_br_re (h_upd_mem hw)) k).1)
  obtain ⟨H, hH_diff, hH_bdd, hH_real, _, _⟩ :=
    malgrange_zerner_local_cross (2 * n) hr hr hM_mz_nn (mzCenterPQ n t) f₀ f_br
      hf₀_cont hf₀_bdd h_real_agree h_cont_br h_bdd_br h_holo_br
  refine ⟨H, hH_diff, hH_bdd, hH_real, fun y hy_perp hy_mem => ?_⟩
  let p_y : Fin n → ℝ := fun i => y i 3
  let c_q : Fin n → ℝ := fun i => mzCenterPQ n t (mzIdxQ n i)
  have hp_y_lt : ∀ i : Fin n, |p_y i| < ρ := by
    intro i
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ] at hy_mem
    have hi := hy_mem (mzIdxP n i)
    simpa [mzPointPQ, mzCenterPQ, p_y, Complex.norm_real] using hi
  have h_comb_mem : ∀ {q : Fin n → ℂ}, q ∈ Metric.ball (fun i => (c_q i : ℂ)) ρ →
      mzCombinePQ n (fun i => (p_y i : ℂ)) q ∈
        Metric.ball (fun m => (mzCenterPQ n t m : ℂ)) ρ := by
    intro q hq
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ] at hq ⊢
    intro m
    dsimp [mzCombinePQ, mzCenterPQ]
    split_ifs with hm
    · simpa [p_y, Complex.norm_real] using hp_y_lt ⟨m.val, hm⟩
    · have hc_eq : c_q ⟨m.val - n, by omega⟩ = ((m.val - n : ℕ) : ℝ) * t / Real.sqrt 2 := by
        simp [c_q, mzCenterPQ]
      have hqm := hq ⟨m.val - n, by omega⟩
      simp only [Pi.sub_apply] at hqm
      rwa [hc_eq] at hqm
  let L_q : (Fin n → ℂ) →L[ℂ] (Fin (2 * n) → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q => mzCombinePQ n 0 q
        map_add' := fun a b => by ext m; dsimp [mzCombinePQ]; split_ifs <;> simp
        map_smul' := fun c a => by ext m; dsimp [mzCombinePQ]; split_ifs <;> simp }
  have h_aff_q : Differentiable ℂ (fun q : Fin n → ℂ =>
      mzCombinePQ n (fun i => (p_y i : ℂ)) q) := by
    have h_eq : (fun q : Fin n → ℂ => mzCombinePQ n (fun i => (p_y i : ℂ)) q) =
        fun q => mzCombinePQ n (fun i => (p_y i : ℂ)) 0 + L_q q := by
      ext q m
      dsimp [mzCombinePQ, L_q]
      split_ifs <;> simp
    rw [h_eq]
    exact (differentiable_const _).add L_q.differentiable
  have h_re_q_ball : ∀ {q : Fin n → ℂ}, q ∈ Metric.ball (fun i => (c_q i : ℂ)) ρ →
      ∀ j : Fin (2 * n),
        |((mzCombinePQ n (fun i => (p_y i : ℂ)) q j).re) - mzCenterPQ n t j| < t / 16 := by
    intro q hq j
    have hm := h_comb_mem hq
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ] at hm
    have h1 : |((mzCombinePQ n (fun i => (p_y i : ℂ)) q j).re) - mzCenterPQ n t j| ≤
        ‖mzCombinePQ n (fun i => (p_y i : ℂ)) q j - (mzCenterPQ n t j : ℂ)‖ := by
      have h_sub := Complex.abs_re_le_norm
        (mzCombinePQ n (fun i => (p_y i : ℂ)) q j - (mzCenterPQ n t j : ℂ))
      simpa [Complex.sub_re] using h_sub
    exact (h1.trans_lt (hm j)).trans_le hρ_le_r
  let G₁ : (Fin n → ℂ) → ℂ := fun q => H (mzCombinePQ n (fun i => (p_y i : ℂ)) q)
  let G₂ : (Fin n → ℂ) → ℂ := fun q =>
    D_mt.H n β (fun i => spatialPart (y i))
      (mzTauOrig n (mzCombinePQ n (fun i => (p_y i : ℂ)) q))
  have hG₁_diff : DifferentiableOn ℂ G₁ (Metric.ball (fun i => (c_q i : ℂ)) ρ) :=
    hH_diff.comp h_aff_q.differentiableOn (fun _ hq => h_comb_mem hq)
  have hG₂_diff : DifferentiableOn ℂ G₂ (Metric.ball (fun i => (c_q i : ℂ)) ρ) :=
    (D_mt.differentiableOn n β _).comp
      (h_tau_orig_clm.1.comp h_aff_q).differentiableOn
      (fun _ hq k => lt_trans (by positivity) (mzTauOrig_and_Rot_re_gt n ht (h_re_q_ball hq) k).1)
  have hG_real : ∀ q_r : Fin n → ℝ,
      (fun i => (q_r i : ℂ)) ∈ Metric.ball (fun i => (c_q i : ℂ)) ρ →
      G₁ (fun i => (q_r i : ℂ)) = G₂ (fun i => (q_r i : ℂ)) := by
    intro q_r hq_r
    let u_r : Fin (2 * n) → ℝ := mzCombinePQ n p_y q_r
    have hu_coe : (fun m => (u_r m : ℂ)) =
        mzCombinePQ n (fun i => (p_y i : ℂ)) (fun i => (q_r i : ℂ)) := by
      ext m
      dsimp [u_r, mzCombinePQ]
      split_ifs <;> rfl
    have hu_mem : (fun m => (u_r m : ℂ)) ∈ Metric.ball (fun m => (mzCenterPQ n t m : ℂ)) ρ := by
      rw [hu_coe]
      exact h_comb_mem hq_r
    have hu_re : ∀ j : Fin (2 * n), |(((u_r j : ℂ)).re) - mzCenterPQ n t j| < t / 16 := by
      intro j
      have hj := congrFun hu_coe j
      rw [hj]
      exact h_re_q_ball hq_r j
    have hu_ord : mzEuclidOrig n x_perp u_r ∈ orderedEuclidN n := by
      intro i hi
      let k : Fin (n - 1) := ⟨i.val, by omega⟩
      have hgt := (mzTauOrig_and_Rot_re_gt n ht hu_re k).1
      dsimp [mzTauOrig, mzW0, k] at hgt
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hgt
      dsimp [mzEuclidOrig]
      linarith
    dsimp [G₁, G₂]
    rw [← hu_coe, hH_real u_r hu_mem]
    dsimp [f₀]
    rw [← D_mt.real_eq_schwinger n β _ hu_ord]
    congr 1
    · ext i j
      have hyp := hy_perp i
      have h1 : y i 1 = (x_perp i).1 := (Prod.mk.inj hyp).1
      have h2 : y i 2 = (x_perp i).2 := (Prod.mk.inj hyp).2
      fin_cases j
      · simp [spatialPart, mzEuclidOrig, h1]
      · simp [spatialPart, mzEuclidOrig, h2]
      · simp [spatialPart, mzEuclidOrig, u_r, p_y]
    · ext k
      dsimp [mzTauOrig, mzW0, mzEuclidOrig]
      push_cast
      ring
  let q_y : Fin n → ℂ := fun i => mzPointPQ n t y (mzIdxQ n i)
  have hq_y_mem : q_y ∈ Metric.ball (fun i => (c_q i : ℂ)) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ] at hy_mem ⊢
    intro i
    simpa [q_y, c_q] using hy_mem (mzIdxQ n i)
  have h_eq_qy := differentiableOn_polydisc_eq_of_real_eq n hρ hG₁_diff hG₂_diff hG_real q_y
    hq_y_mem
  have h_comb_qy : mzCombinePQ n (fun i => (p_y i : ℂ)) q_y = mzPointPQ n t y := by
    have hp_eq : (fun i => (p_y i : ℂ)) = fun i => mzPointPQ n t y (mzIdxP n i) := by
      ext i; simp [mzPointPQ, p_y]
    rw [hp_eq]
    exact mzCombinePQ_eta n (mzPointPQ n t y)
  dsimp [G₁, G₂] at h_eq_qy
  rw [h_comb_qy] at h_eq_qy
  rw [h_eq_qy]
  dsimp [osMultiTimeBoundaryH, osMultiTimeTubeH]
  congr 1
  ext k
  dsimp [mzTauOrig, mzW0, mzPointPQ, osTauOfTimeZ, osTimeZIm, osUnitTimeDir]
  simp only [mzCombinePQ_idxP, mzCombinePQ_idxQ]
  field_simp [hs2_ne]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring


end

end QFT
