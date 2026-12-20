import QFT.OS.Vacuum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import QFT.OS.Bridge.WightmanAxiomInstance

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace Convolution
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem tubeExtension_eq_of_wightman_eq {W : WightmanFamily ι}
    (E₁ E₂ : TubeExtension W) (n : ℕ) (α : Fin n → ι)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    E₁.H n α z = E₂.H n α z := by
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hv : unit_time_vector ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
  rcases n with _ | _ | n_pred
  · let f₀ : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ := momentumWavepacketSchwartz 0 0
    have h_int1 : ∀ t : ℝ,
        (∫ x : Fin 0 → Fin 4 → ℝ,
          E₁.H 0 α (fun i k => (x i k : ℂ) +
            Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f₀ x) =
        E₁.H 0 α z := by
      intro t
      have h_sub : (fun x : Fin 0 → Fin 4 → ℝ =>
          E₁.H 0 α (fun i k => (x i k : ℂ) +
            Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f₀ x) =
          fun x => E₁.H 0 α z * f₀ x := by
        ext x
        congr 2
        exact Subsingleton.elim _ z
      rw [h_sub, MeasureTheory.integral_const_mul,
          integral_momentumWavepacketSchwartz_zero 0, mul_one]
    have h_int2 : ∀ t : ℝ,
        (∫ x : Fin 0 → Fin 4 → ℝ,
          E₂.H 0 α (fun i k => (x i k : ℂ) +
            Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f₀ x) =
        E₂.H 0 α z := by
      intro t
      have h_sub : (fun x : Fin 0 → Fin 4 → ℝ =>
          E₂.H 0 α (fun i k => (x i k : ℂ) +
            Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f₀ x) =
          fun x => E₂.H 0 α z * f₀ x := by
        ext x
        congr 2
        exact Subsingleton.elim _ z
      rw [h_sub, MeasureTheory.integral_const_mul,
          integral_momentumWavepacketSchwartz_zero 0, mul_one]
    have hb1 := E₁.boundary 0 α f₀ unit_time_vector hv
    have hb2 := E₂.boundary 0 α f₀ unit_time_vector hv
    simp_rw [h_int1] at hb1
    simp_rw [h_int2] at hb2
    exact (tendsto_nhds_unique tendsto_const_nhds hb1).trans
      (tendsto_nhds_unique tendsto_const_nhds hb2).symm
  · let D : (Fin 1 → Fin 4 → ℂ) → ℂ := fun w => E₁.H 1 α w - E₂.H 1 α w
    have h_univ : forward_tube_n 1 = Set.univ := by
      ext w
      simp only [Set.mem_univ, iff_true]
      intro i hi
      have hi0 : i.val = 0 := Fin.val_eq_zero i
      omega
    have hD_diff : DifferentiableOn ℂ D Set.univ := by
      rw [← h_univ]
      exact ((E₁.analytic 1 α).sub (E₂.analytic 1 α)).differentiableOn
    have hD_int_zero : ∀ (f : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ),
        HasCompactSupport (f : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        ∫ x : Fin 1 → Fin 4 → ℝ, D (fun i k => (x i k : ℂ)) * f x = 0 := by
      intro f hf_supp
      have hb := (E₁.boundary 1 α f unit_time_vector hv).sub
        (E₂.boundary 1 α f unit_time_vector hv)
      rw [sub_self] at hb
      have hcont1 : Continuous (fun x : Fin 1 → Fin 4 → ℝ => E₁.H 1 α (fun i k => (x i k : ℂ))) :=
        (E₁.analytic 1 α).continuousOn.comp_continuous
          (continuous_pi fun i => continuous_pi fun k =>
            Complex.continuous_ofReal.comp ((continuous_apply k).comp (continuous_apply i)))
          (fun _ => by rw [h_univ]; trivial)
      have hcont2 : Continuous (fun x : Fin 1 → Fin 4 → ℝ => E₂.H 1 α (fun i k => (x i k : ℂ))) :=
        (E₂.analytic 1 α).continuousOn.comp_continuous
          (continuous_pi fun i => continuous_pi fun k =>
            Complex.continuous_ofReal.comp ((continuous_apply k).comp (continuous_apply i)))
          (fun _ => by rw [h_univ]; trivial)
      have hint1 : Integrable (fun x : Fin 1 → Fin 4 → ℝ =>
          E₁.H 1 α (fun i k => (x i k : ℂ)) * f x) :=
        (hcont1.mul f.continuous).integrable_of_hasCompactSupport hf_supp.mul_left
      have hint2 : Integrable (fun x : Fin 1 → Fin 4 → ℝ =>
          E₂.H 1 α (fun i k => (x i k : ℂ)) * f x) :=
        (hcont2.mul f.continuous).integrable_of_hasCompactSupport hf_supp.mul_left
      have h_const : (fun t : ℝ =>
          (∫ x : Fin 1 → Fin 4 → ℝ,
            E₁.H 1 α (fun i k => (x i k : ℂ) +
              Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f x) -
          (∫ x : Fin 1 → Fin 4 → ℝ,
            E₂.H 1 α (fun i k => (x i k : ℂ) +
              Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f x)) =
          fun _ => ∫ x : Fin 1 → Fin 4 → ℝ, D (fun i k => (x i k : ℂ)) * f x := by
        ext t
        simp_rw [shift_zero_of_fin_one]
        rw [← MeasureTheory.integral_sub hint1 hint2]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp [D]
        ring
      rw [h_const] at hb
      exact tendsto_nhds_unique tendsto_const_nhds hb
    let D_flat : (Fin (1 * 4) → ℂ) → ℂ := fun w => D ((spacetimeFlatCLE_C 1).symm w)
    have hDf_diff : DifferentiableOn ℂ D_flat (TubeDomain (Set.univ : Set (Fin (1 * 4) → ℝ))) := by
      have h_tu : TubeDomain (Set.univ : Set (Fin (1 * 4) → ℝ)) = Set.univ := by
        ext w; simp [TubeDomain]
      rw [h_tu]
      exact hD_diff.comp (spacetimeFlatCLE_C 1).symm.toContinuousLinearMap.differentiableOn
        (Set.mapsTo_univ _ _)
    let ε_seq : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
    have hε_pos : ∀ k, 0 < ε_seq k := fun k => by dsimp [ε_seq]; positivity
    have hε_lim : Tendsto ε_seq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h_real : ∀ u₀ : Fin (1 * 4) → ℝ, D_flat (fun p => (u₀ p : ℂ)) = 0 := by
      intro u₀
      have h_tc_zero : ∀ k : ℕ,
          Distribution.tubeConv D_flat (Distribution.unitMollifier (1 * 4) (hε_pos k))
            (fun p => (u₀ p : ℂ)) = 0 := by
        intro k
        let χ := Distribution.unitMollifier (1 * 4) (hε_pos k)
        let φ : (Fin (1 * 4) → ℝ) → ℂ := fun s => (χ (u₀ - s) : ℂ)
        have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
          Complex.ofRealCLM.contDiff.comp
            ((Distribution.contDiff_unitMollifier (1 * 4) (hε_pos k)).comp
              (contDiff_const.sub contDiff_id))
        have hφ_supp : HasCompactSupport φ :=
          ((Distribution.hasCompactSupport_unitMollifier (1 * 4) (hε_pos k)).comp_homeomorph
            (Homeomorph.subLeft u₀)).comp_left Complex.ofReal_zero
        let ψ_S : SchwartzMap (Fin (1 * 4) → ℝ) ℂ := hφ_supp.toSchwartzMap hφ_cd
        let f_S : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := schwartzFlatCLM 1 ψ_S
        have hf_supp : HasCompactSupport (f_S : (Fin 1 → Fin 4 → ℝ) → ℂ) :=
          hφ_supp.comp_homeomorph (spacetimeFlatCLE 1).toHomeomorph
        have h0 := hD_int_zero f_S hf_supp
        have h_eq_int : Distribution.tubeConv D_flat χ (fun p => (u₀ p : ℂ)) =
            ∫ x : Fin 1 → Fin 4 → ℝ, D (fun i μ => (x i μ : ℂ)) * f_S x := by
          dsimp [Distribution.tubeConv]
          let g_s : (Fin (1 * 4) → ℝ) → ℂ := fun s => D_flat (fun p => (s p : ℂ)) * φ s
          have h_lhs_congr : (∫ t : Fin (1 * 4) → ℝ,
              D_flat (fun p => (u₀ p : ℂ) - (t p : ℂ)) * (χ t : ℂ)) =
              ∫ t : Fin (1 * 4) → ℝ, g_s (u₀ - t) := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
            dsimp [g_s, φ]
            rw [sub_sub_cancel]
            congr 2
            ext p
            simp
          rw [h_lhs_congr, MeasureTheory.integral_sub_left_eq_self g_s volume u₀,
              ← integral_comp_spacetimeFlatCLE 1]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp [g_s, D_flat, f_S, ψ_S]
          have h_symm : (spacetimeFlatCLE_C 1).symm (fun p => (spacetimeFlatCLE 1 x p : ℂ)) =
              fun i μ => (x i μ : ℂ) := by
            ext i μ
            simp only [spacetimeFlatCLE_C_symm_apply, spacetimeFlatCLE_apply,
              Equiv.symm_apply_apply]
          rw [h_symm]
          rfl
        exact h_eq_int.trans h0
      have h_tend := Distribution.tendsto_tubeConv_unitMollifier isOpen_univ
        hDf_diff.continuousOn (by simp [TubeDomain] : (fun p => (u₀ p : ℂ)) ∈ TubeDomain Set.univ)
        hε_pos hε_lim
      simp_rw [h_tc_zero] at h_tend
      exact (tendsto_nhds_unique tendsto_const_nhds h_tend).symm
    have hDf_all : ∀ w ∈ (Set.univ : Set (Fin (1 * 4) → ℂ)), D_flat w = 0 := by
      have hDf_univ : DifferentiableOn ℂ D_flat Set.univ := by
        have h_tu : TubeDomain (Set.univ : Set (Fin (1 * 4) → ℝ)) = Set.univ := by
          ext w; simp [TubeDomain]
        rwa [h_tu] at hDf_diff
      exact differentiableOn_eq_zero_of_convex_shifted_real isOpen_univ convex_univ
        (Set.mem_univ (0 : Fin (1 * 4) → ℂ)) hDf_univ
        (fun u₀ => by simpa using h_real u₀)
    have hz_eq := hDf_all (spacetimeFlatCLE_C 1 z) trivial
    dsimp [D_flat, D] at hz_eq
    rw [ContinuousLinearEquiv.symm_apply_apply] at hz_eq
    exact sub_eq_zero.mp hz_eq
  · let n : ℕ := n_pred + 2
    let d : ℕ := n * 4
    let U_flat : Set (Fin d → ℂ) := TubeDomain (forwardTubeConeFlat n)
    have hU_open : IsOpen U_flat := isOpen_TubeDomain (isOpen_forwardTubeConeFlat n)
    let D_flat : (Fin d → ℂ) → ℂ := fun w => tubeForwardFlat E₁ n α w - tubeForwardFlat E₂ n α w
    have hD_diff : DifferentiableOn ℂ D_flat U_flat :=
      (differentiableOn_tubeForwardFlat E₁ n α).sub (differentiableOn_tubeForwardFlat E₂ n α)
    let θ₀ : Fin d → ℝ := tubeBaseImFlat n
    have hθ₀ : θ₀ ∈ forwardTubeConeFlat n := tubeBaseImFlat_mem_forwardTubeConeFlat n
    have hD_bdy_cc : ∀ (φ : (Fin d → ℝ) → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Tendsto (fun t : ℝ => ∫ u : Fin d → ℝ,
          D_flat (fun p => (u p : ℂ) + ((t * θ₀ p : ℝ) : ℂ) * Complex.I) * φ u)
          (𝓝[>] 0) (𝓝 0) := by
      intro φ hφ_cd hφ_supp
      let ψ_S : SchwartzMap (Fin d → ℝ) ℂ := hφ_supp.toSchwartzMap hφ_cd
      let f_S : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := schwartzFlatCLM n ψ_S
      have hf_supp : HasCompactSupport (f_S : (Fin n → Fin 4 → ℝ) → ℂ) :=
        hφ_supp.comp_homeomorph (spacetimeFlatCLE n).toHomeomorph
      have hb := (E₁.boundary n α f_S unit_time_vector hv).sub
        (E₂.boundary n α f_S unit_time_vector hv)
      rw [sub_self] at hb
      refine hb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hz_mem : ∀ x : Fin n → Fin 4 → ℝ,
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) ∈
            forward_tube_n n := fun x =>
        tubeApproach_mem_forward_tube_n n x unit_time_vector hv t ht
      have h_line_cont : Continuous (fun x : Fin n → Fin 4 → ℝ =>
          (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ))) :=
        continuous_pi fun i => continuous_pi fun k =>
          (Complex.continuous_ofReal.comp
            ((continuous_apply k).comp (continuous_apply i))).add continuous_const
      have hint1 : Integrable (fun x : Fin n → Fin 4 → ℝ =>
          E₁.H n α (fun i k => (x i k : ℂ) +
            Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f_S x) :=
        (((E₁.analytic n α).continuousOn.comp_continuous h_line_cont hz_mem).mul
          f_S.continuous).integrable_of_hasCompactSupport hf_supp.mul_left
      have hint2 : Integrable (fun x : Fin n → Fin 4 → ℝ =>
          E₂.H n α (fun i k => (x i k : ℂ) +
            Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f_S x) :=
        (((E₂.analytic n α).continuousOn.comp_continuous h_line_cont hz_mem).mul
          f_S.continuous).integrable_of_hasCompactSupport hf_supp.mul_left
      rw [← MeasureTheory.integral_sub hint1 hint2, ← integral_comp_spacetimeFlatCLE n]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have h_symm_pt : (spacetimeFlatCLE_C n).symm
          (fun p => (spacetimeFlatCLE n x p : ℂ) + ((t * θ₀ p : ℝ) : ℂ) * Complex.I) =
          fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ) := by
        ext i k
        simp only [spacetimeFlatCLE_C_symm_apply, θ₀, tubeBaseImFlat, spacetimeFlatCLE_apply,
          Equiv.symm_apply_apply]
        push_cast
        ring
      have h_fS : f_S x = φ (spacetimeFlatCLE n x) := rfl
      change (E₁.H n α _ * f_S x) - (E₂.H n α _ * f_S x) =
        (E₁.H n α ((spacetimeFlatCLE_C n).symm _) -
          E₂.H n α ((spacetimeFlatCLE_C n).symm _)) * φ (spacetimeFlatCLE n x)
      rw [h_symm_pt, h_fS]
      exact (sub_mul _ _ _).symm
    let z_flat : Fin d → ℂ := spacetimeFlatCLE_C n z
    have hz_flat : z_flat ∈ U_flat := (mem_tubeDomain_forwardTubeConeFlat_iff n z).mpr hz
    let ε_seq : ℕ → ℝ := fun k => ((k : ℝ) + 2)⁻¹
    have hε_pos : ∀ k, 0 < ε_seq k := fun k => by dsimp [ε_seq]; positivity
    have hε_le : ∀ k, ε_seq k ≤ 1 / 2 := fun k => by
      dsimp [ε_seq]
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hε_lim : Tendsto ε_seq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let Φ_seq : ℕ → (Fin d → ℝ) → ℝ := fun k s =>
      ∫ v : Fin d → ℝ, Distribution.unitMollifier d (half_pos (hε_pos k)) v *
        Distribution.unitMollifier d (half_pos (hε_pos k)) (v - s)
    have h_tc_all_zero : ∀ k : ℕ, Distribution.tubeConv D_flat (Φ_seq k) z_flat = 0 :=
      fun k => tubeConv_eq_zero_of_bdy_cc_eps hD_diff hθ₀ hD_bdy_cc
        (hε_pos k) (hε_le k) z_flat hz_flat
    have hΦ_props : ∀ k : ℕ,
        ContDiff ℝ (⊤ : ℕ∞) (Φ_seq k) ∧
        (∀ s, 0 ≤ Φ_seq k s) ∧
        (∀ s, s ∉ Metric.closedBall (0 : Fin d → ℝ) (ε_seq k) → Φ_seq k s = 0) ∧
        Integrable (Φ_seq k) volume ∧
        (∫ s : Fin d → ℝ, Φ_seq k s = 1) := by
      intro k
      let ψ := Distribution.unitMollifier d (half_pos (hε_pos k))
      have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
        Distribution.contDiff_unitMollifier d (half_pos (hε_pos k))
      have hψ_supp : HasCompactSupport ψ :=
        Distribution.hasCompactSupport_unitMollifier d (half_pos (hε_pos k))
      have h_eq : Φ_seq k = ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun x => ψ (-x)) := by
        ext s
        rw [MeasureTheory.convolution_def]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        change ψ v * ψ (v - s) = ψ v * ψ (-(s - v))
        rw [neg_sub]
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (Φ_seq k) := by
        rw [h_eq]
        exact (hψ_supp.comp_homeomorph (Homeomorph.neg _)).contDiff_convolution_right
          (ContinuousLinearMap.mul ℝ ℝ) hψ_cd.continuous.locallyIntegrable
          (hψ_cd.comp contDiff_neg)
      have hsupp : HasCompactSupport (Φ_seq k) := by
        rw [h_eq]
        exact hψ_supp.convolution (ContinuousLinearMap.mul ℝ ℝ)
          (hψ_supp.comp_homeomorph (Homeomorph.neg _))
      have hnn : ∀ s, 0 ≤ Φ_seq k s := fun s =>
        integral_nonneg fun v => mul_nonneg
          (Distribution.nonneg_unitMollifier d (half_pos (hε_pos k)) v)
          (Distribution.nonneg_unitMollifier d (half_pos (hε_pos k)) (v - s))
      have h_out : ∀ s, s ∉ Metric.closedBall (0 : Fin d → ℝ) (ε_seq k) → Φ_seq k s = 0 := by
        intro s hs
        rw [Metric.mem_closedBall, dist_zero_right] at hs
        push Not at hs
        dsimp [Φ_seq]
        have h0_fn : (fun v : Fin d → ℝ => ψ v * ψ (v - s)) = fun _ => 0 := by
          ext v
          by_cases hv_le : ‖v‖ ≤ ε_seq k / 2
          · have hvs : ε_seq k / 2 < ‖v - s‖ := by
              have htri : ‖s‖ ≤ ‖v‖ + ‖v - s‖ := by
                calc ‖s‖ = ‖v - (v - s)‖ := by abel_nf
                  _ ≤ ‖v‖ + ‖v - s‖ := norm_sub_le _ _
              linarith
            have hψ0 : ψ (v - s) = 0 := by
              by_contra hne
              have hm := Distribution.tsupport_unitMollifier_subset d (half_pos (hε_pos k))
                (subset_tsupport ψ hne)
              rw [Metric.mem_closedBall, dist_zero_right] at hm
              linarith
            simp [hψ0]
          · push Not at hv_le
            have hψ0 : ψ v = 0 := by
              by_contra hne
              have hm := Distribution.tsupport_unitMollifier_subset d (half_pos (hε_pos k))
                (subset_tsupport ψ hne)
              rw [Metric.mem_closedBall, dist_zero_right] at hm
              linarith
            simp [hψ0]
        rw [h0_fn, MeasureTheory.integral_zero]
      have hint : Integrable (Φ_seq k) volume :=
        hcd.continuous.integrable_of_hasCompactSupport hsupp
      have hint_one : ∫ s : Fin d → ℝ, Φ_seq k s = 1 := by
        dsimp [Φ_seq]
        have h_prod_int : Integrable (Function.uncurry fun s v : Fin d → ℝ => ψ v * ψ (v - s))
            (volume.prod volume) := by
          have h_cont_p : Continuous (Function.uncurry fun s v : Fin d → ℝ => ψ v * ψ (v - s)) :=
            (hψ_cd.continuous.comp continuous_snd).mul
              (hψ_cd.continuous.comp (continuous_snd.sub continuous_fst))
          have h_supp_p : HasCompactSupport
              (Function.uncurry fun s v : Fin d → ℝ => ψ v * ψ (v - s)) := by
            refine HasCompactSupport.of_support_subset_isCompact
              ((isCompact_closedBall (0 : Fin d → ℝ) (ε_seq k)).prod
                (isCompact_closedBall (0 : Fin d → ℝ) (ε_seq k / 2))) ?_
            rintro ⟨s, v⟩ hsv
            rw [Function.mem_support, Function.uncurry_apply_pair] at hsv
            have hv_ne : ψ v ≠ 0 := left_ne_zero_of_mul hsv
            have hvs_ne : ψ (v - s) ≠ 0 := right_ne_zero_of_mul hsv
            have hv_b := Distribution.tsupport_unitMollifier_subset d (half_pos (hε_pos k))
              (subset_tsupport ψ hv_ne)
            have hvs_b := Distribution.tsupport_unitMollifier_subset d (half_pos (hε_pos k))
              (subset_tsupport ψ hvs_ne)
            refine ⟨?_, hv_b⟩
            rw [Metric.mem_closedBall, dist_zero_right] at hv_b hvs_b ⊢
            have htri : ‖s‖ ≤ ‖v‖ + ‖v - s‖ := by
              calc ‖s‖ = ‖v - (v - s)‖ := by abel_nf
                _ ≤ ‖v‖ + ‖v - s‖ := norm_sub_le _ _
            linarith
          exact h_cont_p.integrable_of_hasCompactSupport h_supp_p
        rw [MeasureTheory.integral_integral_swap h_prod_int]
        have h_inner : ∀ v : Fin d → ℝ,
            (∫ s : Fin d → ℝ, ψ v * ψ (v - s)) = ψ v := by
          intro v
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_left_eq_self ψ volume v,
              Distribution.integral_unitMollifier d (half_pos (hε_pos k)), mul_one]
        simp_rw [h_inner]
        exact Distribution.integral_unitMollifier d (half_pos (hε_pos k))
      exact ⟨hcd, hnn, h_out, hint, hint_one⟩
    have h_tend_fz : Tendsto (fun k => Distribution.tubeConv D_flat (Φ_seq k) z_flat)
        atTop (𝓝 (D_flat z_flat)) := by
      let sh : (Fin d → ℝ) → (Fin d → ℂ) := fun s p => z_flat p - (s p : ℂ)
      have hsh_cont : Continuous sh :=
        continuous_pi fun p =>
          continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply p))
      have hsh0 : sh 0 = z_flat := by ext p; simp [sh]
      have hf_at : ContinuousAt (D_flat ∘ sh) 0 := by
        have h1 : ContinuousAt D_flat (sh 0) := by
          rw [hsh0]
          exact hD_diff.continuousOn.continuousAt (hU_open.mem_nhds hz_flat)
        exact h1.comp hsh_cont.continuousAt
      rw [Metric.tendsto_atTop]
      intro η hη
      rcases Metric.continuousAt_iff.mp hf_at (η / 2) (half_pos hη) with ⟨δ, hδ, h_close⟩
      rcases (Metric.tendsto_atTop.mp hε_lim) (δ / 2) (half_pos hδ) with ⟨K, hK⟩
      refine ⟨K, fun k hk => ?_⟩
      obtain ⟨hcd_k, hnn_k, hout_k, hint_k, hint1_k⟩ := hΦ_props k
      have hε_lt : ε_seq k < δ := by
        have h1 := hK k hk
        rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos k)] at h1
        linarith
      have hΦ_int_c : Integrable (fun s => (Φ_seq k s : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp hint_k
      have h_fz_eq : D_flat z_flat = ∫ s, D_flat z_flat * (Φ_seq k s : ℂ) := by
        rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, hint1_k,
            Complex.ofReal_one, mul_one]
      have hf_int : Integrable (fun s => D_flat (sh s) * (Φ_seq k s : ℂ)) volume := by
        have hsupp_k : HasCompactSupport (Φ_seq k) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (ε_seq k))
            (fun s hs => by by_contra hnot; exact hs (hout_k s hnot))
        exact ((hD_diff.continuousOn.comp_continuous hsh_cont
          fun s => Distribution.tube_sub_ofReal_mem hz_flat s).mul
          (Complex.continuous_ofReal.comp hcd_k.continuous)).integrable_of_hasCompactSupport
          ((hsupp_k.comp_left Complex.ofReal_zero).mul_left)
      rw [dist_eq_norm]
      have h_diff_eq : Distribution.tubeConv D_flat (Φ_seq k) z_flat - D_flat z_flat =
          ∫ s, (D_flat (sh s) - D_flat z_flat) * (Φ_seq k s : ℂ) := by
        conv_lhs => rw [h_fz_eq]
        dsimp [Distribution.tubeConv, sh]
        rw [← MeasureTheory.integral_sub hf_int (hΦ_int_c.const_mul (D_flat z_flat))]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => by ring)
      rw [h_diff_eq]
      have h_pt : ∀ s : Fin d → ℝ,
          ‖(D_flat (sh s) - D_flat z_flat) * (Φ_seq k s : ℂ)‖ ≤ (η / 2) * Φ_seq k s := by
        intro s
        by_cases hΦs : Φ_seq k s = 0
        · simp [hΦs]
        · have hs_ball : s ∈ Metric.closedBall (0 : Fin d → ℝ) (ε_seq k) := by
            by_contra hnot
            exact hΦs (hout_k s hnot)
          have hs_δ : dist s 0 < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp hs_ball) hε_lt
          have hf_le : ‖D_flat (sh s) - D_flat z_flat‖ ≤ η / 2 := by
            have hc := h_close hs_δ
            dsimp [Function.comp] at hc
            rw [hsh0, dist_eq_norm] at hc
            exact hc.le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn_k s)]
          exact mul_le_mul_of_nonneg_right hf_le (hnn_k s)
      calc ‖∫ s, (D_flat (sh s) - D_flat z_flat) * (Φ_seq k s : ℂ)‖
          ≤ ∫ s, (η / 2) * Φ_seq k s :=
            norm_integral_le_of_norm_le (hint_k.const_mul (η / 2))
              (Filter.Eventually.of_forall h_pt)
        _ = η / 2 := by rw [MeasureTheory.integral_const_mul, hint1_k, mul_one]
        _ < η := half_lt_self hη
    simp_rw [h_tc_all_zero] at h_tend_fz
    have hz_zero : D_flat z_flat = 0 := (tendsto_nhds_unique tendsto_const_nhds h_tend_fz).symm
    dsimp [D_flat, tubeForwardFlat, z_flat] at hz_zero
    rw [ContinuousLinearEquiv.symm_apply_apply] at hz_zero
    exact sub_eq_zero.mp hz_zero

omit [Fintype ι] [DecidableEq ι] in
lemma norm_le_max_concatProjCLM (j k : ℕ) (x : Fin (j + k) → Fin 4 → ℝ) :
    ‖x‖ ≤ max ‖concatProjLeftCLM j k x‖ ‖concatProjRightCLM j k x‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun s => ?_
  by_cases hs : s.val < j
  · let i : Fin j := Fin.rev ⟨s.val, hs⟩
    have hs_eq : s = Fin.castAdd k (Fin.rev i) := by
      dsimp [i]
      rw [Fin.rev_rev]
      ext
      rfl
    rw [hs_eq]
    exact (norm_le_pi_norm (concatProjLeftCLM j k x) i).trans (le_max_left _ _)
  · have h_ge : j ≤ s.val := by omega
    let t : Fin k := ⟨s.val - j, Nat.sub_lt_left_of_lt_add h_ge s.isLt⟩
    have hs_eq : s = Fin.natAdd j t := by
      ext
      dsimp [t]
      omega
    rw [hs_eq]
    exact (norm_le_pi_norm (concatProjRightCLM j k x) t).trans (le_max_right _ _)

omit [Fintype ι] [DecidableEq ι] in
lemma norm_pow_le_add_concatProjCLM (j k l : ℕ) (x : Fin (j + k) → Fin 4 → ℝ) :
    ‖x‖ ^ l ≤ ‖concatProjLeftCLM j k x‖ ^ l + ‖concatProjRightCLM j k x‖ ^ l := by
  have h1 := pow_le_pow_left₀ (norm_nonneg x) (norm_le_max_concatProjCLM j k x) l
  rcases le_total ‖concatProjLeftCLM j k x‖ ‖concatProjRightCLM j k x‖ with hle | hle
  · rw [max_eq_right hle] at h1
    exact h1.trans (le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) l))
  · rw [max_eq_left hle] at h1
    exact h1.trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) l))

omit [Fintype ι] [DecidableEq ι] in
lemma norm_iteratedFDeriv_conj_f_comp_concatProjLeft_le (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (l q : ℕ) (x : Fin (j + k) → Fin 4 → ℝ) :
    ‖concatProjLeftCLM j k x‖ ^ l *
      ‖iteratedFDeriv ℝ q
        (fun y : Fin (j + k) → Fin 4 → ℝ => (starRingEnd ℂ) (f (concatProjLeftCLM j k y))) x‖ ≤
      SchwartzMap.seminorm ℝ l q f := by
  let L := concatProjLeftCLM j k
  let C_conj : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hC_norm : ‖C_conj‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      change ‖(starRingEnd ℂ) w‖ ≤ 1 * ‖w‖
      rw [one_mul, RingHomIsometric.norm_map]
  have hf_sm : ContDiff ℝ (q : ℕ∞) (f : (Fin j → Fin 4 → ℝ) → ℂ) :=
    (f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)
  have h_fn : (fun y : Fin (j + k) → Fin 4 → ℝ => (starRingEnd ℂ) (f (L y))) =
      C_conj ∘ ((f : (Fin j → Fin 4 → ℝ) → ℂ) ∘ L) := rfl
  rw [h_fn, C_conj.iteratedFDeriv_comp_left (hf_sm.comp L.contDiff).contDiffAt le_rfl]
  have h_c1 : ‖C_conj.compContinuousMultilinearMap
      (iteratedFDeriv ℝ q ((f : (Fin j → Fin 4 → ℝ) → ℂ) ∘ L) x)‖ ≤
      ‖iteratedFDeriv ℝ q ((f : (Fin j → Fin 4 → ℝ) → ℂ) ∘ L) x‖ := by
    have h := C_conj.norm_compContinuousMultilinearMap_le
      (iteratedFDeriv ℝ q ((f : (Fin j → Fin 4 → ℝ) → ℂ) ∘ L) x)
    nlinarith [norm_nonneg (iteratedFDeriv ℝ q ((f : (Fin j → Fin 4 → ℝ) → ℂ) ∘ L) x)]
  have h_c2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ q (f : (Fin j → Fin 4 → ℝ) → ℂ) (L x)) (fun _ : Fin q => L)
  rw [← L.iteratedFDeriv_comp_right hf_sm x le_rfl] at h_c2
  have h_prod : (∏ _ : Fin q, ‖L‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg L) (fun _ _ => opNorm_concatProjLeftCLM_le_one j k)
  have h_le_f : ‖C_conj.compContinuousMultilinearMap
      (iteratedFDeriv ℝ q ((f : (Fin j → Fin 4 → ℝ) → ℂ) ∘ L) x)‖ ≤
      ‖iteratedFDeriv ℝ q (f : (Fin j → Fin 4 → ℝ) → ℂ) (L x)‖ := by
    have h_pnn : 0 ≤ ∏ _ : Fin q, ‖L‖ := Finset.prod_nonneg fun _ _ => norm_nonneg L
    nlinarith [norm_nonneg (iteratedFDeriv ℝ q (f : (Fin j → Fin 4 → ℝ) → ℂ) (L x))]
  calc ‖L x‖ ^ l * ‖C_conj.compContinuousMultilinearMap _‖
      ≤ ‖L x‖ ^ l * ‖iteratedFDeriv ℝ q (f : (Fin j → Fin 4 → ℝ) → ℂ) (L x)‖ :=
        mul_le_mul_of_nonneg_left h_le_f (pow_nonneg (norm_nonneg _) l)
    _ ≤ SchwartzMap.seminorm ℝ l q f := SchwartzMap.le_seminorm ℝ l q f (L x)

omit [Fintype ι] [DecidableEq ι] in
lemma norm_iteratedFDeriv_g_comp_concatProjRight_le (j k : ℕ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (l q : ℕ) (x : Fin (j + k) → Fin 4 → ℝ) :
    ‖concatProjRightCLM j k x‖ ^ l *
      ‖iteratedFDeriv ℝ q
        (fun y : Fin (j + k) → Fin 4 → ℝ => g (concatProjRightCLM j k y)) x‖ ≤
      SchwartzMap.seminorm ℝ l q g := by
  let R_p := concatProjRightCLM j k
  have hg_sm : ContDiff ℝ (q : ℕ∞) (g : (Fin k → Fin 4 → ℝ) → ℂ) :=
    (g.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)
  have h_fn : (fun y : Fin (j + k) → Fin 4 → ℝ => g (R_p y)) =
      (g : (Fin k → Fin 4 → ℝ) → ℂ) ∘ R_p := rfl
  rw [h_fn, R_p.iteratedFDeriv_comp_right hg_sm x le_rfl]
  have h_c2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ q (g : (Fin k → Fin 4 → ℝ) → ℂ) (R_p x)) (fun _ : Fin q => R_p)
  have h_prod : (∏ _ : Fin q, ‖R_p‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg R_p)
      (fun _ _ => opNorm_concatProjRightCLM_le_one j k)
  have h_le_g : ‖(iteratedFDeriv ℝ q (g : (Fin k → Fin 4 → ℝ) → ℂ) (R_p x)).compContinuousLinearMap
      (fun _ : Fin q => R_p)‖ ≤
      ‖iteratedFDeriv ℝ q (g : (Fin k → Fin 4 → ℝ) → ℂ) (R_p x)‖ := by
    have h_pnn : 0 ≤ ∏ _ : Fin q, ‖R_p‖ := Finset.prod_nonneg fun _ _ => norm_nonneg R_p
    nlinarith [norm_nonneg (iteratedFDeriv ℝ q (g : (Fin k → Fin 4 → ℝ) → ℂ) (R_p x))]
  calc ‖R_p x‖ ^ l * ‖(iteratedFDeriv ℝ q (g : (Fin k → Fin 4 → ℝ) → ℂ) (R_p x)
          ).compContinuousLinearMap (fun _ => R_p)‖
      ≤ ‖R_p x‖ ^ l * ‖iteratedFDeriv ℝ q (g : (Fin k → Fin 4 → ℝ) → ℂ) (R_p x)‖ :=
        mul_le_mul_of_nonneg_left h_le_g (pow_nonneg (norm_nonneg _) l)
    _ ≤ SchwartzMap.seminorm ℝ l q g := SchwartzMap.le_seminorm ℝ l q g (R_p x)

omit [Fintype ι] [DecidableEq ι] in
noncomputable def borchersConcatSchwartz (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ where
  toFun x := (starRingEnd ℂ) (f (concatProjLeftCLM j k x)) * g (concatProjRightCLM j k x)
  smooth' :=
    (Complex.conjCLE.contDiff.comp ((f.smooth ⊤).comp (concatProjLeftCLM j k).contDiff)).mul
      ((g.smooth ⊤).comp (concatProjRightCLM j k).contDiff)
  decay' l m := by
    let B_val : ℝ := ∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ) *
      (SchwartzMap.seminorm ℝ l q f * SchwartzMap.seminorm ℝ 0 (m - q) g +
        SchwartzMap.seminorm ℝ 0 q f * SchwartzMap.seminorm ℝ l (m - q) g)
    refine ⟨B_val, fun x => ?_⟩
    let fL : (Fin (j + k) → Fin 4 → ℝ) → ℂ := fun y => (starRingEnd ℂ) (f (concatProjLeftCLM j k y))
    let gR : (Fin (j + k) → Fin 4 → ℝ) → ℂ := fun y => g (concatProjRightCLM j k y)
    have hfL_sm : ContDiff ℝ (⊤ : ℕ∞) fL :=
      Complex.conjCLE.contDiff.comp ((f.smooth ⊤).comp (concatProjLeftCLM j k).contDiff)
    have hgR_sm : ContDiff ℝ (⊤ : ℕ∞) gR :=
      (g.smooth ⊤).comp (concatProjRightCLM j k).contDiff
    have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := fL) (g := gR) (n := m) (N := (⊤ : ℕ∞))
      hfL_sm hgR_sm x (WithTop.coe_le_coe.mpr le_top)
    have h_pow := norm_pow_le_add_concatProjCLM j k l x
    calc ‖x‖ ^ l * ‖iteratedFDeriv ℝ m (fun y => fL y * gR y) x‖
        ≤ (‖concatProjLeftCLM j k x‖ ^ l + ‖concatProjRightCLM j k x‖ ^ l) *
            ∑ q ∈ Finset.range (m + 1),
              (m.choose q : ℝ) * ‖iteratedFDeriv ℝ q fL x‖ * ‖iteratedFDeriv ℝ (m - q) gR x‖ :=
          mul_le_mul h_pow h_leib (norm_nonneg _)
            (add_nonneg (pow_nonneg (norm_nonneg _) l) (pow_nonneg (norm_nonneg _) l))
      _ = ∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ) *
            ((‖concatProjLeftCLM j k x‖ ^ l * ‖iteratedFDeriv ℝ q fL x‖) *
              (‖concatProjRightCLM j k x‖ ^ 0 * ‖iteratedFDeriv ℝ (m - q) gR x‖) +
            (‖concatProjLeftCLM j k x‖ ^ 0 * ‖iteratedFDeriv ℝ q fL x‖) *
              (‖concatProjRightCLM j k x‖ ^ l * ‖iteratedFDeriv ℝ (m - q) gR x‖)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [pow_zero, one_mul]
          ring
      _ ≤ B_val := by
          refine Finset.sum_le_sum fun q _ => ?_
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
          · exact mul_le_mul
              (norm_iteratedFDeriv_conj_f_comp_concatProjLeft_le j k f l q x)
              (norm_iteratedFDeriv_g_comp_concatProjRight_le j k g 0 (m - q) x)
              (by positivity) (apply_nonneg _ _)
          · exact mul_le_mul
              (norm_iteratedFDeriv_conj_f_comp_concatProjLeft_le j k f 0 q x)
              (norm_iteratedFDeriv_g_comp_concatProjRight_le j k g l (m - q) x)
              (by positivity) (apply_nonneg _ _)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma borchersConcatSchwartz_apply (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (x : Fin (j + k) → Fin 4 → ℝ) :
    borchersConcatSchwartz j k f g x =
      (starRingEnd ℂ) (f (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        g (fun i => x (Fin.natAdd j i)) := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma borchersConcatSchwartz_eq_wightmanConcatSchwartz (j k : ℕ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    borchersConcatSchwartz j k f.val g.val = wightmanConcatSchwartz j k f g := by
  ext x
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma seminorm_borchersConcatSchwartz_le (j k l m : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    SchwartzMap.seminorm ℝ l m (borchersConcatSchwartz j k f g) ≤
      ∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ) *
        (SchwartzMap.seminorm ℝ l q f * SchwartzMap.seminorm ℝ 0 (m - q) g +
          SchwartzMap.seminorm ℝ 0 q f * SchwartzMap.seminorm ℝ l (m - q) g) := by
  let B_val : ℝ := ∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ) *
    (SchwartzMap.seminorm ℝ l q f * SchwartzMap.seminorm ℝ 0 (m - q) g +
      SchwartzMap.seminorm ℝ 0 q f * SchwartzMap.seminorm ℝ l (m - q) g)
  have hB_nn : 0 ≤ B_val := Finset.sum_nonneg fun q _ =>
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
        (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
  refine SchwartzMap.seminorm_le_bound ℝ l m (borchersConcatSchwartz j k f g) hB_nn fun x => ?_
  let fL : (Fin (j + k) → Fin 4 → ℝ) → ℂ := fun y => (starRingEnd ℂ) (f (concatProjLeftCLM j k y))
  let gR : (Fin (j + k) → Fin 4 → ℝ) → ℂ := fun y => g (concatProjRightCLM j k y)
  have hfL_sm : ContDiff ℝ (⊤ : ℕ∞) fL :=
    Complex.conjCLE.contDiff.comp ((f.smooth ⊤).comp (concatProjLeftCLM j k).contDiff)
  have hgR_sm : ContDiff ℝ (⊤ : ℕ∞) gR :=
    (g.smooth ⊤).comp (concatProjRightCLM j k).contDiff
  have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := fL) (g := gR) (n := m) (N := (⊤ : ℕ∞))
    hfL_sm hgR_sm x (WithTop.coe_le_coe.mpr le_top)
  have h_pow := norm_pow_le_add_concatProjCLM j k l x
  calc ‖x‖ ^ l * ‖iteratedFDeriv ℝ m (borchersConcatSchwartz j k f g :
          (Fin (j + k) → Fin 4 → ℝ) → ℂ) x‖
      ≤ (‖concatProjLeftCLM j k x‖ ^ l + ‖concatProjRightCLM j k x‖ ^ l) *
          ∑ q ∈ Finset.range (m + 1),
            (m.choose q : ℝ) * ‖iteratedFDeriv ℝ q fL x‖ * ‖iteratedFDeriv ℝ (m - q) gR x‖ :=
        mul_le_mul h_pow h_leib (norm_nonneg _)
          (add_nonneg (pow_nonneg (norm_nonneg _) l) (pow_nonneg (norm_nonneg _) l))
    _ = ∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ) *
          ((‖concatProjLeftCLM j k x‖ ^ l * ‖iteratedFDeriv ℝ q fL x‖) *
            (‖concatProjRightCLM j k x‖ ^ 0 * ‖iteratedFDeriv ℝ (m - q) gR x‖) +
          (‖concatProjLeftCLM j k x‖ ^ 0 * ‖iteratedFDeriv ℝ q fL x‖) *
            (‖concatProjRightCLM j k x‖ ^ l * ‖iteratedFDeriv ℝ (m - q) gR x‖)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [pow_zero, one_mul]
        ring
    _ ≤ B_val := by
        refine Finset.sum_le_sum fun q _ => ?_
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · exact mul_le_mul
            (norm_iteratedFDeriv_conj_f_comp_concatProjLeft_le j k f l q x)
            (norm_iteratedFDeriv_g_comp_concatProjRight_le j k g 0 (m - q) x)
            (by positivity) (apply_nonneg _ _)
        · exact mul_le_mul
            (norm_iteratedFDeriv_conj_f_comp_concatProjLeft_le j k f 0 q x)
            (norm_iteratedFDeriv_g_comp_concatProjRight_le j k g l (m - q) x)
            (by positivity) (apply_nonneg _ _)

lemma wightmanBasis_compactSchwartzAdd
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (j : ℕ) (α : Fin j → ι)
    (f₁ f₂ : CompactSchwartz j) :
    wightmanBasis WData ⟨j, (α, compactSchwartzAdd j f₁ f₂)⟩ =
      wightmanBasis WData ⟨j, (α, f₁)⟩ + wightmanBasis WData ⟨j, (α, f₂)⟩ := by
  dsimp [wightmanBasis]
  rw [← map_add]
  refine completion_coe_eq_of_inner_eq ?_ ?_ ?_
  · rw [inner_add_right, inner_wightmanBasisPre, inner_wightmanBasisPre, inner_wightmanBasisPre]
    simp only [wightmanKernel_mk, wightmanConcatSchwartz_add_right, map_add, mul_add,
      Finset.sum_add_distrib]
  · rw [inner_add_left, inner_wightmanBasisPre, inner_wightmanBasisPre, inner_wightmanBasisPre]
    simp only [wightmanKernel_mk, wightmanConcatSchwartz_add_left, map_add, mul_add,
      Finset.sum_add_distrib]
  · rw [inner_add_left, inner_add_right, inner_add_right,
        inner_wightmanBasisPre, inner_wightmanBasisPre, inner_wightmanBasisPre,
        inner_wightmanBasisPre, inner_wightmanBasisPre]
    simp only [wightmanKernel_mk, wightmanConcatSchwartz_add_left,
      wightmanConcatSchwartz_add_right, map_add, mul_add, Finset.sum_add_distrib]
    abel

lemma wightmanBasis_compactSchwartzSMul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (j : ℕ) (α : Fin j → ι)
    (c : ℂ) (f : CompactSchwartz j) :
    wightmanBasis WData ⟨j, (α, compactSchwartzSMul j c f)⟩ =
      c • wightmanBasis WData ⟨j, (α, f)⟩ := by
  dsimp [wightmanBasis]
  rw [← map_smul]
  refine completion_coe_eq_of_inner_eq ?_ ?_ ?_
  · rw [inner_smul_right, inner_wightmanBasisPre, inner_wightmanBasisPre]
    simp only [wightmanKernel_mk, wightmanConcatSchwartz_smul_right, map_smul, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  · rw [inner_smul_left, inner_wightmanBasisPre, inner_wightmanBasisPre]
    simp only [wightmanKernel_mk, wightmanConcatSchwartz_smul_left, map_smul, smul_eq_mul,
      Finset.mul_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun β _ => by ring
  · rw [inner_smul_left, inner_smul_right, inner_wightmanBasisPre, inner_wightmanBasisPre]
    simp only [wightmanKernel_mk, wightmanConcatSchwartz_smul_left,
      wightmanConcatSchwartz_smul_right, map_smul, smul_eq_mul, Finset.mul_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun β _ => by ring

lemma exists_wightmanBasis_seminorm_bound
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (j : ℕ) (α : Fin j → ι) :
    ∃ (s : Finset (ℕ × ℕ)) (K : ℝ), 0 < K ∧
      ∀ f_c : CompactSchwartz j,
        ‖wightmanBasis WData ⟨j, (α, f_c)⟩‖ ≤
          K * (s.sup (schwartzSeminormFamily ℝ (Fin j → Fin 4 → ℝ) ℂ)) f_c.val := by
  let T_diag : SchwartzMap (Fin (j + j) → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
    ∑ β : Fin j → ι,
      (∏ i : Fin j, S.C (α i) (β i)) • WData.W (j + j) (Fin.append (β ∘ Fin.rev) α)
  obtain ⟨s₀, C_T, hCT_pos, hT_bound⟩ := schwartz_clm_bound (j + j) T_diag
  let s : Finset (ℕ × ℕ) :=
    s₀.biUnion fun lm =>
      (Finset.range (lm.2 + 1)).biUnion fun q =>
        {(lm.1, q), (0, lm.2 - q), (0, q), (lm.1, lm.2 - q)}
  let M : ℝ :=
    (∑ lm ∈ s₀, ∑ q ∈ Finset.range (lm.2 + 1), (lm.2.choose q : ℝ) * 2) + 1
  have hM_pos : 0 < M := by
    dsimp [M]
    have h_nn : 0 ≤ ∑ lm ∈ s₀, ∑ q ∈ Finset.range (lm.2 + 1), (lm.2.choose q : ℝ) * 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    linarith
  let K : ℝ := Real.sqrt (C_T * M) + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨s, K, hK_pos, fun f_c => ?_⟩
  let fam := schwartzSeminormFamily ℝ (Fin j → Fin 4 → ℝ) ℂ
  let p_s := (s.sup fam) f_c.val
  have hps_nn : 0 ≤ p_s := apply_nonneg _ _
  have h_sup_le : (s₀.sup (schwartzSeminormFamily ℝ (Fin (j + j) → Fin 4 → ℝ) ℂ))
      (borchersConcatSchwartz j j f_c.val f_c.val) ≤ M * p_s ^ 2 := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun lm hlm => ?_
    have h_sem := seminorm_borchersConcatSchwartz_le j j lm.1 lm.2 f_c.val f_c.val
    change SchwartzMap.seminorm ℝ lm.1 lm.2 (borchersConcatSchwartz j j f_c.val f_c.val) ≤ _
    have h_lm_le : SchwartzMap.seminorm ℝ lm.1 lm.2
        (borchersConcatSchwartz j j f_c.val f_c.val) ≤
        (∑ q ∈ Finset.range (lm.2 + 1), (lm.2.choose q : ℝ) * 2) * p_s ^ 2 := by
      refine h_sem.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq => ?_
      have h_in1 : (lm.1, q) ∈ s := Finset.mem_biUnion.mpr ⟨lm, hlm,
        Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩⟩
      have h_in2 : (0, lm.2 - q) ∈ s := Finset.mem_biUnion.mpr ⟨lm, hlm,
        Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩⟩
      have h_in3 : (0, q) ∈ s := Finset.mem_biUnion.mpr ⟨lm, hlm,
        Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩⟩
      have h_in4 : (lm.1, lm.2 - q) ∈ s := Finset.mem_biUnion.mpr ⟨lm, hlm,
        Finset.mem_biUnion.mpr ⟨q, hq, by simp⟩⟩
      have hle1 : SchwartzMap.seminorm ℝ lm.1 q f_c.val ≤ p_s :=
        Seminorm.le_def.mp (Finset.le_sup (f := fam) h_in1) f_c.val
      have hle2 : SchwartzMap.seminorm ℝ 0 (lm.2 - q) f_c.val ≤ p_s :=
        Seminorm.le_def.mp (Finset.le_sup (f := fam) h_in2) f_c.val
      have hle3 : SchwartzMap.seminorm ℝ 0 q f_c.val ≤ p_s :=
        Seminorm.le_def.mp (Finset.le_sup (f := fam) h_in3) f_c.val
      have hle4 : SchwartzMap.seminorm ℝ lm.1 (lm.2 - q) f_c.val ≤ p_s :=
        Seminorm.le_def.mp (Finset.le_sup (f := fam) h_in4) f_c.val
      have hp1 : SchwartzMap.seminorm ℝ lm.1 q f_c.val *
          SchwartzMap.seminorm ℝ 0 (lm.2 - q) f_c.val ≤ p_s ^ 2 := by
        rw [sq]; exact mul_le_mul hle1 hle2 (apply_nonneg _ _) hps_nn
      have hp2 : SchwartzMap.seminorm ℝ 0 q f_c.val *
          SchwartzMap.seminorm ℝ lm.1 (lm.2 - q) f_c.val ≤ p_s ^ 2 := by
        rw [sq]; exact mul_le_mul hle3 hle4 (apply_nonneg _ _) hps_nn
      have h_sum2 : SchwartzMap.seminorm ℝ lm.1 q f_c.val *
          SchwartzMap.seminorm ℝ 0 (lm.2 - q) f_c.val +
          SchwartzMap.seminorm ℝ 0 q f_c.val *
          SchwartzMap.seminorm ℝ lm.1 (lm.2 - q) f_c.val ≤ 2 * p_s ^ 2 := by linarith
      calc (lm.2.choose q : ℝ) * (SchwartzMap.seminorm ℝ lm.1 q f_c.val *
            SchwartzMap.seminorm ℝ 0 (lm.2 - q) f_c.val +
            SchwartzMap.seminorm ℝ 0 q f_c.val *
            SchwartzMap.seminorm ℝ lm.1 (lm.2 - q) f_c.val)
          ≤ (lm.2.choose q : ℝ) * (2 * p_s ^ 2) :=
            mul_le_mul_of_nonneg_left h_sum2 (Nat.cast_nonneg _)
        _ = (lm.2.choose q : ℝ) * 2 * p_s ^ 2 := by ring
    refine h_lm_le.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg p_s))
    have h_single : (∑ q ∈ Finset.range (lm.2 + 1), (lm.2.choose q : ℝ) * 2) ≤
        ∑ lm' ∈ s₀, ∑ q ∈ Finset.range (lm'.2 + 1), (lm'.2.choose q : ℝ) * 2 :=
      Finset.single_le_sum
        (f := fun lm' : ℕ × ℕ => ∑ q ∈ Finset.range (lm'.2 + 1), (lm'.2.choose q : ℝ) * 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hlm
    dsimp [M]
    linarith
  have h_norm_sq : ‖wightmanBasis WData ⟨j, (α, f_c)⟩‖ ^ 2 ≤ (K * p_s) ^ 2 := by
    have h_re_eq : ‖wightmanBasis WData ⟨j, (α, f_c)⟩‖ ^ 2 =
        (⟪wightmanBasis WData ⟨j, (α, f_c)⟩, wightmanBasis WData ⟨j, (α, f_c)⟩⟫_ℂ).re := by
      have h_nsq := @norm_sq_eq_re_inner ℂ _ _ _ _ (wightmanBasis WData ⟨j, (α, f_c)⟩)
      exact h_nsq
    have h_ker_eq : ⟪wightmanBasis WData ⟨j, (α, f_c)⟩,
        wightmanBasis WData ⟨j, (α, f_c)⟩⟫_ℂ =
        T_diag (borchersConcatSchwartz j j f_c.val f_c.val) := by
      rw [inner_wightmanBasis, wightmanKernel_mk,
          ← borchersConcatSchwartz_eq_wightmanConcatSchwartz]
      have h_sum_clm : ∀ (c : (Fin j → ι) → ℂ)
          (L : (Fin j → ι) → (SchwartzMap (Fin (j + j) → Fin 4 → ℝ) ℂ →L[ℂ] ℂ))
          (g : SchwartzMap (Fin (j + j) → Fin 4 → ℝ) ℂ),
          (∑ β : Fin j → ι, c β • L β) g = ∑ β : Fin j → ι, c β * L β g :=
        fun c L g => by simp [sum_apply, smul_apply, smul_eq_mul]
      exact (h_sum_clm _ _ _).symm
    rw [h_re_eq, h_ker_eq]
    calc (T_diag (borchersConcatSchwartz j j f_c.val f_c.val)).re
        ≤ ‖T_diag (borchersConcatSchwartz j j f_c.val f_c.val)‖ := Complex.re_le_norm _
      _ ≤ C_T * (s₀.sup (schwartzSeminormFamily ℝ (Fin (j + j) → Fin 4 → ℝ) ℂ))
            (borchersConcatSchwartz j j f_c.val f_c.val) := hT_bound _
      _ ≤ C_T * (M * p_s ^ 2) := mul_le_mul_of_nonneg_left h_sup_le hCT_pos.le
      _ = (Real.sqrt (C_T * M) * p_s) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
      _ ≤ (K * p_s) ^ 2 := by
          have h_rt_le : Real.sqrt (C_T * M) * p_s ≤ K * p_s :=
            mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hps_nn
          exact pow_le_pow_left₀ (by positivity) h_rt_le 2
  have h_abs := sq_le_sq.mp h_norm_sq
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hK_pos.le hps_nn)] at h_abs
  exact h_abs

omit [Fintype ι] [DecidableEq ι] in
lemma compactCutoff_add (n : ℕ) (f₁ f₂ : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (m : ℕ) :
    compactCutoff n (f₁ + f₂) m =
      compactSchwartzAdd n (compactCutoff n f₁ m) (compactCutoff n f₂ m) := by
  apply Subtype.ext
  ext x
  simp [compactCutoff_val, compactSchwartzAdd_val, schwartzCutoffSeq_apply, mul_add]

omit [Fintype ι] [DecidableEq ι] in
lemma compactCutoff_smul (n : ℕ) (c : ℂ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (m : ℕ) :
    compactCutoff n (c • f) m =
      compactSchwartzSMul n c (compactCutoff n f m) := by
  apply Subtype.ext
  ext x
  simp only [compactCutoff_val, schwartzCutoffSeq_apply, compactSchwartzSMul_val,
    _root_.smul_apply, smul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
def compactSchwartzSub (n : ℕ) (f₁ f₂ : CompactSchwartz n) : CompactSchwartz n :=
  compactSchwartzAdd n f₁ (compactSchwartzSMul n (-1) f₂)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma compactSchwartzSub_val (n : ℕ) (f₁ f₂ : CompactSchwartz n) :
    (compactSchwartzSub n f₁ f₂).val = f₁.val - f₂.val := by
  ext x
  change f₁.val x + (-1 : ℂ) * f₂.val x = f₁.val x - f₂.val x
  ring

lemma wightmanBasis_compactSchwartzSub
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (j : ℕ) (α : Fin j → ι)
    (f₁ f₂ : CompactSchwartz j) :
    wightmanBasis WData ⟨j, (α, compactSchwartzSub j f₁ f₂)⟩ =
      wightmanBasis WData ⟨j, (α, f₁)⟩ - wightmanBasis WData ⟨j, (α, f₂)⟩ := by
  dsimp [compactSchwartzSub]
  rw [wightmanBasis_compactSchwartzAdd, wightmanBasis_compactSchwartzSMul,
      neg_one_smul, sub_eq_add_neg]

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_finset_sup_schwartzSeminorm (j : ℕ) (s : Finset (ℕ × ℕ)) :
    Continuous (⇑(s.sup (schwartzSeminormFamily ℝ (Fin j → Fin 4 → ℝ) ℂ))) := by
  have h_with : WithSeminorms (schwartzSeminormFamily ℝ (Fin j → Fin 4 → ℝ) ℂ) :=
    schwartz_withSeminorms ℝ _ _
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Seminorm.bot_eq_zero]
    exact continuous_const
  | @insert a s' _ ih =>
    rw [Finset.sup_insert]
    exact (h_with.continuous_seminorm a).max ih

lemma cauchySeq_wightmanBasis_compactCutoff
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (j : ℕ) (α : Fin j → ι)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) :
    CauchySeq (fun m : ℕ => wightmanBasis WData ⟨j, (α, compactCutoff j f m)⟩) := by
  obtain ⟨s, K, hK_pos, h_bd⟩ := exists_wightmanBasis_seminorm_bound WData j α
  let p := s.sup (schwartzSeminormFamily ℝ (Fin j → Fin 4 → ℝ) ℂ)
  have hp_cont : Continuous ⇑p := continuous_finset_sup_schwartzSeminorm j s
  have h_sub_tendsto : Tendsto (fun m : ℕ => schwartzCutoffSeq j f m - f) atTop (𝓝 0) := by
    have h1 := (schwartzCutoffSeq_tendsto j f).sub (tendsto_const_nhds (x := f))
    rwa [sub_self] at h1
  have hp_tendsto : Tendsto (fun m : ℕ => p (schwartzCutoffSeq j f m - f)) atTop (𝓝 0) := by
    have h1 := (hp_cont.tendsto 0).comp h_sub_tendsto
    rwa [map_zero] at h1
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hεK_pos : 0 < ε / (2 * K) := by positivity
  have h_ev := hp_tendsto.eventually (gt_mem_nhds hεK_pos)
  rw [Filter.eventually_atTop] at h_ev
  rcases h_ev with ⟨N, hN⟩
  refine ⟨N, fun m₁ hm₁ m₂ hm₂ => ?_⟩
  rw [dist_eq_norm, ← wightmanBasis_compactSchwartzSub]
  have h_val : (compactSchwartzSub j (compactCutoff j f m₁) (compactCutoff j f m₂)).val =
      (schwartzCutoffSeq j f m₁ - f) - (schwartzCutoffSeq j f m₂ - f) := by
    rw [compactSchwartzSub_val, compactCutoff_val, compactCutoff_val]
    abel
  calc ‖wightmanBasis WData ⟨j, (α, compactSchwartzSub j
          (compactCutoff j f m₁) (compactCutoff j f m₂))⟩‖
      ≤ K * p (compactSchwartzSub j (compactCutoff j f m₁) (compactCutoff j f m₂)).val :=
        h_bd _
    _ = K * p ((schwartzCutoffSeq j f m₁ - f) - (schwartzCutoffSeq j f m₂ - f)) := by
        rw [h_val]
    _ ≤ K * (p (schwartzCutoffSeq j f m₁ - f) + p (schwartzCutoffSeq j f m₂ - f)) :=
        mul_le_mul_of_nonneg_left (map_sub_le_add p _ _) hK_pos.le
    _ < K * (ε / (2 * K) + ε / (2 * K)) :=
        mul_lt_mul_of_pos_left (add_lt_add (hN m₁ hm₁) (hN m₂ hm₂)) hK_pos
    _ = ε := by field_simp; ring

noncomputable def wightmanSchwartzVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (j : ℕ) (α : Fin j → ι) :
    SchwartzMap (Fin j → Fin 4 → ℝ) ℂ →L[ℂ] WightmanHilbert WData := by
  let limFun : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ → WightmanHilbert WData :=
    fun f => (cauchySeq_tendsto_of_complete
      (cauchySeq_wightmanBasis_compactCutoff WData j α f)).choose
  have h_lim : ∀ f, Tendsto
      (fun m : ℕ => wightmanBasis WData ⟨j, (α, compactCutoff j f m)⟩)
      atTop (𝓝 (limFun f)) :=
    fun f => (cauchySeq_tendsto_of_complete
      (cauchySeq_wightmanBasis_compactCutoff WData j α f)).choose_spec
  let L : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ →ₗ[ℂ] WightmanHilbert WData :=
    { toFun := limFun
      map_add' := fun f₁ f₂ => by
        have h12 := (h_lim f₁).add (h_lim f₂)
        have h_add : Tendsto
            (fun m : ℕ => wightmanBasis WData ⟨j, (α, compactCutoff j (f₁ + f₂) m)⟩)
            atTop (𝓝 (limFun f₁ + limFun f₂)) := by
          refine h12.congr fun m => ?_
          rw [compactCutoff_add, wightmanBasis_compactSchwartzAdd]
        exact tendsto_nhds_unique (h_lim (f₁ + f₂)) h_add
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        have hc := (h_lim f).const_smul c
        have h_smul : Tendsto
            (fun m : ℕ => wightmanBasis WData ⟨j, (α, compactCutoff j (c • f) m)⟩)
            atTop (𝓝 (c • limFun f)) := by
          refine hc.congr fun m => ?_
          rw [compactCutoff_smul, wightmanBasis_compactSchwartzSMul]
        exact tendsto_nhds_unique (h_lim (c • f)) h_smul }
  refine { L with cont := ?_ }
  obtain ⟨s, K, hK_pos, h_bd⟩ := exists_wightmanBasis_seminorm_bound WData j α
  let p := s.sup (schwartzSeminormFamily ℝ (Fin j → Fin 4 → ℝ) ℂ)
  have hp_cont : Continuous ⇑p := continuous_finset_sup_schwartzSeminorm j s
  have hL_bd : ∀ f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ, ‖L f‖ ≤ K * p f := by
    intro f
    have h_lhs : Tendsto
        (fun m : ℕ => ‖wightmanBasis WData ⟨j, (α, compactCutoff j f m)⟩‖)
        atTop (𝓝 ‖L f‖) := (h_lim f).norm
    have h_rhs : Tendsto
        (fun m : ℕ => K * p (schwartzCutoffSeq j f m))
        atTop (𝓝 (K * p f)) :=
      ((hp_cont.tendsto f).comp (schwartzCutoffSeq_tendsto j f)).const_mul K
    exact le_of_tendsto_of_tendsto h_lhs h_rhs
      (Filter.Eventually.of_forall fun m => h_bd (compactCutoff j f m))
  refine continuous_of_continuousAt_zero L ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h_zero_tend : Tendsto (fun f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ => K * p f)
      (𝓝 0) (𝓝 0) := by
    simpa [map_zero, mul_zero] using (hp_cont.tendsto 0).const_mul K
  exact squeeze_zero (fun _ => norm_nonneg _) hL_bd h_zero_tend

theorem tendsto_wightmanBasis_compactCutoff
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (j : ℕ) (α : Fin j → ι)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) :
    Tendsto (fun m : ℕ => wightmanBasis WData ⟨j, (α, compactCutoff j f m)⟩)
      atTop (𝓝 (wightmanSchwartzVec WData j α f)) :=
  (cauchySeq_tendsto_of_complete
    (cauchySeq_wightmanBasis_compactCutoff WData j α f)).choose_spec

@[simp]
theorem wightmanSchwartzVec_compact
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (j : ℕ) (α : Fin j → ι)
    (f_c : CompactSchwartz j) :
    wightmanSchwartzVec WData j α f_c.val = wightmanBasis WData ⟨j, (α, f_c)⟩ := by
  rcases Metric.isBounded_iff_subset_ball (0 : Fin j → Fin 4 → ℝ) |>.mp
      f_c.property.isCompact.isBounded with ⟨R_b, hR_sub⟩
  obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt (max R_b 0)
  have h_ev : ∀ᶠ m : ℕ in atTop, compactCutoff j f_c.val m = f_c := by
    filter_upwards [Filter.eventually_ge_atTop M_nat] with m hm
    apply Subtype.ext
    ext x
    rw [compactCutoff_val, schwartzCutoffSeq_apply]
    by_cases hx : x ∈ tsupport (f_c.val : (Fin j → Fin 4 → ℝ) → ℂ)
    · have hx_ball : x ∈ Metric.ball (0 : Fin j → Fin 4 → ℝ) R_b := hR_sub hx
      rw [Metric.mem_ball, dist_zero_right] at hx_ball
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hx_lt : ‖x‖ < (m : ℝ) + 1 := by
        have h1 : R_b ≤ max R_b 0 := le_max_left _ _
        have h2 : (M_nat : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      have hy_ball : (((m : ℝ) + 1)⁻¹) • x ∈ Metric.ball (0 : Fin j → Fin 4 → ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hm_pos), inv_mul_lt_iff₀ hm_pos, mul_one]
        exact hx_lt
      have h_one : vladimirov_cutoff_bump_schwartz j ((((m : ℝ) + 1)⁻¹) • x) = 1 := by
        change ((vladimirovCutoffBump j 1 Real.zero_lt_one
          ((((m : ℝ) + 1)⁻¹) • x) : ℝ) : ℂ) = 1
        rw [vladimirov_cutoff_bump_one_of_mem_ball_gen j 1 le_rfl _ hy_ball]
        simp
      rw [h_one, one_mul]
    · have hfx : f_c.val x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hfx, mul_zero]
  have h_const : Tendsto
      (fun m : ℕ => wightmanBasis WData ⟨j, (α, compactCutoff j f_c.val m)⟩)
      atTop (𝓝 (wightmanBasis WData ⟨j, (α, f_c)⟩)) :=
    tendsto_const_nhds.congr' (h_ev.mono fun m hm => by dsimp only; rw [hm])
  exact tendsto_nhds_unique (tendsto_wightmanBasis_compactCutoff WData j α f_c.val) h_const

theorem inner_wightmanSchwartzVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    ⟪wightmanSchwartzVec WData j α f, wightmanSchwartzVec WData k α' g⟫_ℂ =
      ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          WData.W (j + k) (Fin.append (β ∘ Fin.rev) α') (borchersConcatSchwartz j k f g) := by
  have h_lhs : Tendsto
      (fun m : ℕ => ⟪wightmanBasis WData ⟨j, (α, compactCutoff j f m)⟩,
        wightmanBasis WData ⟨k, (α', compactCutoff k g m)⟩⟫_ℂ)
      atTop (𝓝 ⟪wightmanSchwartzVec WData j α f, wightmanSchwartzVec WData k α' g⟫_ℂ) :=
    Filter.Tendsto.inner
      (tendsto_wightmanBasis_compactCutoff WData j α f)
      (tendsto_wightmanBasis_compactCutoff WData k α' g)
  have h_cat := tendsto_wightmanConcatSchwartz_compactCutoff j k f g
    (borchersConcatSchwartz j k f g) (borchersConcatSchwartz_apply j k f g)
  have h_rhs : Tendsto
      (fun m : ℕ => ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          WData.W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k (compactCutoff j f m) (compactCutoff k g m)))
      atTop (𝓝 (∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          WData.W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (borchersConcatSchwartz j k f g))) := by
    refine tendsto_finsetSum Finset.univ fun β _ => ?_
    exact (((WData.W (j + k) (Fin.append (β ∘ Fin.rev) α')).continuous.tendsto _).comp
      h_cat).const_mul _
  have h_eq : (fun m : ℕ => ⟪wightmanBasis WData ⟨j, (α, compactCutoff j f m)⟩,
        wightmanBasis WData ⟨k, (α', compactCutoff k g m)⟩⟫_ℂ) =
      (fun m : ℕ => ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          WData.W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k (compactCutoff j f m) (compactCutoff k g m))) := by
    ext m
    rw [inner_wightmanBasis, wightmanKernel_mk]
  rw [h_eq] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

theorem wightmanTranslate_wightmanSchwartzVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (a : Fin 4 → ℝ) (j : ℕ) (α : Fin j → ι)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) :
    wightmanTranslate WData htrans a (wightmanSchwartzVec WData j α f) =
      wightmanSchwartzVec WData j α (schwartzDiagTranslateN j a f) := by
  have h_lhs : Tendsto
      (fun m : ℕ => wightmanTranslate WData htrans a
        (wightmanBasis WData ⟨j, (α, compactCutoff j f m)⟩))
      atTop (𝓝 (wightmanTranslate WData htrans a (wightmanSchwartzVec WData j α f))) :=
    ((wightmanTranslate WData htrans a).continuous.tendsto _).comp
      (tendsto_wightmanBasis_compactCutoff WData j α f)
  have h_rhs : Tendsto
      (fun m : ℕ => wightmanSchwartzVec WData j α
        (schwartzDiagTranslateN j a (schwartzCutoffSeq j f m)))
      atTop (𝓝 (wightmanSchwartzVec WData j α (schwartzDiagTranslateN j a f))) :=
    ((wightmanSchwartzVec WData j α).continuous.tendsto _).comp
      (((schwartzDiagTranslateN j a).continuous.tendsto _).comp
        (schwartzCutoffSeq_tendsto j f))
  have h_eq : (fun m : ℕ => wightmanTranslate WData htrans a
        (wightmanBasis WData ⟨j, (α, compactCutoff j f m)⟩)) =
      (fun m : ℕ => wightmanSchwartzVec WData j α
        (schwartzDiagTranslateN j a (schwartzCutoffSeq j f m))) := by
    ext m
    rw [wightmanTranslate_wightmanBasis]
    dsimp [wightmanConfigTranslate]
    rw [← wightmanSchwartzVec_compact WData j α
      (compactSchwartzTranslate j a (compactCutoff j f m))]
    rfl
  rw [h_eq] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

omit [Fintype ι] [DecidableEq ι] in
def posTubeExtendLM (k : ℕ) :
    (Fin k → Fin 4 → ℂ) →ₗ[ℂ] (Fin (k + 1) → Fin 4 → ℂ) where
  toFun z := Fin.cons 0 z
  map_add' z₁ z₂ := by
    ext i μ
    refine Fin.cases ?_ ?_ i
    · simp
    · intro u
      simp
  map_smul' c z := by
    ext i μ
    refine Fin.cases ?_ ?_ i
    · simp
    · intro u
      simp

omit [Fintype ι] [DecidableEq ι] in
noncomputable def posTubeExtendCLM (k : ℕ) :
    (Fin k → Fin 4 → ℂ) →L[ℂ] (Fin (k + 1) → Fin 4 → ℂ) :=
  (posTubeExtendLM k).mkContinuous 1 fun z => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => ?_
    refine Fin.cases ?_ ?_ i
    · change ‖(0 : Fin 4 → ℂ)‖ ≤ ‖z‖
      rw [norm_zero]
      exact norm_nonneg z
    · intro u
      exact norm_le_pi_norm z u

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma posTubeExtendCLM_zero (k : ℕ) (z : Fin k → Fin 4 → ℂ) :
    posTubeExtendCLM k z 0 = 0 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma posTubeExtendCLM_succ (k : ℕ) (z : Fin k → Fin 4 → ℂ) (u : Fin k) :
    posTubeExtendCLM k z (Fin.succ u) = z u := rfl

omit [Fintype ι] [DecidableEq ι] in
def posTubeN (k : ℕ) : Set (Fin k → Fin 4 → ℂ) :=
  { z | posTubeExtendCLM k z ∈ forward_tube_n (k + 1) }

omit [Fintype ι] [DecidableEq ι] in
lemma isOpen_posTubeN (k : ℕ) : IsOpen (posTubeN k) :=
  (forward_tube_n_isOpen (k + 1)).preimage (posTubeExtendCLM k).continuous

omit [Fintype ι] [DecidableEq ι] in
lemma wickEmbedN_mem_posTubeN {k : ℕ} {y : Fin k → Fin 4 → ℝ}
    (hy : y ∈ posOrderedEuclidN k) :
    wickEmbedN k y ∈ posTubeN k := by
  change posTubeExtendCLM k (wickEmbedN k y) ∈ forward_tube_n (k + 1)
  let y_ext : Fin (k + 1) → Fin 4 → ℝ := Fin.cons 0 y
  have h_eq : posTubeExtendCLM k (wickEmbedN k y) = wickEmbedN (k + 1) y_ext := by
    ext i μ
    refine Fin.cases ?_ ?_ i
    · simp [wickEmbedN, wickEmbed, y_ext]
    · intro u
      rfl
  rw [h_eq]
  refine wickEmbedN_mem_forward_tube_n (k + 1) (fun i hi => ?_)
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    have hk0 : 0 < k := by omega
    have hi1_eq : (⟨i.val + 1, hi⟩ : Fin (k + 1)) = Fin.succ ⟨0, hk0⟩ := by
      ext
      dsimp
      omega
    have h_lhs : y_ext i 0 = 0 := congrArg (fun idx => y_ext idx 0) hi_eq
    have h_rhs : y_ext ⟨i.val + 1, hi⟩ 0 = y ⟨0, hk0⟩ 0 :=
      congrArg (fun idx => y_ext idx 0) hi1_eq
    rw [h_lhs, h_rhs]
    exact hy.1 ⟨0, hk0⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hm1 : m + 1 < k := by omega
    have hm0 : m < k := by omega
    have hi_eq : i = Fin.succ ⟨m, hm0⟩ := Fin.ext hm
    have hi1_eq : (⟨i.val + 1, hi⟩ : Fin (k + 1)) = Fin.succ ⟨m + 1, hm1⟩ := by
      ext
      dsimp
      omega
    have h_lhs : y_ext i 0 = y ⟨m, hm0⟩ 0 := congrArg (fun idx => y_ext idx 0) hi_eq
    have h_rhs : y_ext ⟨i.val + 1, hi⟩ 0 = y ⟨m + 1, hm1⟩ 0 :=
      congrArg (fun idx => y_ext idx 0) hi1_eq
    rw [h_lhs, h_rhs]
    have hm_fin : (⟨m, hm0⟩ : Fin k).val + 1 < k := hm1
    exact hy.2 ⟨m, hm0⟩ hm_fin

omit [Fintype ι] [DecidableEq ι] in
def embedZeroSumMomentumLM (k : ℕ) :
    (Fin k → Fin 4 → ℝ) →ₗ[ℝ] (Fin (k + 1) → Fin 4 → ℝ) where
  toFun q := Fin.cons (-∑ u : Fin k, q u) q
  map_add' q₁ q₂ := by
    ext i μ
    refine Fin.cases ?_ ?_ i
    · simp [Finset.sum_add_distrib]
      ring
    · intro u
      simp
  map_smul' c q := by
    ext i μ
    refine Fin.cases ?_ ?_ i
    · simp [Finset.mul_sum]
    · intro u
      simp

omit [Fintype ι] [DecidableEq ι] in
noncomputable def embedZeroSumMomentumCLM (k : ℕ) :
    (Fin k → Fin 4 → ℝ) →L[ℝ] (Fin (k + 1) → Fin 4 → ℝ) :=
  (embedZeroSumMomentumLM k).mkContinuous ((k : ℝ) + 1) fun q => by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hk_nn (norm_nonneg q))).mpr fun i => ?_
    refine Fin.cases ?_ ?_ i
    · change ‖-∑ u : Fin k, q u‖ ≤ ((k : ℝ) + 1) * ‖q‖
      rw [norm_neg]
      calc ‖∑ u : Fin k, q u‖
          ≤ ∑ u : Fin k, ‖q u‖ := norm_sum_le _ _
        _ ≤ ∑ _u : Fin k, ‖q‖ := Finset.sum_le_sum fun u _ => norm_le_pi_norm q u
        _ = (k : ℝ) * ‖q‖ := by simp
        _ ≤ ((k : ℝ) + 1) * ‖q‖ := by nlinarith [norm_nonneg q]
    · intro u
      calc ‖q u‖ ≤ ‖q‖ := norm_le_pi_norm q u
        _ ≤ ((k : ℝ) + 1) * ‖q‖ := by nlinarith [norm_nonneg q]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma embedZeroSumMomentumCLM_zero (k : ℕ) (q : Fin k → Fin 4 → ℝ) :
    embedZeroSumMomentumCLM k q 0 = -∑ u : Fin k, q u := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma embedZeroSumMomentumCLM_succ (k : ℕ) (q : Fin k → Fin 4 → ℝ) (u : Fin k) :
    embedZeroSumMomentumCLM k q (Fin.succ u) = q u := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma antilipschitzWith_embedZeroSumMomentum (k : ℕ) :
    AntilipschitzWith 1 (embedZeroSumMomentumCLM k) := by
  refine AntilipschitzWith.of_le_mul_dist fun q₁ q₂ => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun u => ?_
  simpa using norm_le_pi_norm (embedZeroSumMomentumCLM k (q₁ - q₂)) (Fin.succ u)

omit [Fintype ι] [DecidableEq ι] in
noncomputable def pullbackTailSchwartzCLM (k : ℕ) :
    SchwartzMap (Fin (k + 1) → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin k → Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (embedZeroSumMomentumCLM k).hasTemperateGrowth
    (antilipschitzWith_embedZeroSumMomentum k)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma pullbackTailSchwartzCLM_apply (k : ℕ)
    (ψ : SchwartzMap (Fin (k + 1) → Fin 4 → ℝ) ℂ) (q : Fin k → Fin 4 → ℝ) :
    pullbackTailSchwartzCLM k ψ q = ψ (embedZeroSumMomentumCLM k q) := rfl

omit [Fintype ι] [DecidableEq ι] in
def tailOpenNhd (k : ℕ) : Set (Fin k → Fin 4 → ℝ) :=
  (embedZeroSumMomentumCLM k) ⁻¹' coneOpenNhd (k + 1)

omit [Fintype ι] [DecidableEq ι] in
lemma isOpen_tailOpenNhd (k : ℕ) : IsOpen (tailOpenNhd k) :=
  (isOpen_coneOpenNhd (k + 1)).preimage (embedZeroSumMomentumCLM k).continuous

omit [Fintype ι] [DecidableEq ι] in
lemma zero_mem_tailOpenNhd_zero (q : Fin 0 → Fin 4 → ℝ) :
    q ∈ tailOpenNhd 0 := by
  have h0 : embedZeroSumMomentumCLM 0 q ∈ spectralRegion 1 := by
    refine ⟨?_, fun m => ?_⟩
    · rw [Fin.sum_univ_one, embedZeroSumMomentumCLM_zero]
      simp
    · have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      rw [Finset.sum_filter, Fin.sum_univ_one]
      simp [zero_mem_closure_forward_light_cone]
  exact spectralRegion_subset_coneOpenNhd 1 h0

omit [Fintype ι] [DecidableEq ι] in
lemma left_castAdd_sum_mem_closure_of_spectralRegion (j k : ℕ)
    {p : Fin (j + k) → Fin 4 → ℝ} (hp : p ∈ spectralRegion (j + k)) :
    (∑ s : Fin j, p (Fin.castAdd k s)) ∈ closure forward_light_cone := by
  by_cases hj : j = 0
  · subst hj
    simpa using zero_mem_closure_forward_light_cone
  · let m₀ : Fin (j + k) := ⟨j - 1, by omega⟩
    have h_eq : (∑ s : Fin j, p (Fin.castAdd k s)) = partial_sum_p (j + k) p m₀ := by
      dsimp [partial_sum_p]
      rw [Finset.sum_filter, Fin.sum_univ_add]
      have h1 : (∑ s : Fin j, if Fin.castAdd k s ≤ m₀ then p (Fin.castAdd k s) else 0) =
          ∑ s : Fin j, p (Fin.castAdd k s) := by
        refine Finset.sum_congr rfl fun s _ => ite_eq_left ?_
        rw [Fin.le_iff_val_le_val]
        dsimp [m₀]
        omega
      have h2 : (∑ u : Fin k, if Fin.natAdd j u ≤ m₀ then p (Fin.natAdd j u) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ite_eq_right ?_
        rw [Fin.le_iff_val_le_val]
        dsimp [m₀]
        omega
      rw [h1, h2, add_zero]
    rw [h_eq]
    exact hp.2 m₀

omit [Fintype ι] [DecidableEq ι] in
lemma embedZeroSumMomentum_right_mem_spectralRegion (j k : ℕ)
    {p : Fin (j + k) → Fin 4 → ℝ} (hp : p ∈ spectralRegion (j + k)) :
    embedZeroSumMomentumCLM k (fun u => p (Fin.natAdd j u)) ∈ spectralRegion (k + 1) := by
  let q_R : Fin k → Fin 4 → ℝ := fun u => p (Fin.natAdd j u)
  have h_sum_zero : -∑ u : Fin k, q_R u = ∑ s : Fin j, p (Fin.castAdd k s) := by
    have h_tot := hp.1
    rw [Fin.sum_univ_add] at h_tot
    ext μ
    have hμ := congr_fun h_tot μ
    simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.neg_apply, q_R] at hμ ⊢
    linarith
  refine ⟨?_, fun m => ?_⟩
  · rw [Fin.sum_univ_succ, embedZeroSumMomentumCLM_zero]
    simp
  · rw [Finset.sum_filter, Fin.sum_univ_succ, embedZeroSumMomentumCLM_zero]
    refine Fin.cases ?_ ?_ m
    · simp only [le_rfl, ↓reduceIte]
      have h2 : (∑ u : Fin k,
          if Fin.succ u ≤ (0 : Fin (k + 1)) then
            embedZeroSumMomentumCLM k q_R (Fin.succ u) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ite_eq_right ?_
        rw [Fin.le_iff_val_le_val]
        dsimp
        omega
      rw [h2, add_zero, h_sum_zero]
      exact left_castAdd_sum_mem_closure_of_spectralRegion j k hp
    · intro l
      simp only [Fin.zero_le, ↓reduceIte, Fin.succ_le_succ_iff, embedZeroSumMomentumCLM_succ]
      rw [h_sum_zero]
      let m_l : Fin (j + k) := Fin.natAdd j l
      have h_eq : (∑ s : Fin j, p (Fin.castAdd k s)) +
          (∑ u : Fin k, if u ≤ l then q_R u else 0) = partial_sum_p (j + k) p m_l := by
        dsimp [partial_sum_p]
        rw [Finset.sum_filter, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun s _ => (ite_eq_left ?_).symm
          rw [Fin.le_iff_val_le_val]
          dsimp [m_l]
          omega
        · refine Finset.sum_congr rfl fun u _ => ?_
          have h_iff : u ≤ l ↔ Fin.natAdd j u ≤ m_l := by
            rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
            dsimp [m_l]
            omega
          by_cases hul : u ≤ l
          · rw [ite_eq_left hul, ite_eq_left (h_iff.mp hul)]
          · rw [ite_eq_right hul, ite_eq_right (mt h_iff.mpr hul)]
      rw [h_eq]
      exact hp.2 m_l

omit [Fintype ι] [DecidableEq ι] in
lemma embedZeroSumMomentum_left_mem_spectralRegion (j k : ℕ)
    {p : Fin (j + k) → Fin 4 → ℝ} (hp : p ∈ spectralRegion (j + k)) :
    embedZeroSumMomentumCLM j (fun i => -p (Fin.castAdd k (Fin.rev i))) ∈
      spectralRegion (j + 1) := by
  let q_L : Fin j → Fin 4 → ℝ := fun i => -p (Fin.castAdd k (Fin.rev i))
  have h_sum_zero : -∑ i : Fin j, q_L i = ∑ s : Fin j, p (Fin.castAdd k s) := by
    dsimp [q_L]
    rw [Finset.sum_neg_distrib, neg_neg]
    exact Equiv.sum_comp Fin.revPerm (fun s : Fin j => p (Fin.castAdd k s))
  refine ⟨?_, fun m => ?_⟩
  · rw [Fin.sum_univ_succ, embedZeroSumMomentumCLM_zero]
    simp
  · rw [Finset.sum_filter, Fin.sum_univ_succ, embedZeroSumMomentumCLM_zero]
    refine Fin.cases ?_ ?_ m
    · simp only [le_rfl, ↓reduceIte]
      have h2 : (∑ i : Fin j,
          if Fin.succ i ≤ (0 : Fin (j + 1)) then
            embedZeroSumMomentumCLM j q_L (Fin.succ i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
        rw [Fin.le_iff_val_le_val]
        dsimp
        omega
      rw [h2, add_zero, h_sum_zero]
      exact left_castAdd_sum_mem_closure_of_spectralRegion j k hp
    · intro l
      simp only [Fin.zero_le, ↓reduceIte, Fin.succ_le_succ_iff, embedZeroSumMomentumCLM_succ]
      rw [h_sum_zero]
      have h_rev_sum : (∑ i : Fin j, if i ≤ l then q_L i else 0) =
          -∑ s : Fin j, if Fin.rev s ≤ l then p (Fin.castAdd k s) else 0 := by
        rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin j => if i ≤ l then q_L i else 0),
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        change (if Fin.rev s ≤ l then -p (Fin.castAdd k (Fin.rev (Fin.rev s))) else 0) = _
        rw [Fin.rev_rev]
        split_ifs <;> simp
      have h_comb : (∑ s : Fin j, p (Fin.castAdd k s)) +
          (∑ i : Fin j, if i ≤ l then q_L i else 0) =
          ∑ s : Fin j, if ¬Fin.rev s ≤ l then p (Fin.castAdd k s) else 0 := by
        rw [h_rev_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : Fin.rev s ≤ l
        · simp [hs]
        · simp [hs]
      rw [h_comb]
      by_cases hlj : l.val + 1 = j
      · have h_zero : (∑ s : Fin j,
            if ¬Fin.rev s ≤ l then p (Fin.castAdd k s) else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ite_eq_right ?_
          push Not
          rw [Fin.le_iff_val_le_val, Fin.val_rev]
          omega
        rw [h_zero]
        exact zero_mem_closure_forward_light_cone
      · let m'_l : Fin (j + k) := ⟨j - 2 - l.val, by omega⟩
        have h_eq : (∑ s : Fin j,
            if ¬Fin.rev s ≤ l then p (Fin.castAdd k s) else 0) =
            partial_sum_p (j + k) p m'_l := by
          dsimp [partial_sum_p]
          rw [Finset.sum_filter, Fin.sum_univ_add]
          have h2 : (∑ u : Fin k,
              if Fin.natAdd j u ≤ m'_l then p (Fin.natAdd j u) else 0) = 0 := by
            refine Finset.sum_eq_zero fun u _ => ite_eq_right ?_
            rw [Fin.le_iff_val_le_val]
            dsimp [m'_l]
            omega
          rw [h2, add_zero]
          refine Finset.sum_congr rfl fun s _ => ?_
          have h_iff : ¬Fin.rev s ≤ l ↔ Fin.castAdd k s ≤ m'_l := by
            rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, Fin.val_rev]
            dsimp [m'_l]
            omega
          by_cases hs : ¬Fin.rev s ≤ l
          · rw [ite_eq_left hs, ite_eq_left (h_iff.mp hs)]
          · rw [ite_eq_right hs, ite_eq_right (mt h_iff.mpr hs)]
        rw [h_eq]
        exact hp.2 m'_l

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_kernel_embedZeroSumMomentum (k : ℕ)
    (w : Fin (k + 1) → Fin 4 → ℂ) (q : Fin k → Fin 4 → ℝ) :
    vladimirov_kernel (k + 1) w (embedZeroSumMomentumCLM k q) =
      vladimirov_kernel k (fun u => w (Fin.succ u) - w 0) q := by
  unfold vladimirov_kernel
  congr 1
  congr 1
  rw [Fin.sum_univ_succ, embedZeroSumMomentumCLM_zero]
  simp only [embedZeroSumMomentumCLM_succ]
  have h0 : minkowskiInnerC (fun μ => ((-∑ u : Fin k, q u) μ : ℂ)) (w 0) =
      -∑ u : Fin k, minkowskiInnerC (fun μ => (q u μ : ℂ)) (w 0) := by
    unfold minkowskiInnerC
    have hμ : ∀ μ : Fin 4, ((-∑ u : Fin k, q u) μ : ℂ) * w 0 μ =
        ∑ u : Fin k, -((q u μ : ℂ) * w 0 μ) := fun μ => by
      rw [Pi.neg_apply, Finset.sum_apply, Complex.ofReal_neg, Complex.ofReal_sum,
        neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [hμ 0, hμ 1, hμ 2, hμ 3, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [h0, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [minkowskiInnerC, Pi.sub_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_kernel_posTubeExtend_embedZeroSumMomentum (k : ℕ)
    (z : Fin k → Fin 4 → ℂ) (q : Fin k → Fin 4 → ℝ) :
    vladimirov_kernel (k + 1) (posTubeExtendCLM k z) (embedZeroSumMomentumCLM k q) =
      vladimirov_kernel k z q := by
  rw [vladimirov_kernel_embedZeroSumMomentum]
  have h_sub : (fun u : Fin k => posTubeExtendCLM k z (Fin.succ u) - posTubeExtendCLM k z 0) =
      z := by
    ext u μ
    simp
  rw [h_sub]

omit [Fintype ι] [DecidableEq ι] in
def sumTailLM (k : ℕ) :
    (Fin (k + 1) → Fin 4 → ℝ) →ₗ[ℝ] (Fin (1 + k) → Fin 4 → ℝ) where
  toFun p := Fin.append (fun _ : Fin 1 => ∑ m : Fin (k + 1), p m)
    (fun u : Fin k => p (Fin.succ u))
  map_add' p₁ p₂ := by
    ext i μ
    refine Fin.addCases (fun i₀ => ?_) (fun u => ?_) i
    · simp [Fin.append_left, Finset.sum_add_distrib]
    · simp [Fin.append_right]
  map_smul' c p := by
    ext i μ
    refine Fin.addCases (fun i₀ => ?_) (fun u => ?_) i
    · simp [Fin.append_left, Finset.mul_sum]
    · simp [Fin.append_right]

omit [Fintype ι] [DecidableEq ι] in
noncomputable def sumTailCLM (k : ℕ) :
    (Fin (k + 1) → Fin 4 → ℝ) →L[ℝ] (Fin (1 + k) → Fin 4 → ℝ) :=
  (sumTailLM k).mkContinuous ((k : ℝ) + 1) fun p => by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hk_nn (norm_nonneg p))).mpr fun i => ?_
    refine Fin.addCases (fun i₀ => ?_) (fun u => ?_) i
    · change ‖Fin.append (fun _ : Fin 1 => ∑ m : Fin (k + 1), p m)
          (fun u : Fin k => p (Fin.succ u)) (Fin.castAdd k i₀)‖ ≤ _
      rw [Fin.append_left]
      calc ‖∑ m : Fin (k + 1), p m‖
          ≤ ∑ m : Fin (k + 1), ‖p m‖ := norm_sum_le _ _
        _ ≤ ∑ _m : Fin (k + 1), ‖p‖ := Finset.sum_le_sum fun m _ => norm_le_pi_norm p m
        _ = ((k : ℝ) + 1) * ‖p‖ := by
          simp [Nat.cast_add]
    · change ‖Fin.append (fun _ : Fin 1 => ∑ m : Fin (k + 1), p m)
          (fun u : Fin k => p (Fin.succ u)) (Fin.natAdd 1 u)‖ ≤ _
      rw [Fin.append_right]
      calc ‖p (Fin.succ u)‖ ≤ ‖p‖ := norm_le_pi_norm p (Fin.succ u)
        _ ≤ ((k : ℝ) + 1) * ‖p‖ := by nlinarith [norm_nonneg p]

omit [Fintype ι] [DecidableEq ι] in
lemma antilipschitzWith_sumTail (k : ℕ) :
    AntilipschitzWith ((k : NNReal) + 1) (sumTailCLM k) := by
  refine AntilipschitzWith.of_le_mul_dist fun p₁ p₂ => ?_
  rw [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, dist_eq_norm, dist_eq_norm, ← map_sub]
  let d := p₁ - p₂
  let r := sumTailCLM k d
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hk_nn (norm_nonneg r))).mpr fun m => ?_
  refine Fin.cases ?_ ?_ m
  · have h_tot : ∑ i : Fin (k + 1), d i = r (Fin.castAdd k 0) := by
      change ∑ i : Fin (k + 1), d i =
        Fin.append (fun _ : Fin 1 => ∑ i : Fin (k + 1), d i)
          (fun u : Fin k => d (Fin.succ u)) (Fin.castAdd k 0)
      rw [Fin.append_left]
    have h_succ : ∀ u : Fin k, d (Fin.succ u) = r (Fin.natAdd 1 u) := fun u => by
      change d (Fin.succ u) =
        Fin.append (fun _ : Fin 1 => ∑ i : Fin (k + 1), d i)
          (fun u' : Fin k => d (Fin.succ u')) (Fin.natAdd 1 u)
      rw [Fin.append_right]
    have hd0 : d 0 = r (Fin.castAdd k 0) - ∑ u : Fin k, r (Fin.natAdd 1 u) := by
      have h_split := Fin.sum_univ_succ d
      rw [h_tot] at h_split
      have h_sum_r : (∑ u : Fin k, d (Fin.succ u)) = ∑ u : Fin k, r (Fin.natAdd 1 u) :=
        Finset.sum_congr rfl fun u _ => h_succ u
      rw [h_sum_r] at h_split
      exact eq_sub_of_add_eq h_split.symm
    change ‖d 0‖ ≤ ((k : ℝ) + 1) * ‖r‖
    rw [hd0]
    calc ‖r (Fin.castAdd k 0) - ∑ u : Fin k, r (Fin.natAdd 1 u)‖
        ≤ ‖r (Fin.castAdd k 0)‖ + ‖∑ u : Fin k, r (Fin.natAdd 1 u)‖ := norm_sub_le _ _
      _ ≤ ‖r‖ + ∑ u : Fin k, ‖r (Fin.natAdd 1 u)‖ :=
        add_le_add (norm_le_pi_norm r _) (norm_sum_le _ _)
      _ ≤ ‖r‖ + ∑ _u : Fin k, ‖r‖ :=
        add_le_add le_rfl (Finset.sum_le_sum fun u _ => norm_le_pi_norm r _)
      _ = ((k : ℝ) + 1) * ‖r‖ := by
        simp
        ring
  · intro u
    have h_succ : d (Fin.succ u) = r (Fin.natAdd 1 u) := by
      change d (Fin.succ u) =
        Fin.append (fun _ : Fin 1 => ∑ i : Fin (k + 1), d i)
          (fun u' : Fin k => d (Fin.succ u')) (Fin.natAdd 1 u)
      rw [Fin.append_right]
    change ‖d (Fin.succ u)‖ ≤ ((k : ℝ) + 1) * ‖r‖
    rw [h_succ]
    calc ‖r (Fin.natAdd 1 u)‖ ≤ ‖r‖ := norm_le_pi_norm r _
      _ ≤ ((k : ℝ) + 1) * ‖r‖ := by nlinarith [norm_nonneg r]

omit [Fintype ι] [DecidableEq ι] in
lemma exists_zeroSumLift_schwartz (k : ℕ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    ∃ f_lift : SchwartzMap (Fin (k + 1) → Fin 4 → ℝ) ℂ,
      ∀ q : Fin k → Fin 4 → ℝ,
        minkowskiFourier f_lift (embedZeroSumMomentumCLM k q) = minkowskiFourier g q := by
  let ψ_prod : SchwartzMap (Fin (1 + k) → Fin 4 → ℝ) ℂ :=
    schwartzProdSplit 1 k (vladimirov_cutoff_bump_schwartz 1) (minkowskiFourierCLM k g)
  let ψ_mom : SchwartzMap (Fin (k + 1) → Fin 4 → ℝ) ℂ :=
    SchwartzMap.compCLMOfAntilipschitz ℂ
      (sumTailCLM k).hasTemperateGrowth (antilipschitzWith_sumTail k) ψ_prod
  refine ⟨invMinkowskiFourierCLM (k + 1) ψ_mom, fun q => ?_⟩
  rw [minkowskiFourier_invMinkowskiFourierCLM_all]
  change ψ_prod (sumTailCLM k (embedZeroSumMomentumCLM k q)) = minkowskiFourier g q
  rw [schwartzProdSplit_apply]
  have h_sum0 : ∑ m : Fin (k + 1), embedZeroSumMomentumCLM k q m = 0 := by
    rw [Fin.sum_univ_succ, embedZeroSumMomentumCLM_zero]
    simp
  have h_left : (fun i : Fin 1 =>
      sumTailCLM k (embedZeroSumMomentumCLM k q) (Fin.castAdd k (Fin.rev i))) = 0 := by
    ext i μ
    change Fin.append (fun _ : Fin 1 => ∑ m : Fin (k + 1), embedZeroSumMomentumCLM k q m)
      (fun u : Fin k => embedZeroSumMomentumCLM k q (Fin.succ u))
      (Fin.castAdd k (Fin.rev i)) μ = 0
    rw [Fin.append_left, h_sum0]
    rfl
  have h_right : (fun u : Fin k =>
      sumTailCLM k (embedZeroSumMomentumCLM k q) (Fin.natAdd 1 u)) = q := by
    ext u μ
    change Fin.append (fun _ : Fin 1 => ∑ m : Fin (k + 1), embedZeroSumMomentumCLM k q m)
      (fun u' : Fin k => embedZeroSumMomentumCLM k q (Fin.succ u'))
      (Fin.natAdd 1 u) μ = q u μ
    rw [Fin.append_right, embedZeroSumMomentumCLM_succ]
  rw [h_left, h_right]
  have h_bump : vladimirov_cutoff_bump_schwartz 1 0 = 1 := by
    change ((vladimirovCutoffBump 1 1 Real.zero_lt_one 0 : ℝ) : ℂ) = 1
    rw [vladimirov_cutoff_bump_one_of_mem_ball_gen 1 1 le_rfl 0
      (Metric.mem_ball_self Real.zero_lt_one)]
    simp
  rw [h_bump, one_mul, minkowskiFourierCLM_apply]

omit [Fintype ι] [DecidableEq ι] in
noncomputable def osToWightmanTest (k : ℕ) (z : Fin k → Fin 4 → ℂ)
    (hz : z ∈ posTubeN k) : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ :=
  if hk : 0 < k then
    invMinkowskiFourierCLM k
      (pullbackTailSchwartzCLM k
        (cone_psi_schwartz (k + 1) (by omega) (posTubeExtendCLM k z) hz))
  else
    momentumWavepacketSchwartz k 0

omit [Fintype ι] [DecidableEq ι] in
lemma minkowskiFourier_osToWightmanTest_on_tailOpenNhd (k : ℕ)
    (z : Fin k → Fin 4 → ℂ) (hz : z ∈ posTubeN k)
    {q : Fin k → Fin 4 → ℝ} (hq : q ∈ tailOpenNhd k) :
    minkowskiFourier (osToWightmanTest k z hz) q = vladimirov_kernel k z q := by
  unfold osToWightmanTest
  by_cases hk : 0 < k
  · rw [dite_eq_left hk, minkowskiFourier_invMinkowskiFourierCLM_all, pullbackTailSchwartzCLM_apply]
    change cone_psi (k + 1) (posTubeExtendCLM k z) (embedZeroSumMomentumCLM k q) = _
    dsimp [cone_psi]
    rw [coneSpectralCutoff_eq_one_of_mem_coneOpenNhd (k + 1) hq, Complex.ofReal_one, one_mul,
      vladimirov_kernel_posTubeExtend_embedZeroSumMomentum]
  · rw [dite_eq_right hk]
    have hk0 : k = 0 := by omega
    subst hk0
    have h_fourier : minkowskiFourier (momentumWavepacketSchwartz 0 0) q = 1 := by
      have h_eq : minkowskiFourier (momentumWavepacketSchwartz 0 0) q =
          ∫ x : Fin 0 → Fin 4 → ℝ, momentumWavepacketSchwartz 0 0 x := by
        unfold minkowskiFourier
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        simp
      rw [h_eq, integral_momentumWavepacketSchwartz_zero 0]
    have h_ker : vladimirov_kernel 0 z q = 1 := by
      unfold vladimirov_kernel
      simp
    rw [h_fourier, h_ker]

theorem wightman_borchersConcatSchwartz_osToWightmanTest_eq_schwinger
    (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι} (E : TubeExtension W)
    {𝒮 : SchwingerFamily ι}
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x)
    (j k : ℕ) (γ : Fin (j + k) → ι)
    {x : Fin j → Fin 4 → ℝ} (hx : x ∈ posOrderedEuclidN j)
    {y : Fin k → Fin 4 → ℝ} (hy : y ∈ posOrderedEuclidN k) :
    W (j + k) γ (borchersConcatSchwartz j k
      (osToWightmanTest j (wickEmbedN j x) (wickEmbedN_mem_posTubeN hx))
      (osToWightmanTest k (wickEmbedN k y) (wickEmbedN_mem_posTubeN hy))) =
    𝒮 (j + k) γ (osConcatPoint j k x y) := by
  let f_x := osToWightmanTest j (wickEmbedN j x) (wickEmbedN_mem_posTubeN hx)
  let g_y := osToWightmanTest k (wickEmbedN k y) (wickEmbedN_mem_posTubeN hy)
  let G_xy := borchersConcatSchwartz j k f_x g_y
  let z_xy := wickEmbedN (j + k) (osConcatPoint j k x y)
  have h_ord : osConcatPoint j k x y ∈ orderedEuclidN (j + k) :=
    osConcatPoint_mem_orderedEuclidN j k hx hy
  have hz_xy : z_xy ∈ forward_tube_n (j + k) := wickEmbedN_mem_forward_tube_n (j + k) h_ord
  have h_schw_eq : 𝒮 (j + k) γ (osConcatPoint j k x y) =
      cone_H W (j + k) γ z_xy := by
    rw [h_schw (j + k) γ (osConcatPoint j k x y) h_ord]
    exact tubeExtension_eq_of_wightman_eq E
      (coneVladimirovTubeExtension R W hspec hP) (j + k) γ hz_xy
  rw [h_schw_eq]
  let π_L : (Fin (j + k) → Fin 4 → ℝ) →L[ℝ] (Fin j → Fin 4 → ℝ) :=
    -(concatProjLeftCLM j k)
  let π_R : (Fin (j + k) → Fin 4 → ℝ) →L[ℝ] (Fin k → Fin 4 → ℝ) :=
    concatProjRightCLM j k
  have h_fourier_G : ∀ p : Fin (j + k) → Fin 4 → ℝ,
      π_L p ∈ tailOpenNhd j → π_R p ∈ tailOpenNhd k →
      minkowskiFourier G_xy p = vladimirov_kernel (j + k) z_xy p := by
    intro p hpL hpR
    rw [minkowskiFourier_borchersProduct_eq j k f_x g_y G_xy
      (borchersConcatSchwartz_apply j k f_x g_y) p]
    have hpL' : (fun i => -p (Fin.castAdd k (Fin.rev i))) ∈ tailOpenNhd j := hpL
    have hpR' : (fun i => p (Fin.natAdd j i)) ∈ tailOpenNhd k := hpR
    have hL := minkowskiFourier_osToWightmanTest_on_tailOpenNhd j (wickEmbedN j x)
      (wickEmbedN_mem_posTubeN hx) hpL'
    have hR := minkowskiFourier_osToWightmanTest_on_tailOpenNhd k (wickEmbedN k y)
      (wickEmbedN_mem_posTubeN hy) hpR'
    dsimp [f_x, g_y, z_xy]
    rw [hL, hR, vladimirov_kernel_wickEmbedN_eq_euclidLaplace,
      vladimirov_kernel_wickEmbedN_eq_euclidLaplace,
      ← Complex.star_def, ← vladimirov_kernel_osConcatPoint_eq]
  have h_spec_L : ∀ p ∈ spectralRegion (j + k), π_L p ∈ tailOpenNhd j := fun p hp =>
    spectralRegion_subset_coneOpenNhd (j + 1)
      (embedZeroSumMomentum_left_mem_spectralRegion j k hp)
  have h_spec_R : ∀ p ∈ spectralRegion (j + k), π_R p ∈ tailOpenNhd k := fun p hp =>
    spectralRegion_subset_coneOpenNhd (k + 1)
      (embedZeroSumMomentum_right_mem_spectralRegion j k hp)
  by_cases hn : j + k ≤ 1
  · dsimp [cone_H]
    rw [dite_eq_left hn]
    let U := Metric.ball (0 : Fin (j + k) → Fin 4 → ℝ) 1 ∩
      (π_L ⁻¹' tailOpenNhd j ∩ π_R ⁻¹' tailOpenNhd k)
    have hU_open : IsOpen U :=
      Metric.isOpen_ball.inter
        (((isOpen_tailOpenNhd j).preimage π_L.continuous).inter
          ((isOpen_tailOpenNhd k).preimage π_R.continuous))
    have hU_sub : spectralRegion (j + k) ⊆ U := by
      intro p hp
      refine ⟨?_, h_spec_L p hp, h_spec_R p hp⟩
      have hp0 : p = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with h0 | h1
        · ext i μ
          exact False.elim (Nat.not_lt_zero i.val (h0 ▸ i.isLt))
        · ext i μ
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          have h_single : ∑ t : Fin (j + k), p t = p ⟨0, by omega⟩ :=
            Finset.sum_eq_single ⟨0, by omega⟩
              (fun b _ hb => False.elim (hb (Fin.ext (by omega))))
              (fun h => False.elim (h (Finset.mem_univ _)))
          rw [hi0, ← h_single, hp.1]
          rfl
      rw [hp0]
      exact Metric.mem_ball_self Real.zero_lt_one
    refine W_eq_of_fourier_eq W hspec (j + k) γ G_xy
      (invMinkowskiFourierCLM (j + k)
        (vladimirov_psi_schwartz (j + k) 1 Real.zero_lt_one z_xy))
      U hU_open hU_sub fun p hp => ?_
    rw [h_fourier_G p hp.2.1 hp.2.2, minkowskiFourier_invMinkowskiFourierCLM_all]
    have hp_norm : ‖p‖ ≤ 1 := by
      have hb := hp.1
      rw [Metric.mem_ball, dist_zero_right] at hb
      exact hb.le
    exact (vladimirov_psi_schwartz_eval_of_norm_le Real.zero_lt_one z_xy hp_norm).symm
  · dsimp [cone_H]
    rw [dite_eq_right hn, cone_psi_schwartz_total_eq hn hz_xy]
    let U := coneOpenNhd (j + k) ∩ (π_L ⁻¹' tailOpenNhd j ∩ π_R ⁻¹' tailOpenNhd k)
    have hU_open : IsOpen U :=
      (isOpen_coneOpenNhd (j + k)).inter
        (((isOpen_tailOpenNhd j).preimage π_L.continuous).inter
          ((isOpen_tailOpenNhd k).preimage π_R.continuous))
    have hU_sub : spectralRegion (j + k) ⊆ U := fun p hp =>
      ⟨spectralRegion_subset_coneOpenNhd (j + k) hp, h_spec_L p hp, h_spec_R p hp⟩
    refine W_eq_of_fourier_eq W hspec (j + k) γ G_xy
      (invMinkowskiFourierCLM (j + k) (cone_psi_schwartz (j + k) hn z_xy hz_xy))
      U hU_open hU_sub fun p hp => ?_
    rw [h_fourier_G p hp.2.1 hp.2.2, minkowskiFourier_invMinkowskiFourierCLM_all]
    change _ = cone_psi (j + k) z_xy p
    dsimp [cone_psi]
    rw [coneSpectralCutoff_eq_one_of_mem_coneOpenNhd (j + k) hp.1, Complex.ofReal_one, one_mul]

theorem wightmanSchwartzVec_eq_of_fourier_eq_on_tailOpenNhd
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (hspec : SpectrumCondition WData.W)
    (k : ℕ) (α : Fin k → ι)
    (f₁ f₂ : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (h_eq : ∀ q ∈ tailOpenNhd k, minkowskiFourier f₁ q = minkowskiFourier f₂ q) :
    wightmanSchwartzVec WData k α f₁ = wightmanSchwartzVec WData k α f₂ := by
  rw [← sub_eq_zero, ← map_sub, ← inner_self_eq_zero (𝕜 := ℂ), inner_wightmanSchwartzVec]
  refine Finset.sum_eq_zero fun β _ => ?_
  let π_L : (Fin (k + k) → Fin 4 → ℝ) →L[ℝ] (Fin k → Fin 4 → ℝ) := -(concatProjLeftCLM k k)
  let U := π_L ⁻¹' tailOpenNhd k
  have hU_open : IsOpen U := (isOpen_tailOpenNhd k).preimage π_L.continuous
  have hU_sub : spectralRegion (k + k) ⊆ U := fun p hp =>
    spectralRegion_subset_coneOpenNhd (k + 1)
      (embedZeroSumMomentum_left_mem_spectralRegion k k hp)
  have hW0 : WData.W (k + k) (Fin.append (β ∘ Fin.rev) α)
      (borchersConcatSchwartz k k (f₁ - f₂) (f₁ - f₂)) = 0 := by
    refine hspec (k + k) (Fin.append (β ∘ Fin.rev) α) _ ⟨U, hU_open, hU_sub, fun p hp => ?_⟩
    rw [minkowskiFourier_borchersProduct_eq k k (f₁ - f₂) (f₁ - f₂) _
      (borchersConcatSchwartz_apply k k (f₁ - f₂) (f₁ - f₂)) p]
    have hq0 : minkowskiFourier (f₁ - f₂) (fun i => -p (Fin.castAdd k (Fin.rev i))) = 0 := by
      have h_sub_f : minkowskiFourier (f₁ - f₂) (fun i => -p (Fin.castAdd k (Fin.rev i))) =
          minkowskiFourier f₁ (fun i => -p (Fin.castAdd k (Fin.rev i))) -
            minkowskiFourier f₂ (fun i => -p (Fin.castAdd k (Fin.rev i))) := by
        rw [← minkowskiFourierCLM_apply, map_sub, _root_.sub_apply,
          minkowskiFourierCLM_apply, minkowskiFourierCLM_apply]
      rw [h_sub_f, sub_eq_zero]
      exact h_eq _ hp
    rw [hq0, star_zero, zero_mul]
  rw [hW0, mul_zero]

namespace ForwardConeOSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

noncomputable def osToWightmanVec
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (A : OSConfig ι) :
    P.WightmanHilbertSpace :=
  wightmanSchwartzVec P.toWightmanPositiveData A.1 A.2.1
    (osToWightmanTest A.1 (wickEmbedN A.1 A.2.2.val) (wickEmbedN_mem_posTubeN A.2.2.property))

@[simp]
lemma osToWightmanVec_osVacuumConfig
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    P.osToWightmanVec (osVacuumConfig ι) = P.wightmanVacuumVec := by
  dsimp [osToWightmanVec, osVacuumConfig, osToWightmanTest, wightmanVacuumVec]
  exact wightmanSchwartzVec_compact P.toWightmanPositiveData 0 Fin.elim0
    (momentumWavepacketCompactSchwartz 0 0)

theorem inner_osToWightmanVec
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (A B : OSConfig ι) :
    ⟪P.osToWightmanVec A, P.osToWightmanVec B⟫_ℂ = osKernel S 𝒮 A B := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  dsimp [osToWightmanVec, osKernel, osConcatIdx]
  rw [inner_wightmanSchwartzVec]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  exact wightman_borchersConcatSchwartz_osToWightmanTest_eq_schwinger
    R P.E P.spectrum P.poincare P.schwinger_eq j k (Fin.append (β ∘ Fin.rev) α') hx hy

theorem ortho_osToWightmanVec_eq_zero
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (χ : P.WightmanHilbertSpace)
    (h_orth : ∀ A : OSConfig ι, ⟪χ, P.osToWightmanVec A⟫_ℂ = 0) :
    χ = 0 := by
  refine eq_zero_of_inner_wightmanBasis_eq_zero P.toWightmanPositiveData fun cfg => ?_
  rw [inner_eq_zero_symm]
  rcases cfg with ⟨k, α, f_c⟩
  rw [← wightmanSchwartzVec_compact P.toWightmanPositiveData k α f_c]
  generalize f_c.val = g
  by_cases hk : 0 < k
  · have hn : ¬k + 1 ≤ 1 := by omega
    let L_vec : SchwartzMap (Fin (k + 1) → Fin 4 → ℝ) ℂ →L[ℂ] P.WightmanHilbertSpace :=
      (wightmanSchwartzVec P.toWightmanPositiveData k α).comp
        ((invMinkowskiFourierCLM k).comp (pullbackTailSchwartzCLM k))
    let T : SchwartzMap (Fin (k + 1) → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
      (innerSL ℂ χ).comp L_vec
    have hT_ana : AnalyticOn ℂ (fun w => T (cone_psi_schwartz_total (k + 1) hn w))
        (forward_tube_n (k + 1)) :=
      AnalyticOnNhd.analyticOn fun w hw => cone_psi_schwartz_analyticAt hn hw T
    have hT_euclid : ∀ x ∈ posOrderedEuclidN (k + 1),
        T (cone_psi_schwartz_total (k + 1) hn (wickEmbedN (k + 1) x)) = 0 := by
      intro x hx
      have hx_tube : wickEmbedN (k + 1) x ∈ forward_tube_n (k + 1) :=
        wickEmbedN_mem_forward_tube_n (k + 1) hx.2
      rw [cone_psi_schwartz_total_eq hn hx_tube]
      let y_diff : Fin k → Fin 4 → ℝ := fun u => x (Fin.succ u) - x 0
      have hy_diff : y_diff ∈ posOrderedEuclidN k := by
        refine ⟨fun u => ?_, fun u hu => ?_⟩
        · have hlt := orderedEuclidN_time_lt_of_lt hx.2 (Fin.succ_pos u)
          dsimp [y_diff]
          linarith
        · have hlt := hx.2 (Fin.succ u) (Nat.succ_lt_succ hu)
          have h_idx : (⟨(Fin.succ u).val + 1, Nat.succ_lt_succ hu⟩ : Fin (k + 1)) =
              Fin.succ ⟨u.val + 1, hu⟩ := Fin.ext rfl
          rw [h_idx] at hlt
          change x (Fin.succ u) 0 - x 0 0 < x (Fin.succ ⟨u.val + 1, hu⟩) 0 - x 0 0
          linarith
      have h_pull_eq : pullbackTailSchwartzCLM k
          (cone_psi_schwartz (k + 1) hn (wickEmbedN (k + 1) x) hx_tube) =
          pullbackTailSchwartzCLM k
            (cone_psi_schwartz (k + 1) hn (posTubeExtendCLM k (wickEmbedN k y_diff))
              (wickEmbedN_mem_posTubeN hy_diff)) := by
        ext q
        change cone_psi (k + 1) (wickEmbedN (k + 1) x) (embedZeroSumMomentumCLM k q) =
          cone_psi (k + 1) (posTubeExtendCLM k (wickEmbedN k y_diff))
            (embedZeroSumMomentumCLM k q)
        unfold cone_psi
        refine congrArg
          (((coneSpectralCutoff (k + 1) (embedZeroSumMomentumCLM k q) : ℝ) : ℂ) * ·) ?_
        rw [vladimirov_kernel_embedZeroSumMomentum,
          vladimirov_kernel_posTubeExtend_embedZeroSumMomentum]
        have h_sub_w : (fun u : Fin k =>
            wickEmbedN (k + 1) x (Fin.succ u) - wickEmbedN (k + 1) x 0) =
            wickEmbedN k y_diff := by
          ext u μ
          by_cases hμ : μ = 0
          · subst hμ
            simp [wickEmbedN, wickEmbed, y_diff]
            ring
          · simp [wickEmbedN, wickEmbed, y_diff, hμ]
        rw [h_sub_w]
      have h_vec_eq : L_vec (cone_psi_schwartz (k + 1) hn (wickEmbedN (k + 1) x) hx_tube) =
          P.osToWightmanVec ⟨k, (α, ⟨y_diff, hy_diff⟩)⟩ := by
        dsimp [L_vec, osToWightmanVec, osToWightmanTest]
        rw [dite_eq_left hk, h_pull_eq]
      change ⟪χ, L_vec (cone_psi_schwartz (k + 1) hn (wickEmbedN (k + 1) x) hx_tube)⟫_ℂ = 0
      rw [h_vec_eq]
      exact h_orth ⟨k, (α, ⟨y_diff, hy_diff⟩)⟩
    have hT_tube : ∀ w ∈ forward_tube_n (k + 1),
        T (cone_psi_schwartz_total (k + 1) hn w) = 0 :=
      analyticOn_forward_tube_eq_zero_of_posOrderedEuclidN_eq_zero (k + 1) hT_ana hT_euclid
    obtain ⟨f_lift, hf_lift⟩ := exists_zeroSumLift_schwartz k g
    have hv : unit_time_vector ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
    have h_conv_zero : ∀ (t : ℝ) (ht : 0 < t),
        T (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht) = 0 := by
      intro t ht
      rw [clm_conv_schwartz_eq_integral (k + 1) hn T f_lift unit_time_vector hv t ht]
      refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have hw_mem := tubeApproach_mem_forward_tube_n (k + 1) x unit_time_vector hv t ht
      have h0 := hT_tube _ hw_mem
      rw [cone_psi_schwartz_total_eq hn hw_mem] at h0
      rw [h0, mul_zero]
      rfl
    have h_tend : Tendsto (fun t : ℝ =>
        if ht : 0 < t then T (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht) else 0)
        (𝓝[>] 0) (𝓝 (T (cone_limit_schwartz (k + 1) f_lift))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨s, C_T, hCT_pos, hT_bound⟩ := schwartz_clm_bound (k + 1) T
      have h_each : ∀ km ∈ s, ∀ᶠ t : ℝ in 𝓝[>] 0,
          (if ht : 0 < t then
            (schwartzSeminormFamily ℝ (Fin (k + 1) → Fin 4 → ℝ) ℂ km)
              (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht -
                cone_limit_schwartz (k + 1) f_lift)
          else 0) < ε / C_T := fun km _ =>
        (conv_schwartz_tendsto_limit (k + 1) hn f_lift unit_time_vector hv km).eventually
          (Iio_mem_nhds (div_pos hε hCT_pos))
      filter_upwards [self_mem_nhdsWithin, (Filter.eventually_all_finset s).mpr h_each]
        with t ht h_km
      have ht_pos : 0 < t := ht
      rw [dite_eq_left ht_pos, dist_eq_norm, ← map_sub]
      have h_sup_lt : (s.sup (schwartzSeminormFamily ℝ (Fin (k + 1) → Fin 4 → ℝ) ℂ))
          (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht_pos -
            cone_limit_schwartz (k + 1) f_lift) < ε / C_T := by
        classical
        have h_sub : ∀ u : Finset (ℕ × ℕ), u ⊆ s →
            (u.sup (schwartzSeminormFamily ℝ (Fin (k + 1) → Fin 4 → ℝ) ℂ))
              (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht_pos -
                cone_limit_schwartz (k + 1) f_lift) < ε / C_T := by
          intro u
          induction u using Finset.induction_on with
          | empty =>
            intro _
            rw [Finset.sup_empty, Seminorm.bot_eq_zero, _root_.zero_apply]
            exact div_pos hε hCT_pos
          | @insert a u ha ih =>
            intro hu
            rw [Finset.sup_insert, Seminorm.sup_apply]
            have ha_lt := h_km a (hu (Finset.mem_insert_self a u))
            rw [dite_eq_left ht_pos] at ha_lt
            exact max_lt ha_lt (ih fun km hkm => hu (Finset.mem_insert_of_mem hkm))
        exact h_sub s fun _ h => h
      calc ‖T (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht_pos -
              cone_limit_schwartz (k + 1) f_lift)‖
          ≤ C_T * (s.sup (schwartzSeminormFamily ℝ (Fin (k + 1) → Fin 4 → ℝ) ℂ))
              (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht_pos -
                cone_limit_schwartz (k + 1) f_lift) := hT_bound _
        _ < C_T * (ε / C_T) := mul_lt_mul_of_pos_left h_sup_lt hCT_pos
        _ = ε := mul_div_cancel₀ ε hCT_pos.ne'
    have h_ev0 : (fun t : ℝ =>
        if ht : 0 < t then T (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht) else 0) =
        fun _ => (0 : ℂ) := by
      ext t
      split_ifs with ht
      · exact h_conv_zero t ht
      · rfl
    rw [h_ev0] at h_tend
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    have h_lim0 : T (cone_limit_schwartz (k + 1) f_lift) = 0 :=
      tendsto_nhds_unique h_tend tendsto_const_nhds
    let g_cut : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ :=
      invMinkowskiFourierCLM k
        (pullbackTailSchwartzCLM k (cone_limit_schwartz (k + 1) f_lift))
    have hg_eq_vec : wightmanSchwartzVec P.toWightmanPositiveData k α g_cut =
        wightmanSchwartzVec P.toWightmanPositiveData k α g := by
      refine wightmanSchwartzVec_eq_of_fourier_eq_on_tailOpenNhd P.toWightmanPositiveData
        P.spectrum k α g_cut g fun q hq => ?_
      dsimp [g_cut]
      rw [minkowskiFourier_invMinkowskiFourierCLM_all, pullbackTailSchwartzCLM_apply,
        cone_limit_schwartz_apply,
        coneSpectralCutoff_eq_one_of_mem_coneOpenNhd (k + 1) hq,
        Complex.ofReal_one, one_mul, hf_lift q]
    rw [← hg_eq_vec]
    exact h_lim0
  · have hk0 : k = 0 := by omega
    subst hk0
    have hc_ne : momentumWavepacketSchwartz 0 0 0 ≠ 0 := by
      intro hc
      have h_int := integral_momentumWavepacketSchwartz_zero 0
      have h_fn0 : ∀ x : Fin 0 → Fin 4 → ℝ, momentumWavepacketSchwartz 0 0 x = 0 := fun x => by
        rw [Subsingleton.elim x 0, hc]
      have h_int0 : ∫ x : Fin 0 → Fin 4 → ℝ, momentumWavepacketSchwartz 0 0 x = 0 :=
        MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall h_fn0)
      rw [h_int0] at h_int
      exact zero_ne_one h_int
    let A₀ : OSConfig ι :=
      ⟨0, (α, ⟨euclidOrderedBasePoint 0, euclidOrderedBasePoint_mem_posOrderedEuclidN 0⟩)⟩
    have h_test0 : osToWightmanTest 0 (wickEmbedN 0 A₀.2.2.val)
        (wickEmbedN_mem_posTubeN A₀.2.2.property) = momentumWavepacketSchwartz 0 0 := rfl
    have hg_smul : g = (g 0 / momentumWavepacketSchwartz 0 0 0) •
        osToWightmanTest 0 (wickEmbedN 0 A₀.2.2.val)
          (wickEmbedN_mem_posTubeN A₀.2.2.property) := by
      rw [h_test0]
      ext x
      rw [Subsingleton.elim x 0, _root_.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hc_ne]
    rw [hg_smul, map_smul, inner_smul_right]
    have h0 := h_orth A₀
    dsimp [osToWightmanVec, A₀] at h0 ⊢
    rw [h0, mul_zero]

noncomputable def osToWightmanLinearIsometryEquiv
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    P.Hilbert ≃ₗᵢ[ℂ] P.WightmanHilbertSpace :=
  wavepacketOSLinearIsometryEquiv_of_ortho_eq_zero P.osData P.osToWightmanVec
    P.inner_osToWightmanVec P.ortho_osToWightmanVec_eq_zero

@[simp]
theorem osToWightmanLinearIsometryEquiv_osBasis
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (A : OSConfig ι) :
    P.osToWightmanLinearIsometryEquiv (osBasis P.osData A) = P.osToWightmanVec A :=
  wavepacketOSLinearIsometry_osBasis P.osData P.osToWightmanVec P.inner_osToWightmanVec A

@[simp]
theorem osToWightmanLinearIsometryEquiv_vacuum
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    P.osToWightmanLinearIsometryEquiv P.vacuum = P.wightmanVacuumVec := by
  dsimp [osToWightmanLinearIsometryEquiv, wavepacketOSLinearIsometryEquiv_of_ortho_eq_zero, vacuum]
  let hker : ∀ A B : OSConfig ι,
      ⟪P.osToWightmanVec A, P.osToWightmanVec B⟫_ℂ = osKernel S P.osData.𝒮 A B :=
    P.inner_osToWightmanVec
  change wavepacketOSLinearIsometry P.osData P.osToWightmanVec hker
    (osVacuum P.osData) = P.wightmanVacuumVec
  rw [wavepacketOSLinearIsometry_osVacuum, osToWightmanVec_osVacuumConfig]

theorem osToWightmanVec_spatialShift
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (b : Fin 3 → ℝ) (A : OSConfig ι) :
    P.osToWightmanVec (osConfigSpatialShift b A) =
      wightmanSpatialTranslate P.toWightmanPositiveData
        (wightmanTranslationInvariant_of_poincare R P.poincare) b (P.osToWightmanVec A) := by
  let htr := wightmanTranslationInvariant_of_poincare R P.poincare
  rcases A with ⟨k, α, y, hy⟩
  dsimp [osToWightmanVec, osConfigSpatialShift, wightmanSpatialTranslate]
  rw [wightmanTranslate_wightmanSchwartzVec]
  refine wightmanSchwartzVec_eq_of_fourier_eq_on_tailOpenNhd P.toWightmanPositiveData
    P.spectrum k α _ _ fun q hq => ?_
  rw [minkowskiFourier_osToWightmanTest_on_tailOpenNhd _ _ _ hq,
    minkowskiFourier_schwartzDiagTranslateN,
    minkowskiFourier_osToWightmanTest_on_tailOpenNhd _ _ _ hq,
    vladimirov_kernel_wickEmbedN_eq_euclidLaplace,
    vladimirov_kernel_wickEmbedN_eq_euclidLaplace]
  unfold euclidLaplace
  rw [← Complex.exp_add]
  congr 1
  have hb0 : euclidSpatialVec b 0 = 0 := rfl
  have hb1 : euclidSpatialVec b 1 = b 0 := rfl
  have hb2 : euclidSpatialVec b 2 = b 1 := rfl
  have hb3 : euclidSpatialVec b 3 = b 2 := rfl
  rw [minkowskiInner_explicit]
  simp only [Finset.sum_apply, Pi.add_apply, hb0, hb1, hb2, hb3]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem osToWightmanLinearIsometryEquiv_spatialTranslate
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (b : Fin 3 → ℝ) (x : P.Hilbert) :
    P.osToWightmanLinearIsometryEquiv (P.spatialTranslate b x) =
      wightmanSpatialTranslate P.toWightmanPositiveData
        (wightmanTranslationInvariant_of_poincare R P.poincare) b
        (P.osToWightmanLinearIsometryEquiv x) :=
  wavepacketOSLinearIsometry_intertwines_spatial P.osData P.osAxioms.os1_translation
    P.osToWightmanVec P.inner_osToWightmanVec b _ (P.osToWightmanVec_spatialShift b) x

omit [Fintype ι] [DecidableEq ι] in
noncomputable def wickTimeShiftN (k : ℕ) (y : Fin k → Fin 4 → ℝ) (z : ℂ) :
    Fin k → Fin 4 → ℂ :=
  fun u μ => wickEmbedN k y u μ + if μ = 0 then z * Complex.I else 0

omit [Fintype ι] [DecidableEq ι] in
lemma posTubeExtend_wickTimeShiftN_eq (k : ℕ) (y : Fin k → Fin 4 → ℝ) (z : ℂ) :
    posTubeExtendCLM k (wickEmbedN k y) +
        z • posTubeExtendCLM k (fun _ μ => if μ = 0 then Complex.I else 0) =
      posTubeExtendCLM k (wickTimeShiftN k y z) := by
  ext i μ
  refine Fin.cases ?_ ?_ i
  · simp
  · intro u
    dsimp [wickTimeShiftN]
    split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
lemma wickTimeShiftN_mem_posTubeN {k : ℕ} (hk : 0 < k)
    {y : Fin k → Fin 4 → ℝ} (hy : y ∈ posOrderedEuclidN k)
    {z : ℂ} (hz_re : -y ⟨0, hk⟩ 0 < z.re) :
    wickTimeShiftN k y z ∈ posTubeN k := by
  change posTubeExtendCLM k (wickTimeShiftN k y z) ∈ forward_tube_n (k + 1)
  intro i hi
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    have hi1_eq : (⟨i.val + 1, hi⟩ : Fin (k + 1)) = Fin.succ ⟨0, hk⟩ := by
      ext
      dsimp
      omega
    have h_lhs : posTubeExtendCLM k (wickTimeShiftN k y z) i = 0 := by
      rw [hi_eq]
      exact posTubeExtendCLM_zero k _
    have h_rhs : posTubeExtendCLM k (wickTimeShiftN k y z) ⟨i.val + 1, hi⟩ =
        wickTimeShiftN k y z ⟨0, hk⟩ := by
      rw [hi1_eq]
      exact posTubeExtendCLM_succ k _ _
    rw [h_lhs, h_rhs]
    have h_im : (fun μ : Fin 4 => -((0 - wickTimeShiftN k y z ⟨0, hk⟩) μ).im) =
        euclidTimeVec (y ⟨0, hk⟩ 0 + z.re) := by
      ext μ
      fin_cases μ <;> simp [wickTimeShiftN, wickEmbedN, wickEmbed, euclidTimeVec]
    rw [h_im]
    refine ⟨by simp [euclidTimeVec]; linarith, ?_⟩
    rw [minkowskiInner_explicit]
    simp only [euclidTimeVec, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    have hpos : 0 < y ⟨0, hk⟩ 0 + z.re := by linarith
    nlinarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hm1 : m + 1 < k := by omega
    have hm0 : m < k := by omega
    have hi_eq : i = Fin.succ ⟨m, hm0⟩ := Fin.ext hm
    have hi1_eq : (⟨i.val + 1, hi⟩ : Fin (k + 1)) = Fin.succ ⟨m + 1, hm1⟩ := by
      ext
      dsimp
      omega
    have h_lhs : posTubeExtendCLM k (wickTimeShiftN k y z) i =
        wickTimeShiftN k y z ⟨m, hm0⟩ :=
      (congrArg (posTubeExtendCLM k (wickTimeShiftN k y z)) hi_eq).trans
        (posTubeExtendCLM_succ k _ _)
    have h_rhs : posTubeExtendCLM k (wickTimeShiftN k y z) ⟨i.val + 1, hi⟩ =
        wickTimeShiftN k y z ⟨m + 1, hm1⟩ :=
      (congrArg (posTubeExtendCLM k (wickTimeShiftN k y z)) hi1_eq).trans
        (posTubeExtendCLM_succ k _ _)
    rw [h_lhs, h_rhs]
    have h_im : (fun μ : Fin 4 =>
        -((wickTimeShiftN k y z ⟨m, hm0⟩ -
          wickTimeShiftN k y z ⟨m + 1, hm1⟩) μ).im) =
        (fun μ : Fin 4 =>
          -((wickEmbed (y ⟨m, hm0⟩) - wickEmbed (y ⟨m + 1, hm1⟩)) μ).im) := by
      ext μ
      fin_cases μ <;> simp [wickTimeShiftN, wickEmbedN, wickEmbed]
    rw [h_im]
    have hm_fin : (⟨m, hm0⟩ : Fin k).val + 1 < k := hm1
    exact (wickEmbed_sub_neg_im_mem_forward_light_cone_iff _ _).mpr
      (hy.2 ⟨m, hm0⟩ hm_fin)

lemma osToWightmanVec_wickTimeShift_mul_I
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    {k : ℕ} (α' : Fin k → ι)
    {y : Fin k → Fin 4 → ℝ} (hy : y ∈ posOrderedEuclidN k) (t : ℝ)
    (hz_it_mem : wickTimeShiftN k y (Complex.I * (t : ℂ)) ∈ posTubeN k) :
    wightmanSchwartzVec P.toWightmanPositiveData k α'
        (osToWightmanTest k (wickTimeShiftN k y (Complex.I * (t : ℂ))) hz_it_mem) =
      wightmanTimeTranslate P.toWightmanPositiveData
        (wightmanTranslationInvariant_of_poincare R P.poincare) (-t)
        (P.osToWightmanVec ⟨k, (α', ⟨y, hy⟩)⟩) := by
  dsimp [wightmanTimeTranslate, osToWightmanVec]
  rw [wightmanTranslate_wightmanSchwartzVec]
  refine wightmanSchwartzVec_eq_of_fourier_eq_on_tailOpenNhd P.toWightmanPositiveData
    P.spectrum k α' _ _ fun q hq => ?_
  rw [minkowskiFourier_osToWightmanTest_on_tailOpenNhd _ _ _ hq,
    minkowskiFourier_schwartzDiagTranslateN,
    minkowskiFourier_osToWightmanTest_on_tailOpenNhd _ _ _ hq]
  unfold vladimirov_kernel
  rw [← Complex.exp_add]
  congr 1
  have ht0 : euclidTimeVec (-t) 0 = -t := rfl
  have ht1 : euclidTimeVec (-t) 1 = 0 := rfl
  have ht2 : euclidTimeVec (-t) 2 = 0 := rfl
  have ht3 : euclidTimeVec (-t) 3 = 0 := rfl
  rw [minkowskiInner_explicit]
  simp only [Finset.sum_apply, ht0, ht1, ht2, ht3, mul_zero, sub_zero]
  push_cast
  have h_Ii : Complex.I * (t : ℂ) * Complex.I = -(t : ℂ) := by
    calc Complex.I * (t : ℂ) * Complex.I = (Complex.I * Complex.I) * (t : ℂ) := by ring
      _ = -(t : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [minkowskiInnerC, wickTimeShiftN, Fin.isValue, ↓reduceIte, Fin.reduceEq, h_Ii]
  ring

theorem osToWightmanLinearIsometryEquiv_realTimeUnitary
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (h_holo : P.semigroup.IsWeaklyHolomorphic)
    (t : ℝ) (x : P.Hilbert) :
    P.osToWightmanLinearIsometryEquiv (P.semigroup.realTimeUnitary t x) =
      wightmanTimeTranslate P.toWightmanPositiveData
        (wightmanTranslationInvariant_of_poincare R P.poincare) (-t)
        (P.osToWightmanLinearIsometryEquiv x) := by
  let htr := wightmanTranslationInvariant_of_poincare R P.poincare
  let J : P.Hilbert →L[ℂ] P.WightmanHilbertSpace :=
    P.osToWightmanLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have h_basis : ∀ A : OSConfig ι,
      J (P.semigroup.realTimeUnitary t (osBasis P.osData A)) =
        wightmanTimeTranslate P.toWightmanPositiveData htr (-t) (P.osToWightmanVec A) := by
    intro A
    rcases A with ⟨k, α', y, hy⟩
    by_cases hk : 0 < k
    · have hn : ¬k + 1 ≤ 1 := by omega
      let A_cfg : OSConfig ι := ⟨k, (α', ⟨y, hy⟩)⟩
      suffices h_diff : J (P.semigroup.realTimeUnitary t (osBasis P.osData A_cfg)) -
          wightmanTimeTranslate P.toWightmanPositiveData htr (-t) (P.osToWightmanVec A_cfg) = 0 from
        sub_eq_zero.mp h_diff
      refine P.ortho_osToWightmanVec_eq_zero _ fun B => ?_
      rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero]
      have h_lhs_inner : ⟪P.osToWightmanVec B,
          J (P.semigroup.realTimeUnitary t (osBasis P.osData A_cfg))⟫_ℂ =
          ⟪osBasis P.osData B, P.semigroup.realTimeUnitary t (osBasis P.osData A_cfg)⟫_ℂ := by
        rw [← P.osToWightmanLinearIsometryEquiv_osBasis B]
        exact P.osToWightmanLinearIsometryEquiv.inner_map_map _ _
      rw [h_lhs_inner]
      rcases h_holo (osBasis P.osData B) (osBasis P.osData A_cfg) with
        ⟨F_L, hFL_eq, hFL_cont, hFL_diff⟩
      let v_dir : Fin (k + 1) → Fin 4 → ℂ :=
        posTubeExtendCLM k (fun _ μ => if μ = 0 then Complex.I else 0)
      let Φ_aff : ℂ → (Fin (k + 1) → Fin 4 → ℂ) :=
        fun z => posTubeExtendCLM k (wickEmbedN k y) + z • v_dir
      let T_B : SchwartzMap (Fin (k + 1) → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
        (innerSL ℂ (P.osToWightmanVec B)).comp
          ((wightmanSchwartzVec P.toWightmanPositiveData k α').comp
            ((invMinkowskiFourierCLM k).comp (pullbackTailSchwartzCLM k)))
      let F_R : ℂ → ℂ := fun z => T_B (cone_psi_schwartz_total (k + 1) hn (Φ_aff z))
      have hFR_ana : ∀ z ∈ rightHalfPlane, AnalyticAt ℂ F_R z := by
        intro z hz
        have hz_re : -y ⟨0, hk⟩ 0 < z.re := by
          have hy0 : 0 < y ⟨0, hk⟩ 0 := hy.1 ⟨0, hk⟩
          have hz0 : 0 ≤ z.re := hz
          linarith
        have hΦ_mem : Φ_aff z ∈ forward_tube_n (k + 1) := by
          dsimp [Φ_aff, v_dir]
          rw [posTubeExtend_wickTimeShiftN_eq]
          exact wickTimeShiftN_mem_posTubeN hk hy hz_re
        have h_aff_ana : AnalyticAt ℂ Φ_aff z :=
          analyticAt_const.add (analyticAt_id.smul analyticAt_const)
        exact (cone_psi_schwartz_analyticAt hn hΦ_mem T_B).comp h_aff_ana
      have h_real_eq : ∀ (τ : ℝ), 0 ≤ τ → F_L (τ : ℂ) - F_R (τ : ℂ) = 0 := by
        intro τ hτ
        let hcontr : OSContractionCondition P.osData := P.contraction
        rw [sub_eq_zero, hFL_eq (τ : ℂ) (ofReal_mem_rightHalfPlane hτ), P.semigroup.real_eq τ hτ]
        change ⟪osBasis P.osData B,
          osContractionSemigroup P.osData hcontr τ hτ (osBasis P.osData A_cfg)⟫_ℂ =
          F_R (τ : ℂ)
        have h_os_shift : osContractionSemigroup P.osData hcontr τ hτ
            (osBasis P.osData A_cfg) = osBasis P.osData (osConfigTimeShift τ hτ A_cfg) := by
          dsimp [osBasis]
          rw [osContractionSemigroup_toOSHilbert]
          exact congrArg (toOSHilbert P.osData)
            (osLiftConfigMap_osBasisPre P.osData _ A_cfg)
        rw [h_os_shift,
          ← P.osToWightmanLinearIsometryEquiv.inner_map_map,
          osToWightmanLinearIsometryEquiv_osBasis,
          osToWightmanLinearIsometryEquiv_osBasis]
        have hz_τ : wickTimeShiftN k y (τ : ℂ) = wickEmbedN k (fun u => y u + euclidTimeVec τ) := by
          ext u μ
          by_cases hμ : μ = 0
          · subst hμ
            simp [wickTimeShiftN, wickEmbedN, wickEmbed, euclidTimeVec]
            ring
          · simp [wickTimeShiftN, wickEmbedN, wickEmbed, euclidTimeVec, hμ]
        have hΦ_τ : Φ_aff (τ : ℂ) =
            posTubeExtendCLM k (wickEmbedN k (fun u => y u + euclidTimeVec τ)) := by
          change posTubeExtendCLM k (wickEmbedN k y) +
              (τ : ℂ) • posTubeExtendCLM k (fun _ μ => if μ = 0 then Complex.I else 0) = _
          rw [posTubeExtend_wickTimeShiftN_eq, hz_τ]
        have h_mem_τ : posTubeExtendCLM k (wickEmbedN k (fun u => y u + euclidTimeVec τ)) ∈
            forward_tube_n (k + 1) :=
          wickEmbedN_mem_posTubeN (timeShift_mem_posOrderedEuclidN k hy hτ)
        dsimp [F_R]
        rw [hΦ_τ, cone_psi_schwartz_total_eq hn h_mem_τ]
        dsimp [T_B, osToWightmanVec, osConfigTimeShift, osToWightmanTest, A_cfg]
        rw [dite_eq_left hk]
      have h_imag_eq : F_L (Complex.I * (t : ℂ)) = F_R (Complex.I * (t : ℂ)) := by
        refine sub_eq_zero.mp (eq_zero_on_rightHalfPlane_of_real_zero
          (hFL_diff.sub fun z (hz : 0 < z.re) =>
            (hFR_ana z hz.le).differentiableAt.differentiableWithinAt)
          (hFL_cont.sub fun z hz => (hFR_ana z hz).continuousAt.continuousWithinAt)
          h_real_eq (Complex.I * (t : ℂ)) (mul_I_mem_rightHalfPlane t))
      have hFL_it : F_L (Complex.I * (t : ℂ)) =
          ⟪osBasis P.osData B, P.semigroup.realTimeUnitary t (osBasis P.osData A_cfg)⟫_ℂ :=
        hFL_eq (Complex.I * (t : ℂ)) (mul_I_mem_rightHalfPlane t)
      have hFR_it : F_R (Complex.I * (t : ℂ)) =
          ⟪P.osToWightmanVec B,
            wightmanTimeTranslate P.toWightmanPositiveData htr (-t)
              (P.osToWightmanVec A_cfg)⟫_ℂ := by
        have hz_it_mem : wickTimeShiftN k y (Complex.I * (t : ℂ)) ∈ posTubeN k := by
          apply wickTimeShiftN_mem_posTubeN hk hy
          have hy0 : 0 < y ⟨0, hk⟩ 0 := hy.1 ⟨0, hk⟩
          simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, one_mul, sub_self]
          linarith
        dsimp [F_R, Φ_aff, v_dir]
        rw [posTubeExtend_wickTimeShiftN_eq, cone_psi_schwartz_total_eq hn hz_it_mem]
        change ⟪P.osToWightmanVec B,
            wightmanSchwartzVec P.toWightmanPositiveData k α'
              (invMinkowskiFourierCLM k
                (pullbackTailSchwartzCLM k
                  (cone_psi_schwartz (k + 1) hn
                    (posTubeExtendCLM k (wickTimeShiftN k y (Complex.I * (t : ℂ))))
                    hz_it_mem)))⟫_ℂ = _
        have h_test_eq : invMinkowskiFourierCLM k
            (pullbackTailSchwartzCLM k
              (cone_psi_schwartz (k + 1) hn
                (posTubeExtendCLM k (wickTimeShiftN k y (Complex.I * (t : ℂ)))) hz_it_mem)) =
            osToWightmanTest k (wickTimeShiftN k y (Complex.I * (t : ℂ))) hz_it_mem := by
          dsimp [osToWightmanTest]
          rw [dite_eq_left hk]
        rw [h_test_eq, P.osToWightmanVec_wickTimeShift_mul_I α' hy t hz_it_mem]
      exact hFL_it.symm.trans (h_imag_eq.trans hFR_it)
    · have hk0 : k = 0 := by omega
      subst hk0
      have hA_vac : (⟨0, (α', ⟨y, hy⟩)⟩ : OSConfig ι) = osVacuumConfig ι := by
        dsimp [osVacuumConfig]
        congr 1
        ext1
        · exact Subsingleton.elim _ _
        · apply Subtype.ext
          exact Subsingleton.elim _ _
      rw [hA_vac]
      have h_vac_t : P.semigroup.realTimeUnitary t P.vacuum = P.vacuum :=
        P.semigroup.realTimeUnitary_vacuum t
      change P.osToWightmanLinearIsometryEquiv
          (P.semigroup.realTimeUnitary t P.vacuum) =
        wightmanTimeTranslate P.toWightmanPositiveData htr (-t)
          (P.osToWightmanVec (osVacuumConfig ι))
      rw [h_vac_t, P.osToWightmanLinearIsometryEquiv_vacuum,
        P.osToWightmanVec_osVacuumConfig]
      exact (wightmanTimeTranslate_vacuum P.toWightmanPositiveData htr (-t)).symm
  let U_t : P.Hilbert →L[ℂ] P.Hilbert := P.semigroup.realTimeUnitary t
  let L_lhs : P.Hilbert →L[ℂ] P.WightmanHilbertSpace := J.comp U_t
  let L_rhs : P.Hilbert →L[ℂ] P.WightmanHilbertSpace :=
    (wightmanTimeTranslate P.toWightmanPositiveData htr (-t)).comp J
  change L_lhs x = L_rhs x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq L_lhs.continuous L_rhs.continuous
  | ih Ψ =>
    change L_lhs (toOSHilbert P.osData Ψ) = L_rhs (toOSHilbert P.osData Ψ)
    conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre P.osData Ψ]
    conv_rhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre P.osData Ψ]
    unfold Finsupp.sum
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only
    rw [map_smul, L_lhs.map_smul, L_rhs.map_smul]
    congr 1
    change J (P.semigroup.realTimeUnitary t (osBasis P.osData A)) =
      wightmanTimeTranslate P.toWightmanPositiveData htr (-t) (J (osBasis P.osData A))
    rw [h_basis A]
    congr 1
    exact (P.osToWightmanLinearIsometryEquiv_osBasis A).symm

theorem osToWightmanLinearIsometryEquiv_spacetimeTranslate
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (h_holo : P.semigroup.IsWeaklyHolomorphic)
    (a : Fin 4 → ℝ) (x : P.Hilbert) :
    P.osToWightmanLinearIsometryEquiv
        (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) x) =
      wightmanTranslate P.toWightmanPositiveData
        (wightmanTranslationInvariant_of_poincare R P.poincare) a
        (P.osToWightmanLinearIsometryEquiv x) := by
  let htr := wightmanTranslationInvariant_of_poincare R P.poincare
  have h_sp : spatialPart (euclidTimeReflect a) = spatialPart a := by
    ext i
    simp [spatialPart, euclidTimeReflect]
  have h_t : -(euclidTimeReflect a 0) = a 0 := by
    simp [euclidTimeReflect]
  unfold OSHolomorphicSemigroup.spacetimeTranslate
  change P.osToWightmanLinearIsometryEquiv
      (P.semigroup.realTimeUnitary (euclidTimeReflect a 0)
        (P.spatialTranslate (spatialPart (euclidTimeReflect a)) x)) =
      wightmanTranslate P.toWightmanPositiveData htr a (P.osToWightmanLinearIsometryEquiv x)
  rw [h_sp, P.osToWightmanLinearIsometryEquiv_realTimeUnitary h_holo, h_t]
  change wightmanTimeTranslate P.toWightmanPositiveData htr (a 0)
      (P.osToWightmanLinearIsometryEquiv (P.spatialTranslate (spatialPart a) x)) = _
  rw [P.osToWightmanLinearIsometryEquiv_spatialTranslate,
    wightmanTranslate_eq_time_comp_spatial P.toWightmanPositiveData htr a]
  rfl

theorem osToWightmanLinearIsometryEquiv_symm_wightmanTranslate
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (h_holo : P.semigroup.IsWeaklyHolomorphic)
    (a : Fin 4 → ℝ) (y : P.WightmanHilbertSpace) :
    P.osToWightmanLinearIsometryEquiv.symm
        (wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare R P.poincare) a y) =
      P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a)
        (P.osToWightmanLinearIsometryEquiv.symm y) := by
  apply P.osToWightmanLinearIsometryEquiv.injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    P.osToWightmanLinearIsometryEquiv_spacetimeTranslate h_holo,
    LinearIsometryEquiv.apply_symm_apply]

noncomputable def canonicalOSWavepacket
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (A : WightmanConfig ι) :
    P.Hilbert :=
  P.osToWightmanLinearIsometryEquiv.symm (P.wightmanBasisVec A)

theorem inner_canonicalOSWavepacket
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (A B : WightmanConfig ι) :
    ⟪P.canonicalOSWavepacket A, P.canonicalOSWavepacket B⟫_ℂ =
      wightmanKernel S P.W A B := by
  dsimp [canonicalOSWavepacket, wightmanBasisVec]
  rw [P.osToWightmanLinearIsometryEquiv.symm.inner_map_map, inner_wightmanBasis]
  rfl

@[simp]
theorem canonicalOSWavepacket_vacuum
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    P.canonicalOSWavepacket (wightmanVacuumConfig ι) = P.vacuum := by
  apply P.osToWightmanLinearIsometryEquiv.injective
  dsimp [canonicalOSWavepacket]
  rw [LinearIsometryEquiv.apply_symm_apply, P.osToWightmanLinearIsometryEquiv_vacuum]
  rfl

theorem canonicalOSWavepacket_translate
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (h_holo : P.semigroup.IsWeaklyHolomorphic)
    (a : Fin 4 → ℝ) (A : WightmanConfig ι) :
    P.canonicalOSWavepacket (wightmanConfigTranslate a A) =
      P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a)
        (P.canonicalOSWavepacket A) := by
  dsimp [canonicalOSWavepacket, wightmanBasisVec]
  rw [← wightmanTranslate_wightmanBasis P.toWightmanPositiveData
    (wightmanTranslationInvariant_of_poincare R P.poincare) a A]
  exact P.osToWightmanLinearIsometryEquiv_symm_wightmanTranslate h_holo a _

noncomputable def toGeneralWightmanAxiomsWithUniqueVacuumOfWavepacket
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (h_holo : P.semigroup.IsWeaklyHolomorphic)
    (hnorm : OSVacuumNormalized 𝒮)
    (hcluster : OSTimeClusterDecomposition P.osData)
    (Φ : WightmanConfig ι → P.Hilbert)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S P.W A B)
    (h_vac : Φ (wightmanVacuumConfig ι) = P.vacuum)
    (h_trans : ∀ (a : Fin 4 → ℝ) (A : WightmanConfig ι),
      Φ (wightmanConfigTranslate a A) =
        P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) (Φ A)) :
    GeneralWightmanAxiomsWithUniqueVacuum R S η where
  toWightmanAxioms := P.toWightmanAxioms
  vacuumNormalized :=
    (wightmanVacuumNormalized_iff_osVacuumNormalized_of_schwinger_eq S P.E 𝒮
      P.schwinger_eq).mpr hnorm
  vacuumUnique :=
    let htr := wightmanTranslationInvariant_of_poincare R P.poincare
    let ι_W := wavepacketWightmanLinearIsometry P.toWightmanPositiveData Φ h_ker
    let U : (Fin 4 → ℝ) → P.Hilbert →L[ℂ] P.Hilbert :=
      fun a => P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a)
    wightmanVacuumUnique_of_linearIsometry P.toWightmanPositiveData htr ι_W
      ((wavepacketWightmanLinearIsometry_wightmanVacuum
        P.toWightmanPositiveData Φ h_ker).trans h_vac)
      U
      (wavepacketWightmanLinearIsometry_intertwines_translate
        P.toWightmanPositiveData htr Φ h_ker U h_trans)
      (fun _ hfixed => eq_smul_osVacuum_of_spacetimeTranslate_fixed
        P.semigroup h_holo P.osAxioms.os1_translation hcluster
        (fun a => by
          have h := hfixed (euclidTimeReflect a)
          dsimp [U] at h
          rwa [euclidTimeReflect_involutive] at h))

noncomputable def toGeneralWightmanAxiomsWithUniqueVacuum
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (h_holo : P.semigroup.IsWeaklyHolomorphic)
    (hnorm : OSVacuumNormalized 𝒮)
    (hcluster : OSTimeClusterDecomposition P.osData) :
    GeneralWightmanAxiomsWithUniqueVacuum R S η :=
  P.toGeneralWightmanAxiomsWithUniqueVacuumOfWavepacket h_holo hnorm hcluster
    P.canonicalOSWavepacket
    P.inner_canonicalOSWavepacket
    P.canonicalOSWavepacket_vacuum
    (P.canonicalOSWavepacket_translate h_holo)

noncomputable def permutedSchwinger
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) : SchwingerFamily ι :=
  schwingerFromPermutedTube R P.W η P.E

theorem permutedSchwinger_eq_on_orderedEuclidN
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (hη : η = 1 ∨ η = -1)
    (hloc : LocalCommutativity η P.W)
    (n : ℕ) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    P.permutedSchwinger n α x = 𝒮 n α x :=
  (schwingerFromPermutedTube_eq_schwingerFromTube_on_orderedEuclidN_of_localCommutativity
    R P.W hη P.E P.tube_covariant hloc n α hx).trans (P.schwinger_eq n α x hx).symm

theorem toFullEuclidOSAxioms
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) (hη : η = 1 ∨ η = -1)
    (hloc : LocalCommutativity η P.W) :
    FullEuclidOSAxioms R S η P.permutedSchwinger :=
  let h_ord : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → P.permutedSchwinger n α x = 𝒮 n α x :=
    fun n α _ hx => P.permutedSchwinger_eq_on_orderedEuclidN hη hloc n α hx
  { os0_smooth :=
      schwingerFromPermutedTube_contDiffOn_of_localCommutativity
        R P.W hη P.E P.tube_covariant hloc
    os1_translation :=
      schwingerFromPermutedTube_translation_invariant_of_localCommutativity
        R P.W hη P.E P.tube_covariant P.tube_translationInvariant hloc
    os1_rotation :=
      schwingerFromPermutedTube_rotCovariant_of_localCommutativity
        R P.W hη P.E P.tube_covariant hloc
    os2_hermiticity :=
      (osHermiticity_congr_of_eq_on_orderedEuclidN S h_ord).mpr P.osAxioms.os2_hermiticity
    os2_positivity :=
      (osReflectionPositive_congr_of_eq_on_orderedEuclidN S h_ord).mpr
        P.osAxioms.os2_positivity
    os3_permutation :=
      schwingerFromPermutedTube_permutation_of_localCommutativity
        R P.W hη P.E P.tube_covariant hloc }

end ForwardConeOSReconstructedWightman

noncomputable def generalWightmanAxiomsWithUniqueVacuumOfBridge
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hnorm : OSVacuumNormalized 𝒮)
    (bridge : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    GeneralWightmanAxiomsWithUniqueVacuum R S η :=
  (forwardConeOSReconstructedWightmanOfBridge R S η 𝒮 hOS hcluster
    bridge).toGeneralWightmanAxiomsWithUniqueVacuum
    (hOS.isWeaklyHolomorphic_canonicalHolomorphicSemigroup_of_timeCluster hcluster)
    hnorm hcluster

namespace OSReconstructionData

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}
  {hOS : OSAxioms R S η 𝒮}
  {hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData}

noncomputable def toGeneralWightmanAxiomsWithUniqueVacuum
    (G : OSReconstructionData hOS hcluster)
    (hnorm : OSVacuumNormalized 𝒮) :
    GeneralWightmanAxiomsWithUniqueVacuum R S η :=
  G.toForwardConeOSReconstructedWightman.toGeneralWightmanAxiomsWithUniqueVacuum
    G.spec.isWeaklyHolomorphic_toOSHolomorphicSemigroup
    hnorm hcluster

end OSReconstructionData

namespace OSMeasureReconstructionData

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}
  {hOS : OSAxioms R S η 𝒮}
  {hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData}

noncomputable def toWightmanAxioms
    (G : OSMeasureReconstructionData hOS hcluster) :
    WightmanAxioms R S η :=
  G.toForwardConeOSReconstructedWightman.toWightmanAxioms

noncomputable def toGeneralWightmanAxiomsWithUniqueVacuum
    (G : OSMeasureReconstructionData hOS hcluster)
    (hnorm : OSVacuumNormalized 𝒮) :
    GeneralWightmanAxiomsWithUniqueVacuum R S η :=
  G.toForwardConeOSReconstructedWightman.toGeneralWightmanAxiomsWithUniqueVacuum
    G.spec.isWeaklyHolomorphic
    hnorm hcluster

end OSMeasureReconstructionData

theorem coneVladimirov_euclidExtendedTubePermLocality_of_localCommutativity
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ}
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : LocalCommutativity η W) :
    EuclidExtendedTubePermLocality η
      (spinor_H_ext R W (coneVladimirovTubeExtension R W hspec hP)) :=
  euclidExtendedTubePermLocality_of_localCommutativity R W
    (coneVladimirovTubeExtension R W hspec hP)
    (coneVladimirov_tubeCovariant R W hspec hP) hloc

theorem coneVladimirov_fullEuclidOSAxioms_of_localCommutativity
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (W : WightmanFamily ι)
    {η : ℂ} (hη : η = 1 ∨ η = -1)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : LocalCommutativity η W)
    (hherm : TubeWickHermiticity S (coneVladimirovTubeExtension R W hspec hP))
    (hpos : OSReflectionPositive S
      (schwingerFromTube (coneVladimirovTubeExtension R W hspec hP))) :
    FullEuclidOSAxioms R S η
      (schwingerFromPermutedTube R W η (coneVladimirovTubeExtension R W hspec hP)) :=
  schwingerFromPermutedTube_fullEuclidOSAxioms_of_localCommutativity R S W hη
    (coneVladimirovTubeExtension R W hspec hP)
    (coneVladimirov_tubeCovariant R W hspec hP)
    (coneVladimirov_tubeTranslationInvariant R W hspec hP)
    hherm hpos hloc

lemma mem_forward_light_cone_iff_coneGap_pos (v : Fin 4 → ℝ) :
    v ∈ forward_light_cone ↔ 0 < coneGap v := by
  refine ⟨coneGap_pos v, fun hgap => ?_⟩
  dsimp [coneGap] at hgap
  have hs_nn : 0 ≤ (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by positivity
  have hsqrt_nn : 0 ≤ Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := Real.sqrt_nonneg _
  have hv0 : 0 < v 0 := by linarith
  have hlt : Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) < v 0 := by linarith
  have hsq : (Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)) ^ 2 < (v 0) ^ 2 :=
    pow_lt_pow_left₀ hlt hsqrt_nn two_ne_zero
  rw [Real.sq_sqrt hs_nn] at hsq
  refine ⟨hv0, ?_⟩
  rw [minkowskiInner_explicit]
  linarith

lemma coneGap_smul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (v : Fin 4 → ℝ) :
    coneGap (t • v) = t * coneGap v := by
  dsimp [coneGap]
  have h_sq : (t * v 1) ^ 2 + (t * v 2) ^ 2 + (t * v 3) ^ 2 =
      t ^ 2 * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := by ring
  rw [h_sq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

lemma coneGap_add_ge (u v : Fin 4 → ℝ) :
    coneGap u + coneGap v ≤ coneGap (u + v) := by
  dsimp [coneGap]
  have hu_nn : 0 ≤ (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by positivity
  have hv_nn : 0 ≤ (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by positivity
  have hCS := cauchy_schwarz_3 (u 1) (u 2) (u 3) (v 1) (v 2) (v 3)
  have h_prod : u 1 * v 1 + u 2 * v 2 + u 3 * v 3 ≤
      Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) *
        Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := by
    rw [← Real.sqrt_mul hu_nn]
    exact Real.le_sqrt_of_sq_le hCS
  have h_sum_sq : (u 1 + v 1) ^ 2 + (u 2 + v 2) ^ 2 + (u 3 + v 3) ^ 2 ≤
      (Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) +
        Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)) ^ 2 := by
    have h1 := Real.sq_sqrt hu_nn
    have h2 := Real.sq_sqrt hv_nn
    nlinarith
  have h_sqrt_le : Real.sqrt ((u 1 + v 1) ^ 2 + (u 2 + v 2) ^ 2 + (u 3 + v 3) ^ 2) ≤
      Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) +
        Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := by
    have h := Real.sqrt_le_sqrt h_sum_sq
    rwa [Real.sqrt_sq (by positivity)] at h
  linarith

lemma coneGap_ge_neg_four_norm (w : Fin 4 → ℝ) :
    -(4 * ‖w‖) ≤ coneGap w := by
  dsimp [coneGap]
  have hw0 : -‖w‖ ≤ w 0 := neg_le_of_abs_le (Real.norm_eq_abs (w 0) ▸ norm_le_pi_norm w 0)
  have hw_i : ∀ i : Fin 4, (w i) ^ 2 ≤ ‖w‖ ^ 2 := fun i => by
    have hi := norm_le_pi_norm w i
    rw [Real.norm_eq_abs] at hi
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg w)])
  have h_sq : (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2 ≤ (3 * ‖w‖) ^ 2 := by
    have h1 := hw_i 1
    have h2 := hw_i 2
    have h3 := hw_i 3
    nlinarith [sq_nonneg ‖w‖]
  have h_sqrt : Real.sqrt ((w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2) ≤ 3 * ‖w‖ := by
    have h := Real.sqrt_le_sqrt h_sq
    rwa [Real.sqrt_sq (by positivity)] at h
  linarith

lemma abs_coneGap_sub_le (u v : Fin 4 → ℝ) :
    |coneGap u - coneGap v| ≤ 4 * ‖u - v‖ := by
  rw [abs_le]
  constructor
  · have h1 := coneGap_add_ge v (u - v)
    rw [add_sub_cancel] at h1
    have h2 := coneGap_ge_neg_four_norm (u - v)
    linarith
  · have h1 := coneGap_add_ge u (v - u)
    rw [add_sub_cancel] at h1
    have h2 := coneGap_ge_neg_four_norm (v - u)
    rw [norm_sub_rev] at h2
    linarith

lemma one_le_prod_real {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 1 ≤ f a) : 1 ≤ ∏ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ b ∈ s, f b := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    nlinarith

noncomputable def tubeGapFactor (n : ℕ) (z : Fin n → Fin 4 → ℂ) : ℝ :=
  ∏ j : Fin (n - 1),
    (1 + (coneGap (diff_im n z ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j)))⁻¹)

def OSTubeGrowthBound {κ : Type*}
    (H : ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ) : Prop :=
  ∀ (n : ℕ) (α : Fin n → κ), ∃ (C : ℝ) (M N : ℕ), 0 ≤ C ∧
    ∀ z ∈ forward_tube_n n,
      ‖H n α z‖ ≤ C * (1 + ‖z‖) ^ M * (tubeGapFactor n z) ^ N

lemma one_le_tubeGapFactor {n : ℕ} {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    1 ≤ tubeGapFactor n z := by
  unfold tubeGapFactor
  refine one_le_prod_real Finset.univ _ fun j _ => ?_
  have hg := coneGap_pos
    (diff_im n z ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j))
    (hz ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j))
  linarith [inv_nonneg.mpr hg.le]

lemma tubeGapFactor_nonneg {n : ℕ} {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    0 ≤ tubeGapFactor n z :=
  zero_le_one.trans (one_le_tubeGapFactor hz)

lemma tubeGapFactor_shift_eq (n : ℕ) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ) :
    tubeGapFactor n (fun i => z i + a) = tubeGapFactor n z := by
  unfold tubeGapFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  have hd : diff_im n (fun i => z i + a) ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j) =
      diff_im n z ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j) := by
    ext μ
    simp [diff_im, diff_z]
  rw [hd]

noncomputable def zImPoint (n : ℕ) (x y : Fin n → Fin 4 → ℝ) : Fin n → Fin 4 → ℂ :=
  fun i μ => (x i μ : ℂ) + Complex.I * (y i μ : ℂ)

def tubeImDir (n : ℕ) (v : Fin 4 → ℝ) : Fin n → Fin 4 → ℝ :=
  fun i μ => (i.val : ℝ) * v μ


end

end QFT
