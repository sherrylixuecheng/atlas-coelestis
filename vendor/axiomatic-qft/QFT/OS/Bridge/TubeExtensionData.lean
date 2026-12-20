import QFT.OS.Vacuum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import QFT.OS.Bridge.GeneralReconstruction

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace Convolution
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def tubeProperTime (ζ : Fin 4 → ℂ) : ℂ :=
  Complex.exp (Complex.log (negMinkowskiSqC ζ) / 2)

private lemma tubeProperTime_sq {ζ : Fin 4 → ℂ}
    (hζ : (fun μ => (ζ μ).im) ∈ forward_light_cone) :
    tubeProperTime ζ ^ 2 = negMinkowskiSqC ζ := by
  have hw_ne : negMinkowskiSqC ζ ≠ 0 :=
    Complex.slitPlane_ne_zero (negMinkowskiSqC_mem_slitPlane hζ)
  unfold tubeProperTime
  rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw_ne]

private lemma re_tubeProperTime_pos {ζ : Fin 4 → ℂ}
    (hζ : (fun μ => (ζ μ).im) ∈ forward_light_cone) :
    0 < (tubeProperTime ζ).re := by
  have hw_slit := negMinkowskiSqC_mem_slitPlane hζ
  have h_gt : -Real.pi < (Complex.log (negMinkowskiSqC ζ)).im :=
    Complex.neg_pi_lt_log_im _
  have h_lt : (Complex.log (negMinkowskiSqC ζ)).im < Real.pi :=
    lt_of_le_of_ne (Complex.log_im_le_pi _) (by
      rw [Complex.log_im]
      exact Complex.slitPlane_arg_ne_pi hw_slit)
  have h_mem : (Complex.log (negMinkowskiSqC ζ) / 2).im ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have h_im_div : (Complex.log (negMinkowskiSqC ζ) / 2).im =
        (Complex.log (negMinkowskiSqC ζ)).im / 2 := by
      simp [div_eq_mul_inv]
    rw [Set.mem_Ioo, h_im_div]
    constructor <;> linarith
  unfold tubeProperTime
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo h_mem)

private lemma coneGap_le_re_tubeProperTime {ζ : Fin 4 → ℂ}
    (hζ : (fun μ => (ζ μ).im) ∈ forward_light_cone) :
    coneGap (fun μ => (ζ μ).im) ≤ (tubeProperTime ζ).re := by
  let y : Fin 4 → ℝ := fun μ => (ζ μ).im
  have hgap_pos : 0 < coneGap y := coneGap_pos y hζ
  have hre_pos : 0 < (tubeProperTime ζ).re := re_tubeProperTime_pos hζ
  have h_gap_sq : (coneGap y) ^ 2 ≤ minkowskiInner y y := by
    dsimp [coneGap]
    rw [minkowskiInner_explicit]
    let r : ℝ := Real.sqrt ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hy0_gt : r < y 0 := by
      have h : 0 < coneGap y := hgap_pos
      dsimp [coneGap, r] at h ⊢
      linarith
    nlinarith
  have h_sq_eq := tubeProperTime_sq hζ
  have h_w_re : (negMinkowskiSqC ζ).re =
      (tubeProperTime ζ).re ^ 2 - (tubeProperTime ζ).im ^ 2 := by
    rw [← h_sq_eq, sq, Complex.mul_re]
    ring
  have h_w_norm : ‖negMinkowskiSqC ζ‖ =
      (tubeProperTime ζ).re ^ 2 + (tubeProperTime ζ).im ^ 2 := by
    rw [← h_sq_eq, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h_two_le := two_mul_minkowskiInner_im_le_norm_add_re hζ
  have h_re_sq : (coneGap y) ^ 2 ≤ (tubeProperTime ζ).re ^ 2 := by
    dsimp [y] at h_gap_sq
    linarith
  nlinarith

private lemma norm_tubeProperTime_le (ζ : Fin 4 → ℂ) :
    ‖tubeProperTime ζ‖ ≤ 2 * (1 + ‖ζ‖) := by
  by_cases hw : negMinkowskiSqC ζ = 0
  · unfold tubeProperTime
    rw [hw, Complex.log_zero, zero_div, Complex.exp_zero, norm_one]
    have h_nn : 0 ≤ ‖ζ‖ := norm_nonneg ζ
    linarith
  · have h_sq : ‖tubeProperTime ζ‖ ^ 2 = ‖negMinkowskiSqC ζ‖ := by
      have h1 : tubeProperTime ζ ^ 2 = negMinkowskiSqC ζ := by
        unfold tubeProperTime
        rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]
      rw [← norm_pow, h1]
    have h_c : ∀ μ : Fin 4, ‖ζ μ‖ ≤ ‖ζ‖ := fun μ => norm_le_pi_norm ζ μ
    have h_w_le : ‖negMinkowskiSqC ζ‖ ≤ 4 * ‖ζ‖ ^ 2 := by
      dsimp [negMinkowskiSqC, minkowskiInnerC]
      rw [norm_neg]
      have h0 := h_c 0
      have h1 := h_c 1
      have h2 := h_c 2
      have h3 := h_c 3
      have h0_nn := norm_nonneg (ζ 0)
      have h1_nn := norm_nonneg (ζ 1)
      have h2_nn := norm_nonneg (ζ 2)
      have h3_nn := norm_nonneg (ζ 3)
      calc ‖ζ 0 * ζ 0 - ζ 1 * ζ 1 - ζ 2 * ζ 2 - ζ 3 * ζ 3‖
          ≤ ‖ζ 0 * ζ 0 - ζ 1 * ζ 1 - ζ 2 * ζ 2‖ + ‖ζ 3 * ζ 3‖ := norm_sub_le _ _
        _ ≤ (‖ζ 0 * ζ 0 - ζ 1 * ζ 1‖ + ‖ζ 2 * ζ 2‖) + ‖ζ 3 * ζ 3‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ((‖ζ 0 * ζ 0‖ + ‖ζ 1 * ζ 1‖) + ‖ζ 2 * ζ 2‖) + ‖ζ 3 * ζ 3‖ :=
            add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
        _ = ‖ζ 0‖ ^ 2 + ‖ζ 1‖ ^ 2 + ‖ζ 2‖ ^ 2 + ‖ζ 3‖ ^ 2 := by
            simp only [norm_mul, sq]
        _ ≤ 4 * ‖ζ‖ ^ 2 := by nlinarith
    have h_sq2 : ‖tubeProperTime ζ‖ ^ 2 ≤ (2 * (1 + ‖ζ‖)) ^ 2 := by
      rw [h_sq]
      have hζ_nn := norm_nonneg ζ
      nlinarith
    have ht_nn := norm_nonneg (tubeProperTime ζ)
    have hζ_nn := norm_nonneg ζ
    nlinarith

private lemma analyticAt_negMinkowskiSqC (ζ : Fin 4 → ℂ) :
    AnalyticAt ℂ negMinkowskiSqC ζ := by
  let e : ∀ μ : Fin 4, (Fin 4 → ℂ) →L[ℂ] ℂ := fun μ => ContinuousLinearMap.proj μ
  have h_eq : negMinkowskiSqC = fun w : Fin 4 → ℂ =>
      -(e 0 w * e 0 w - e 1 w * e 1 w - e 2 w * e 2 w - e 3 w * e 3 w) := rfl
  rw [h_eq]
  exact ((((((e 0).analyticAt ζ).mul ((e 0).analyticAt ζ)).sub
    (((e 1).analyticAt ζ).mul ((e 1).analyticAt ζ))).sub
    (((e 2).analyticAt ζ).mul ((e 2).analyticAt ζ))).sub
    (((e 3).analyticAt ζ).mul ((e 3).analyticAt ζ))).neg

private lemma analyticAt_tubeProperTime {ζ : Fin 4 → ℂ}
    (hζ : (fun μ => (ζ μ).im) ∈ forward_light_cone) :
    AnalyticAt ℂ tubeProperTime ζ := by
  let f_sqrt : ℂ → ℂ := fun w => Complex.exp (Complex.log w / 2)
  have hf_diff : DifferentiableOn ℂ f_sqrt Complex.slitPlane := by
    intro w hw
    exact (Complex.differentiableAt_exp.comp w
      ((Complex.differentiableAt_log hw).div_const 2)).differentiableWithinAt
  have hf_ana : AnalyticOnNhd ℂ f_sqrt Complex.slitPlane :=
    Complex.isOpen_slitPlane.analyticOn_iff_analyticOnNhd.mp
      (hf_diff.analyticOn Complex.isOpen_slitPlane)
  exact (hf_ana (negMinkowskiSqC ζ) (negMinkowskiSqC_mem_slitPlane hζ)).comp
    (analyticAt_negMinkowskiSqC ζ)

noncomputable def tubeSpinorBoost (ζ : Fin 4 → ℂ)
    (hζ : (fun μ => (ζ μ).im) ∈ forward_light_cone) : SL2C :=
  ⟨(-(Complex.I / tubeProperTime ζ)) • vec_to_spinor ζ, by
    have hτ_ne : tubeProperTime ζ ≠ 0 := by
      intro h0
      have hre := re_tubeProperTime_pos hζ
      rw [h0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have hτ_sq := tubeProperTime_sq hζ
    have hw_ne : negMinkowskiSqC ζ ≠ 0 :=
      Complex.slitPlane_ne_zero (negMinkowskiSqC_mem_slitPlane hζ)
    rw [Matrix.det_smul, Fintype.card_fin, vec_to_spinor_det]
    have h_mink : (ζ 0) ^ 2 - (ζ 1) ^ 2 - (ζ 2) ^ 2 - (ζ 3) ^ 2 = -negMinkowskiSqC ζ := by
      dsimp [negMinkowskiSqC, minkowskiInnerC]
      ring
    rw [h_mink, neg_sq, div_pow, Complex.I_sq, hτ_sq]
    field_simp [hw_ne]⟩

private lemma analyticAt_vec_to_spinor_entry (r s : Fin 2) (ζ : Fin 4 → ℂ) :
    AnalyticAt ℂ (fun w : Fin 4 → ℂ => vec_to_spinor w r s) ζ := by
  let e : ∀ μ : Fin 4, (Fin 4 → ℂ) →L[ℂ] ℂ := fun μ => ContinuousLinearMap.proj μ
  fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h_eq : (fun w : Fin 4 → ℂ => vec_to_spinor w 0 0) =
        fun w => e 0 w + e 3 w := by
      ext w
      simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3, e]
    rw [h_eq]
    exact ((e 0).analyticAt ζ).add ((e 3).analyticAt ζ)
  · have h_eq : (fun w : Fin 4 → ℂ => vec_to_spinor w 0 1) =
        fun w => e 1 w + (-Complex.I) * e 2 w := by
      ext w
      simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3, e]
      ring
    rw [h_eq]
    exact ((e 1).analyticAt ζ).add (analyticAt_const.mul ((e 2).analyticAt ζ))
  · have h_eq : (fun w : Fin 4 → ℂ => vec_to_spinor w 1 0) =
        fun w => e 1 w + Complex.I * e 2 w := by
      ext w
      simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3, e]
      ring
    rw [h_eq]
    exact ((e 1).analyticAt ζ).add (analyticAt_const.mul ((e 2).analyticAt ζ))
  · have h_eq : (fun w : Fin 4 → ℂ => vec_to_spinor w 1 1) =
        fun w => e 0 w - e 3 w := by
      ext w
      simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3, e]
      ring
    rw [h_eq]
    exact ((e 0).analyticAt ζ).sub ((e 3).analyticAt ζ)

open Classical in
noncomputable def osTwoPointTruncH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData) :
    ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ
  | 0 => fun α _ => 𝒮 0 α 0
  | 1 => fun α _ => 𝒮 1 α 0
  | 2 => fun α z =>
      if hz : (fun μ => ((z 1 - z 0) μ).im) ∈ forward_light_cone then
        (repTensorHom R 2 (tubeSpinorBoost (z 1 - z 0) hz, 1) *ᵥ
          fun γ => osTwoPointRestH hOS hcluster γ (tubeProperTime (z 1 - z 0))) α
      else 0
  | _ + 3 => fun _ _ => 0

private lemma osTwoPointTruncH_two_of_mem
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (α : Fin 2 → ι) {z : Fin 2 → Fin 4 → ℂ}
    (hz : (fun μ => ((z 1 - z 0) μ).im) ∈ forward_light_cone) :
    osTwoPointTruncH hOS hcluster 2 α z =
      (repTensorHom R 2 (tubeSpinorBoost (z 1 - z 0) hz, 1) *ᵥ
        fun γ => osTwoPointRestH hOS hcluster γ (tubeProperTime (z 1 - z 0))) α := by
  unfold osTwoPointTruncH
  exact dite_eq_left hz

private lemma diff_im_two_zero_eq (z : Fin 2 → Fin 4 → ℂ) :
    diff_im 2 z 0 (by decide) = fun μ => ((z 1 - z 0) μ).im := by
  ext μ
  simp [diff_im, diff_z]

private lemma sub_two_im_mem_forward_light_cone {z : Fin 2 → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n 2) :
    (fun μ => ((z 1 - z 0) μ).im) ∈ forward_light_cone := by
  rw [← diff_im_two_zero_eq z]
  exact hz 0 (by decide)

theorem analyticOn_osTwoPointTruncH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (n : ℕ) (α : Fin n → ι) :
    AnalyticOn ℂ (osTwoPointTruncH hOS hcluster n α) (forward_tube_n n) := by
  rw [(forward_tube_n_isOpen n).analyticOn_iff_analyticOnNhd]
  intro z₀ hz₀
  match n with
  | 0 => exact analyticAt_const
  | 1 => exact analyticAt_const
  | 2 =>
    let dCLM : (Fin 2 → Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 4 → ℂ) (1 : Fin 2) -
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 4 → ℂ) (0 : Fin 2)
    have hz₀_cone : (fun μ => ((dCLM z₀) μ).im) ∈ forward_light_cone :=
      sub_two_im_mem_forward_light_cone hz₀
    let ζ₀ := dCLM z₀
    have hτ₀_re : 0 < (tubeProperTime ζ₀).re := re_tubeProperTime_pos hz₀_cone
    have hτ₀_ne : tubeProperTime ζ₀ ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hτ₀_re
      exact lt_irrefl 0 hτ₀_re
    have h_inv_ana : AnalyticAt ℂ (fun w : ℂ => (-(Complex.I / w))) (tubeProperTime ζ₀) := by
      have h_open_ne : IsOpen { w : ℂ | w ≠ 0 } := isOpen_ne
      have h_diff : DifferentiableOn ℂ (fun w : ℂ => -(Complex.I / w)) { w : ℂ | w ≠ 0 } := by
        intro w hw
        exact ((differentiableAt_const Complex.I).div
          differentiableAt_id hw).neg.differentiableWithinAt
      exact (h_open_ne.analyticOn_iff_analyticOnNhd.mp
        (h_diff.analyticOn h_open_ne)) (tubeProperTime ζ₀) hτ₀_ne
    have h_inv_tau : AnalyticAt ℂ ((fun w : ℂ => -(Complex.I / w)) ∘ tubeProperTime) (dCLM z₀) :=
      h_inv_ana.comp (analyticAt_tubeProperTime hz₀_cone)
    have h_scal_ana0 := h_inv_tau.comp (dCLM.analyticAt z₀)
    have h_scal_ana : AnalyticAt ℂ
        (fun z : Fin 2 → Fin 4 → ℂ => -(Complex.I / tubeProperTime (dCLM z))) z₀ := h_scal_ana0
    let f_explicit : (Fin 2 → Fin 4 → ℂ) → ℂ := fun z =>
      ∑ γ : Fin 2 → ι,
        (∏ i : Fin 2, MvPolynomial.eval
          (Sum.elim
            (fun rs => (-(Complex.I / tubeProperTime (dCLM z))) *
              vec_to_spinor (dCLM z) rs.1 rs.2)
            (fun rs => (1 : Matrix (Fin 2) (Fin 2) ℂ) rs.1 rs.2))
          (R.polynomial (α i) (γ i)).choose) *
          osTwoPointRestH hOS hcluster γ (tubeProperTime (dCLM z))
    have h_poly_ana : ∀ P : MvPolynomial PolyVar ℂ,
        AnalyticAt ℂ (fun z : Fin 2 → Fin 4 → ℂ =>
          MvPolynomial.eval
            (Sum.elim
              (fun rs => (-(Complex.I / tubeProperTime (dCLM z))) *
                vec_to_spinor (dCLM z) rs.1 rs.2)
              (fun rs => (1 : Matrix (Fin 2) (Fin 2) ℂ) rs.1 rs.2)) P) z₀ := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ => a) z₀)
      | add P Q ihP ihQ =>
        have h_eq :
            (fun z : Fin 2 → Fin 4 → ℂ =>
              MvPolynomial.eval
                (Sum.elim
                  (fun rs => (-(Complex.I / tubeProperTime (dCLM z))) *
                    vec_to_spinor (dCLM z) rs.1 rs.2)
                  (fun rs => (1 : Matrix (Fin 2) (Fin 2) ℂ) rs.1 rs.2)) (P + Q)) =
              (fun z : Fin 2 → Fin 4 → ℂ =>
                MvPolynomial.eval
                  (Sum.elim
                    (fun rs => (-(Complex.I / tubeProperTime (dCLM z))) *
                      vec_to_spinor (dCLM z) rs.1 rs.2)
                    (fun rs => (1 : Matrix (Fin 2) (Fin 2) ℂ) rs.1 rs.2)) P) +
                (fun z : Fin 2 → Fin 4 → ℂ =>
                  MvPolynomial.eval
                    (Sum.elim
                      (fun rs => (-(Complex.I / tubeProperTime (dCLM z))) *
                        vec_to_spinor (dCLM z) rs.1 rs.2)
                      (fun rs => (1 : Matrix (Fin 2) (Fin 2) ℂ) rs.1 rs.2)) Q) :=
          funext fun _ => map_add _ P Q
        rw [h_eq]
        exact ihP.add ihQ
      | mul_X P v ihP =>
        simp only [map_mul, MvPolynomial.eval_X]
        refine ihP.mul ?_
        rcases v with ⟨r, s⟩ | ⟨r, s⟩
        · have hvts := (analyticAt_vec_to_spinor_entry r s ζ₀).comp (dCLM.analyticAt z₀)
          exact h_scal_ana.mul hvts
        · exact analyticAt_const
    have hf_ana : AnalyticAt ℂ f_explicit z₀ := by
      have h_sum : ∀ s : Finset (Fin 2 → ι),
          AnalyticAt ℂ (fun z : Fin 2 → Fin 4 → ℂ =>
            ∑ γ ∈ s,
              (∏ i : Fin 2, MvPolynomial.eval
                (Sum.elim
                  (fun rs => (-(Complex.I / tubeProperTime (dCLM z))) *
                    vec_to_spinor (dCLM z) rs.1 rs.2)
                  (fun rs => (1 : Matrix (Fin 2) (Fin 2) ℂ) rs.1 rs.2))
                (R.polynomial (α i) (γ i)).choose) *
                osTwoPointRestH hOS hcluster γ (tubeProperTime (dCLM z))) z₀ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ => (0 : ℂ)) z₀)
        | insert γ s hγ ih =>
          simp only [Finset.sum_insert hγ]
          have h_prod : AnalyticAt ℂ (fun z : Fin 2 → Fin 4 → ℂ =>
              ∏ i : Fin 2, MvPolynomial.eval
                (Sum.elim
                  (fun rs => (-(Complex.I / tubeProperTime (dCLM z))) *
                    vec_to_spinor (dCLM z) rs.1 rs.2)
                  (fun rs => (1 : Matrix (Fin 2) (Fin 2) ℂ) rs.1 rs.2))
                (R.polynomial (α i) (γ i)).choose) z₀ := by
            simp only [Fin.prod_univ_two]
            exact (h_poly_ana _).mul (h_poly_ana _)
          have h_rest : AnalyticAt ℂ (fun z : Fin 2 → Fin 4 → ℂ =>
              osTwoPointRestH hOS hcluster γ (tubeProperTime (dCLM z))) z₀ := by
            have h_open_re : IsOpen { s : ℂ | 0 < s.re } :=
              isOpen_lt continuous_const Complex.continuous_re
            have h_rest_nhd := (h_open_re.analyticOn_iff_analyticOnNhd.mp
              (analyticOn_osTwoPointRestH hOS hcluster γ)) (tubeProperTime ζ₀) hτ₀_re
            have h_rest_tau :
                AnalyticAt ℂ (osTwoPointRestH hOS hcluster γ ∘ tubeProperTime) (dCLM z₀) :=
              h_rest_nhd.comp (analyticAt_tubeProperTime hz₀_cone)
            have h_rest_comp := h_rest_tau.comp (dCLM.analyticAt z₀)
            exact h_rest_comp
          exact (h_prod.mul h_rest).add ih
      exact h_sum Finset.univ
    have h_ev : osTwoPointTruncH hOS hcluster 2 α =ᶠ[𝓝 z₀] f_explicit := by
      filter_upwards [(forward_tube_n_isOpen 2).mem_nhds hz₀] with z hz
      have hz_cone := sub_two_im_mem_forward_light_cone hz
      rw [osTwoPointTruncH_two_of_mem hOS hcluster α hz_cone]
      dsimp [f_explicit, dCLM]
      simp only [Matrix.mulVec, dotProduct, repTensorHom, MonoidHom.coe_mk]
      refine Finset.sum_congr rfl fun γ _ => ?_
      refine congrArg
        (· * osTwoPointRestH hOS hcluster γ (tubeProperTime (z 1 - z 0))) ?_
      change (∏ i : Fin 2, R.σ (tubeSpinorBoost (z 1 - z 0) hz_cone, 1) (α i) (γ i)) = _
      refine Finset.prod_congr (M := ℂ) rfl fun i _ => ?_
      have h_poly_spec := (R.polynomial (α i) (γ i)).choose_spec
        (tubeSpinorBoost (z 1 - z 0) hz_cone, 1)
      rw [h_poly_spec]
      rfl
    exact hf_ana.congr h_ev.symm
  | m + 3 => exact analyticAt_const

lemma inv_coneGap_le_tubeGapFactor {n : ℕ} {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n)
    (i : Fin n) (hi : i.val + 1 < n) :
    (coneGap (diff_im n z i hi))⁻¹ ≤ tubeGapFactor n z := by
  let j₀ : Fin (n - 1) := ⟨i.val, by omega⟩
  have h1 : (coneGap (diff_im n z i hi))⁻¹ ≤
      1 + (coneGap (diff_im n z ⟨j₀.val, fin_sub_one_lt j₀⟩ (fin_sub_one_succ_lt j₀)))⁻¹ := by
    have h_eq : diff_im n z ⟨j₀.val, fin_sub_one_lt j₀⟩ (fin_sub_one_succ_lt j₀) =
        diff_im n z i hi := by
      ext μ
      simp [diff_im, diff_z, j₀]
    rw [h_eq]
    linarith
  refine h1.trans ?_
  unfold tubeGapFactor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hf_ge1 : ∀ j ∈ Finset.univ.erase j₀,
      1 ≤ 1 + (coneGap (diff_im n z ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j)))⁻¹ := by
    intro j _
    have hg := coneGap_pos
      (diff_im n z ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j))
      (hz ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j))
    linarith [inv_nonneg.mpr hg.le]
  have h_prod := one_le_prod_real (Finset.univ.erase j₀) _ hf_ge1
  have h_j0_nn :
      0 ≤ 1 + (coneGap (diff_im n z ⟨j₀.val, fin_sub_one_lt j₀⟩ (fin_sub_one_succ_lt j₀)))⁻¹ := by
    have hg := coneGap_pos
      (diff_im n z ⟨j₀.val, fin_sub_one_lt j₀⟩ (fin_sub_one_succ_lt j₀))
      (hz ⟨j₀.val, fin_sub_one_lt j₀⟩ (fin_sub_one_succ_lt j₀))
    linarith [inv_nonneg.mpr hg.le]
  nlinarith

theorem ostubeGrowthBound_osTwoPointTruncH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hpow : OSPositiveTimeTwoPointPowerBound 𝒮) :
    OSTubeGrowthBound (osTwoPointTruncH hOS hcluster) := by
  intro n α
  match n with
  | 0 =>
    refine ⟨‖𝒮 0 α 0‖, 0, 0, norm_nonneg _, fun z _ => ?_⟩
    simp [osTwoPointTruncH]
  | 1 =>
    refine ⟨‖𝒮 1 α 0‖, 0, 0, norm_nonneg _, fun z _ => ?_⟩
    simp [osTwoPointTruncH]
  | 2 =>
    rcases norm_osTwoPointRestH_le_of_powerBound hOS hcluster hpow with ⟨C_r, K_r, hCr_nn, h_rest⟩
    have h_poly_ex : ∀ γ : Fin 2 → ι,
        ∃ (C_p : ℝ) (K_p : ℕ), 0 ≤ C_p ∧
          ∀ p : SL2C × SL2C,
            ‖repTensorHom R 2 p α γ‖ ≤ C_p * (1 + sl2cPairEntrySum p) ^ K_p := by
      intro γ
      rcases isPoly_repTensorHom_entry R 2 α γ with ⟨P, hP⟩
      rcases norm_mvPolynomial_eval_polyPt_le P with ⟨C_p, K_p, hCp_nn, hP_bd⟩
      exact ⟨C_p, K_p, hCp_nn, fun p => by
        have heq := hP p
        dsimp only at heq
        rw [heq]
        exact hP_bd p⟩
    let C_p : (Fin 2 → ι) → ℝ := fun γ => (h_poly_ex γ).choose
    let K_p : (Fin 2 → ι) → ℕ := fun γ => (h_poly_ex γ).choose_spec.choose
    have hCp_nn : ∀ γ, 0 ≤ C_p γ := fun γ => (h_poly_ex γ).choose_spec.choose_spec.1
    have hCp_bd : ∀ γ p, ‖repTensorHom R 2 p α γ‖ ≤ C_p γ * (1 + sl2cPairEntrySum p) ^ K_p γ :=
      fun γ => (h_poly_ex γ).choose_spec.choose_spec.2
    let K_max : ℕ := Finset.univ.sup K_p
    let C_sum : ℝ := ∑ γ : Fin 2 → ι, C_p γ
    have hCsum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun γ _ => hCp_nn γ
    refine ⟨C_sum * C_r * 20 ^ K_max * 10 ^ K_r, K_max + K_r, K_max + K_r, by positivity,
      fun z hz => ?_⟩
    have hz_cone := sub_two_im_mem_forward_light_cone hz
    let ζ : Fin 4 → ℂ := z 1 - z 0
    have hζ_norm0 : ‖ζ‖ ≤ 2 * ‖z‖ := by
      have h0 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
      have h1 : ‖z 1‖ ≤ ‖z‖ := norm_le_pi_norm z 1
      have h_sub : ‖ζ‖ ≤ ‖z 1‖ + ‖z 0‖ := norm_sub_le (z 1) (z 0)
      linarith
    have hζ_norm : ‖ζ‖ ≤ 2 * (1 + ‖z‖) := by linarith
    have h_gap_le : (coneGap (fun μ => (ζ μ).im))⁻¹ ≤ tubeGapFactor 2 z := by
      rw [← diff_im_two_zero_eq z]
      exact inv_coneGap_le_tubeGapFactor hz 0 (by decide)
    have hτ_re_pos : 0 < (tubeProperTime ζ).re := re_tubeProperTime_pos hz_cone
    have h_re_inv : ((tubeProperTime ζ).re)⁻¹ ≤ tubeGapFactor 2 z := by
      have h1 := inv_anti₀ (coneGap_pos _ hz_cone) (coneGap_le_re_tubeProperTime hz_cone)
      exact h1.trans h_gap_le
    have h_tau_inv : ‖tubeProperTime ζ‖⁻¹ ≤ tubeGapFactor 2 z := by
      have h1 := inv_anti₀ hτ_re_pos (Complex.re_le_norm (tubeProperTime ζ))
      exact h1.trans h_re_inv
    have h_tau_one : 1 + ‖tubeProperTime ζ‖ ≤ 5 * (1 + ‖z‖) := by
      have h1 := norm_tubeProperTime_le ζ
      have hz_nn := norm_nonneg z
      linarith
    have h_gap_ge1 : 1 ≤ tubeGapFactor 2 z := one_le_tubeGapFactor hz
    have h_vts_entry : ∀ r s : Fin 2, ‖vec_to_spinor ζ r s‖ ≤ 2 * ‖ζ‖ := by
      intro r s
      have hc : ∀ μ : Fin 4, ‖ζ μ‖ ≤ ‖ζ‖ := fun μ => norm_le_pi_norm ζ μ
      fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one]
      · dsimp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
        simp only [mul_one, mul_zero, add_zero]
        exact (norm_add_le _ _).trans (by linarith [hc 0, hc 3])
      · have h_eq : vec_to_spinor ζ 0 1 = ζ 1 - Complex.I * ζ 2 := by
          simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
          ring
        rw [h_eq]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        linarith [hc 1, hc 2]
      · have h_eq : vec_to_spinor ζ 1 0 = ζ 1 + Complex.I * ζ 2 := by
          simp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
          ring
        rw [h_eq]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        linarith [hc 1, hc 2]
      · dsimp [vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
        simp only [mul_one, mul_zero, mul_neg, add_zero]
        exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [hc 0, hc 3])
    let p_boost : SL2C × SL2C := (tubeSpinorBoost ζ hz_cone, 1)
    have h_entry_sum : 1 + sl2cPairEntrySum p_boost ≤ 20 * (1 + ‖z‖) * tubeGapFactor 2 z := by
      have h_b_entry : ∀ r s : Fin 2,
          ‖(tubeSpinorBoost ζ hz_cone).1 r s‖ ≤ 4 * (1 + ‖z‖) * tubeGapFactor 2 z := by
        intro r s
        change ‖(-(Complex.I / tubeProperTime ζ)) * vec_to_spinor ζ r s‖ ≤ _
        rw [norm_mul, norm_neg, norm_div, Complex.norm_I, one_div]
        calc ‖tubeProperTime ζ‖⁻¹ * ‖vec_to_spinor ζ r s‖
            ≤ tubeGapFactor 2 z * (2 * (2 * (1 + ‖z‖))) :=
              mul_le_mul h_tau_inv
                ((h_vts_entry r s).trans (mul_le_mul_of_nonneg_left hζ_norm zero_le_two))
                (norm_nonneg _) (by linarith)
          _ = 4 * (1 + ‖z‖) * tubeGapFactor 2 z := by ring
      have h_1_sum : (∑ r : Fin 2, ∑ s : Fin 2, ‖(1 : SL2C).1 r s‖) = 2 := by
        simp [Fin.sum_univ_two]
        norm_num
      have h_sum_split : sl2cPairEntrySum p_boost =
          (∑ r : Fin 2, ∑ s : Fin 2, ‖(tubeSpinorBoost ζ hz_cone).1 r s‖) +
            (∑ r : Fin 2, ∑ s : Fin 2, ‖(1 : SL2C).1 r s‖) := by
        dsimp [sl2cPairEntrySum, p_boost]
        simp_rw [Finset.sum_add_distrib]
      have h_b_sum : (∑ r : Fin 2, ∑ s : Fin 2, ‖(tubeSpinorBoost ζ hz_cone).1 r s‖) ≤
          16 * (1 + ‖z‖) * tubeGapFactor 2 z := by
        have h00 := h_b_entry 0 0
        have h01 := h_b_entry 0 1
        have h10 := h_b_entry 1 0
        have h11 := h_b_entry 1 1
        simp only [Fin.sum_univ_two]
        linarith
      rw [h_sum_split, h_1_sum]
      have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith
    rw [osTwoPointTruncH_two_of_mem hOS hcluster α hz_cone]
    simp only [Matrix.mulVec, dotProduct]
    have h_term : ∀ γ : Fin 2 → ι,
        ‖repTensorHom R 2 p_boost α γ * osTwoPointRestH hOS hcluster γ (tubeProperTime ζ)‖ ≤
          C_p γ * (C_r * 20 ^ K_max * 10 ^ K_r *
            (1 + ‖z‖) ^ (K_max + K_r) * (tubeGapFactor 2 z) ^ (K_max + K_r)) := by
      intro γ
      rw [norm_mul]
      have h_K_le : K_p γ ≤ K_max := Finset.le_sup (f := K_p) (Finset.mem_univ γ)
      have h_poly_γ : ‖repTensorHom R 2 p_boost α γ‖ ≤
          C_p γ * (20 ^ K_max * (1 + ‖z‖) ^ K_max * (tubeGapFactor 2 z) ^ K_max) := by
        have h1 := hCp_bd γ p_boost
        have h_b1 : 1 ≤ 1 + sl2cPairEntrySum p_boost := by
          linarith [sl2cPairEntrySum_nonneg p_boost]
        have h2 := pow_le_pow_right₀ h_b1 h_K_le
        have h3 : (1 + sl2cPairEntrySum p_boost) ^ K_max ≤
            (20 * (1 + ‖z‖) * tubeGapFactor 2 z) ^ K_max :=
          pow_le_pow_left₀ (by linarith) h_entry_sum K_max
        calc ‖repTensorHom R 2 p_boost α γ‖
            ≤ C_p γ * (1 + sl2cPairEntrySum p_boost) ^ K_p γ := h1
          _ ≤ C_p γ * (20 * (1 + ‖z‖) * tubeGapFactor 2 z) ^ K_max :=
              mul_le_mul_of_nonneg_left (h2.trans h3) (hCp_nn γ)
          _ = C_p γ * (20 ^ K_max * (1 + ‖z‖) ^ K_max * (tubeGapFactor 2 z) ^ K_max) := by
              rw [mul_pow, mul_pow]
      have h_rest_γ : ‖osTwoPointRestH hOS hcluster γ (tubeProperTime ζ)‖ ≤
          C_r * 10 ^ K_r * (1 + ‖z‖) ^ K_r * (tubeGapFactor 2 z) ^ K_r := by
        have h1 := h_rest γ hτ_re_pos
        have h_p1 : (1 + ‖tubeProperTime ζ‖) ^ K_r ≤ 5 ^ K_r * (1 + ‖z‖) ^ K_r := by
          calc (1 + ‖tubeProperTime ζ‖) ^ K_r
              ≤ (5 * (1 + ‖z‖)) ^ K_r := pow_le_pow_left₀ (by positivity) h_tau_one K_r
            _ = 5 ^ K_r * (1 + ‖z‖) ^ K_r := mul_pow _ _ _
        have h_p2 : (1 + ((tubeProperTime ζ).re)⁻¹) ^ K_r ≤
            2 ^ K_r * (tubeGapFactor 2 z) ^ K_r := by
          calc (1 + ((tubeProperTime ζ).re)⁻¹) ^ K_r
              ≤ (2 * tubeGapFactor 2 z) ^ K_r :=
                pow_le_pow_left₀ (by positivity) (by linarith) K_r
            _ = 2 ^ K_r * (tubeGapFactor 2 z) ^ K_r := mul_pow _ _ _
        have h_prod :
            (1 + ‖tubeProperTime ζ‖) ^ K_r * (1 + ((tubeProperTime ζ).re)⁻¹) ^ K_r ≤
              10 ^ K_r * (1 + ‖z‖) ^ K_r * (tubeGapFactor 2 z) ^ K_r := by
          calc (1 + ‖tubeProperTime ζ‖) ^ K_r * (1 + ((tubeProperTime ζ).re)⁻¹) ^ K_r
              ≤ (5 ^ K_r * (1 + ‖z‖) ^ K_r) * (2 ^ K_r * (tubeGapFactor 2 z) ^ K_r) :=
                mul_le_mul h_p1 h_p2 (by positivity) (by positivity)
            _ = (5 * 2) ^ K_r * (1 + ‖z‖) ^ K_r * (tubeGapFactor 2 z) ^ K_r := by
                rw [mul_pow]
                ring
            _ = 10 ^ K_r * (1 + ‖z‖) ^ K_r * (tubeGapFactor 2 z) ^ K_r := by norm_num
        calc ‖osTwoPointRestH hOS hcluster γ (tubeProperTime ζ)‖
            ≤ C_r * (1 + ‖tubeProperTime ζ‖) ^ K_r *
                (1 + ((tubeProperTime ζ).re)⁻¹) ^ K_r := h1
          _ = C_r * ((1 + ‖tubeProperTime ζ‖) ^ K_r *
                (1 + ((tubeProperTime ζ).re)⁻¹) ^ K_r) := mul_assoc _ _ _
          _ ≤ C_r * (10 ^ K_r * (1 + ‖z‖) ^ K_r * (tubeGapFactor 2 z) ^ K_r) :=
              mul_le_mul_of_nonneg_left h_prod hCr_nn
          _ = C_r * 10 ^ K_r * (1 + ‖z‖) ^ K_r * (tubeGapFactor 2 z) ^ K_r := by ring
      have h_gap_nn : 0 ≤ tubeGapFactor 2 z := by linarith
      have h_cp_nn : 0 ≤ C_p γ := hCp_nn γ
      calc ‖repTensorHom R 2 p_boost α γ‖ *
              ‖osTwoPointRestH hOS hcluster γ (tubeProperTime ζ)‖
          ≤ (C_p γ * (20 ^ K_max * (1 + ‖z‖) ^ K_max * (tubeGapFactor 2 z) ^ K_max)) *
              (C_r * 10 ^ K_r * (1 + ‖z‖) ^ K_r * (tubeGapFactor 2 z) ^ K_r) :=
            mul_le_mul h_poly_γ h_rest_γ (norm_nonneg _) (by positivity)
        _ = C_p γ * (C_r * 20 ^ K_max * 10 ^ K_r *
              ((1 + ‖z‖) ^ K_max * (1 + ‖z‖) ^ K_r) *
              ((tubeGapFactor 2 z) ^ K_max * (tubeGapFactor 2 z) ^ K_r)) := by ring
        _ = C_p γ * (C_r * 20 ^ K_max * 10 ^ K_r *
              (1 + ‖z‖) ^ (K_max + K_r) * (tubeGapFactor 2 z) ^ (K_max + K_r)) := by
            rw [← pow_add, ← pow_add]
    calc ‖∑ γ : Fin 2 → ι,
            repTensorHom R 2 p_boost α γ * osTwoPointRestH hOS hcluster γ (tubeProperTime ζ)‖
        ≤ ∑ γ : Fin 2 → ι,
            ‖repTensorHom R 2 p_boost α γ * osTwoPointRestH hOS hcluster γ (tubeProperTime ζ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ γ : Fin 2 → ι,
            C_p γ * (C_r * 20 ^ K_max * 10 ^ K_r *
              (1 + ‖z‖) ^ (K_max + K_r) * (tubeGapFactor 2 z) ^ (K_max + K_r)) :=
          Finset.sum_le_sum fun γ _ => h_term γ
      _ = C_sum * C_r * 20 ^ K_max * 10 ^ K_r *
            (1 + ‖z‖) ^ (K_max + K_r) * (tubeGapFactor 2 z) ^ (K_max + K_r) := by
          rw [← Finset.sum_mul]
          dsimp [C_sum]
          ring
  | m + 3 =>
    refine ⟨0, 0, 0, le_rfl, fun z _ => ?_⟩
    simp [osTwoPointTruncH]

theorem osTwoPointTruncH_sl2c_covariant
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (n : ℕ) (A B : SL2C) (z : Fin n → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n)
    (hz' : spinorPhi (A, B) • z ∈ forward_tube_n n)
    (α : Fin n → ι) :
    osTwoPointTruncH hOS hcluster n α (spinorPhi (A, B) • z) =
      ∑ β : Fin n → ι,
        (∏ i : Fin n, R.σ (A, B) (α i) (β i)) * osTwoPointTruncH hOS hcluster n β z := by
  change osTwoPointTruncH hOS hcluster n α (spinorPhi (A, B) • z) =
    (repTensorHom R n (A, B) *ᵥ fun β => osTwoPointTruncH hOS hcluster n β z) α
  match n with
  | 0 =>
    have h1 : repTensorHom R 0 (A, B) = 1 := by
      ext u w
      have huw : u = w := funext fun i => Fin.elim0 i
      subst huw
      change (∏ i : Fin 0, R.σ (A, B) (u i) (u i)) =
        (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) u u
      simp
    dsimp [osTwoPointTruncH]
    rw [h1, Matrix.one_mulVec]
  | 1 =>
    dsimp [osTwoPointTruncH]
    exact congrFun (osOnePoint_sl2c_covariant hOS A B).symm α
  | 2 =>
    let z' : Fin 2 → Fin 4 → ℂ := spinorPhi (A, B) • z
    let ζ : Fin 4 → ℂ := z 1 - z 0
    let ζ' : Fin 4 → ℂ := z' 1 - z' 0
    have hz_cone : (fun μ => (ζ μ).im) ∈ forward_light_cone :=
      sub_two_im_mem_forward_light_cone hz
    have hz'_cone : (fun μ => (ζ' μ).im) ∈ forward_light_cone :=
      sub_two_im_mem_forward_light_cone hz'
    have hζ'_act : vec_to_spinor ζ' = A.1 * vec_to_spinor ζ * B.1ᵀ := by
      have h_sub : ζ' = (spinorPhi_matrix A B).mulVec ζ := by
        change (spinorPhi_matrix A B).mulVec (z 1) - (spinorPhi_matrix A B).mulVec (z 0) = _
        exact (Matrix.mulVec_sub (spinorPhi_matrix A B) (z 1) (z 0)).symm
      rw [h_sub, spinorPhi_matrix_mulVec]
      dsimp [spinor_action]
      exact vec_to_spinor_right_inv _
    have h_det_eq : ∀ w : Fin 4 → ℂ, negMinkowskiSqC w = -(vec_to_spinor w).det := by
      intro w
      rw [vec_to_spinor_det]
      dsimp [negMinkowskiSqC, minkowskiInnerC]
      ring
    have h_neg_sq : negMinkowskiSqC ζ' = negMinkowskiSqC ζ := by
      rw [h_det_eq ζ', h_det_eq ζ, hζ'_act, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, A.2, B.2, one_mul, mul_one]
    have h_tau : tubeProperTime ζ' = tubeProperTime ζ := by
      unfold tubeProperTime
      rw [h_neg_sq]
    have h_boost_mul :
        tubeSpinorBoost ζ' hz'_cone * contragredientSL2C B =
          A * tubeSpinorBoost ζ hz_cone := by
      apply Subtype.ext
      change (tubeSpinorBoost ζ' hz'_cone).1 * (contragredientSL2C B).1 =
        A.1 * (tubeSpinorBoost ζ hz_cone).1
      have h_c_val : (contragredientSL2C B).1 = (B⁻¹).1ᵀ := rfl
      have h_b1 : (tubeSpinorBoost ζ' hz'_cone).1 =
          (-(Complex.I / tubeProperTime ζ')) • vec_to_spinor ζ' := rfl
      have h_b2 : (tubeSpinorBoost ζ hz_cone).1 =
          (-(Complex.I / tubeProperTime ζ)) • vec_to_spinor ζ := rfl
      have hB : B.1ᵀ * (B⁻¹).1ᵀ = 1 := by
        rw [← Matrix.transpose_mul]
        have hinv : (B⁻¹).1 * B.1 = 1 := congrArg Subtype.val (inv_mul_cancel B)
        rw [hinv, Matrix.transpose_one]
      rw [h_b1, h_b2, h_c_val, h_tau, hζ'_act, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc, hB, Matrix.mul_one]
    let C₀ : SL2C := (contragredientSL2C B)⁻¹
    have h_boost_eq : tubeSpinorBoost ζ' hz'_cone = A * tubeSpinorBoost ζ hz_cone * C₀ :=
      eq_mul_inv_of_mul_eq h_boost_mul
    have hC₀_contra : contragredientSL2C C₀ = B⁻¹ := by
      dsimp [C₀]
      rw [map_inv, contragredientSL2C_involutive]
    have h_pair : (tubeSpinorBoost ζ' hz'_cone, (1 : SL2C)) =
        (A, B) * ((tubeSpinorBoost ζ hz_cone, (1 : SL2C)) * (C₀, contragredientSL2C C₀)) := by
      refine Prod.ext ?_ ?_
      · change tubeSpinorBoost ζ' hz'_cone = A * (tubeSpinorBoost ζ hz_cone * C₀)
        rw [h_boost_eq, mul_assoc]
      · change (1 : SL2C) = B * (1 * contragredientSL2C C₀)
        rw [hC₀_contra, one_mul, mul_inv_cancel]
    rw [osTwoPointTruncH_two_of_mem hOS hcluster α hz'_cone]
    change (repTensorHom R 2 (tubeSpinorBoost ζ' hz'_cone, 1) *ᵥ
      fun γ => osTwoPointRestH hOS hcluster γ (tubeProperTime ζ')) α = _
    have h_rhs_fn :
        (fun β => osTwoPointTruncH hOS hcluster 2 β z) =
          repTensorHom R 2 (tubeSpinorBoost ζ hz_cone, 1) *ᵥ
            fun γ => osTwoPointRestH hOS hcluster γ (tubeProperTime ζ) :=
      funext fun β => osTwoPointTruncH_two_of_mem hOS hcluster β hz_cone
    rw [h_rhs_fn]
    simp_rw [h_tau]
    rw [h_pair, map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      osTwoPointRestH_stabilizer hOS hcluster C₀ (re_tubeProperTime_pos hz_cone)]
  | m + 3 =>
    have h0 : (fun β : Fin (m + 3) → ι => osTwoPointTruncH hOS hcluster (m + 3) β z) = 0 := rfl
    rw [h0, Matrix.mulVec_zero]
    rfl

theorem tubeCovariant_osTwoPointTruncH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hpow : OSPositiveTimeTwoPointPowerBound 𝒮) :
    TubeCovariant R
      (vladimirovFromTubeExtension
        (analyticOn_osTwoPointTruncH hOS hcluster)
        (ostubeGrowthBound_osTwoPointTruncH hOS hcluster hpow)) := by
  intro n A z hz hz' α
  exact osTwoPointTruncH_sl2c_covariant hOS hcluster n A (sl2c_conj A) z hz hz' α

private lemma osTwoPointTruncH_wickEmbedN_euclidTimeVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (β : Fin 2 → ι) {r : ℝ} (hr : 0 < r) :
    osTwoPointTruncH hOS hcluster 2 β (wickEmbedN 2 ![0, euclidTimeVec r]) =
      𝒮 2 β ![0, euclidTimeVec r] := by
  let x_r : Fin 2 → Fin 4 → ℝ := ![0, euclidTimeVec r]
  have hx_r : x_r ∈ orderedEuclidN 2 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [x_r, euclidTimeVec] using hr
  have hz_r : wickEmbedN 2 x_r ∈ forward_tube_n 2 :=
    wickEmbedN_mem_forward_tube_n 2 hx_r
  have hz_cone := sub_two_im_mem_forward_light_cone hz_r
  have h_diff_r : wickEmbedN 2 x_r 1 - wickEmbedN 2 x_r 0 = wickEmbed (euclidTimeVec r) := by
    ext μ
    simp [wickEmbedN, x_r, wickEmbed]
  let ζ_r : Fin 4 → ℂ := wickEmbed (euclidTimeVec r)
  have hζ_cone : (fun μ => (ζ_r μ).im) ∈ forward_light_cone := by
    rwa [h_diff_r] at hz_cone
  have h_neg_sq : negMinkowskiSqC ζ_r = (r : ℂ) ^ 2 := by
    dsimp [negMinkowskiSqC, minkowskiInnerC, ζ_r]
    simp only [wickEmbed, euclidTimeVec, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      Complex.ofReal_zero, mul_zero, sub_zero]
    calc -((r : ℂ) * Complex.I * ((r : ℂ) * Complex.I))
        = -(Complex.I ^ 2) * (r : ℂ) ^ 2 := by ring
      _ = (r : ℂ) ^ 2 := by
          rw [Complex.I_sq]
          ring
  have h_tau_r : tubeProperTime ζ_r = (r : ℂ) := by
    have hsq : tubeProperTime ζ_r ^ 2 = (r : ℂ) ^ 2 :=
      (tubeProperTime_sq hζ_cone).trans h_neg_sq
    have hfac : (tubeProperTime ζ_r - (r : ℂ)) * (tubeProperTime ζ_r + (r : ℂ)) = 0 := by
      linear_combination hsq
    have hsum_ne : tubeProperTime ζ_r + (r : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [re_tubeProperTime_pos hζ_cone]
    rcases mul_eq_zero.mp hfac with hsub | hsum
    · exact sub_eq_zero.mp hsub
    · exact False.elim (hsum_ne hsum)
  have h_boost_one : tubeSpinorBoost ζ_r hζ_cone = 1 := by
    apply Subtype.ext
    change (-(Complex.I / tubeProperTime ζ_r)) • vec_to_spinor ζ_r = 1
    rw [h_tau_r, vec_to_spinor_wickEmbed_euclidTimeVec, smul_smul]
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hc : -(Complex.I / (r : ℂ)) * (Complex.I * (r : ℂ)) = 1 := by
      field_simp [hr_c]
      rw [Complex.I_sq]
      ring
    rw [hc, one_smul]
  rw [osTwoPointTruncH_two_of_mem hOS hcluster β hz_cone]
  have h_boost_eq :
      tubeSpinorBoost (wickEmbedN 2 x_r 1 - wickEmbedN 2 x_r 0) hz_cone =
        tubeSpinorBoost ζ_r hζ_cone := by
    apply Subtype.ext
    change (-(Complex.I / tubeProperTime (wickEmbedN 2 x_r 1 - wickEmbedN 2 x_r 0))) •
        vec_to_spinor (wickEmbedN 2 x_r 1 - wickEmbedN 2 x_r 0) =
      (-(Complex.I / tubeProperTime ζ_r)) • vec_to_spinor ζ_r
    rw [h_diff_r]
  have h_mat :
      repTensorHom R 2
        (tubeSpinorBoost (wickEmbedN 2 x_r 1 - wickEmbedN 2 x_r 0) hz_cone, 1) =
      repTensorHom R 2 (tubeSpinorBoost ζ_r hζ_cone, 1) :=
    congrArg (fun b : SL2C => repTensorHom R 2 (b, 1)) h_boost_eq
  have h_rest_eq :
      (fun γ => osTwoPointRestH hOS hcluster γ
        (tubeProperTime (wickEmbedN 2 x_r 1 - wickEmbedN 2 x_r 0))) =
      (fun γ => osTwoPointRestH hOS hcluster γ (tubeProperTime ζ_r)) := by
    ext γ
    rw [h_diff_r]
  have h_eq_rhs :
      (repTensorHom R 2
        (tubeSpinorBoost (wickEmbedN 2 x_r 1 - wickEmbedN 2 x_r 0) hz_cone, 1) *ᵥ
        fun γ => osTwoPointRestH hOS hcluster γ
          (tubeProperTime (wickEmbedN 2 x_r 1 - wickEmbedN 2 x_r 0))) =
      (repTensorHom R 2 (tubeSpinorBoost ζ_r hζ_cone, 1) *ᵥ
        fun γ => osTwoPointRestH hOS hcluster γ (tubeProperTime ζ_r)) :=
    congrArg₂ (· *ᵥ ·) h_mat h_rest_eq
  rw [h_eq_rhs, h_boost_one]
  have h_one_pair : ((1 : SL2C), (1 : SL2C)) = (1 : SL2C × SL2C) := rfl
  rw [h_one_pair, map_one, Matrix.one_mulVec, h_tau_r]
  exact osTwoPointRestH_real_eq hOS hcluster β hr

theorem schwinger_eq_osTwoPointTruncH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    {n : ℕ} (hn : n ≤ 2) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) :
    𝒮 n α x = osTwoPointTruncH hOS hcluster n α (wickEmbedN n x) := by
  match n with
  | 0 =>
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0]
    rfl
  | 1 =>
    have hx_shift : x = fun i => (0 : Fin 1 → Fin 4 → ℝ) i + x 0 := by
      ext i μ
      fin_cases i
      simp
    rw [hx_shift, hOS.os1_translation 1 α 0 (fun _ hi => by omega) (x 0)]
    rfl
  | 2 =>
    let v : Fin 4 → ℝ := x 1 - x 0
    have hv0 : 0 < v 0 := by
      simpa [v] using hx 0 (by decide)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h := congrFun h0 0
      simp only [Pi.zero_apply] at h
      linarith
    have hv_pos : 0 < euclidInner v v :=
      lt_of_le_of_ne (euclidInner_self_nonneg v)
        (Ne.symm ((euclidInner_self_eq_zero_iff v).not.mpr hv_ne))
    let r : ℝ := Real.sqrt (euclidInner v v)
    have hr : 0 < r := Real.sqrt_pos.mpr hv_pos
    let U : SU2 := alignPosTimeSU2 v
    have h_align : euclidRotApply U 1 v = euclidTimeVec r := by
      rw [euclidRotApply_alignPosTimeSU2]
      ext μ
      fin_cases μ <;> rfl
    have h_inv_apply : euclidRotApply U⁻¹ 1 (euclidTimeVec r) = v := by
      rw [← h_align]
      simpa using euclidRotApply_inv_self U 1 v
    have h_rot_pair : euclidRotN 2 U⁻¹ 1 ![0, euclidTimeVec r] = ![0, v] := by
      ext i μ
      fin_cases i
      · change ((euclidRotOfSU2 U⁻¹ 1).mulVec 0) μ = (0 : Fin 4 → ℝ) μ
        simp
      · change ((euclidRotOfSU2 U⁻¹ 1).mulVec (euclidTimeVec r)) μ = v μ
        rw [euclidRotOfSU2_mulVec, h_inv_apply]
    have h_ord_r : (![0, euclidTimeVec r] : Fin 2 → Fin 4 → ℝ) ∈ orderedEuclidN 2 := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [euclidTimeVec] using hr
    have h_ord_v : (![0, v] : Fin 2 → Fin 4 → ℝ) ∈ orderedEuclidN 2 := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using hv0
    have h_shift_x : x = fun i => (![0, v] : Fin 2 → Fin 4 → ℝ) i + x 0 := by
      ext i μ
      fin_cases i
      · simp
      · simp [v]
    have h_lhs_tr : 𝒮 2 α x = 𝒮 2 α ![0, v] := by
      rw [h_shift_x]
      exact hOS.os1_translation 2 α ![0, v] h_ord_v (x 0)
    have h_rhs_tr :
        osTwoPointTruncH hOS hcluster 2 α (wickEmbedN 2 x) =
          osTwoPointTruncH hOS hcluster 2 α (wickEmbedN 2 ![0, v]) := by
      have h_diff_eq :
          wickEmbedN 2 x 1 - wickEmbedN 2 x 0 =
            wickEmbedN 2 ![0, v] 1 - wickEmbedN 2 ![0, v] 0 := by
        ext μ
        fin_cases μ
        · simp [wickEmbedN, wickEmbed, v]; ring
        all_goals simp [wickEmbedN, wickEmbed, v]
      have hz1 := sub_two_im_mem_forward_light_cone (wickEmbedN_mem_forward_tube_n 2 hx)
      have hz2 := sub_two_im_mem_forward_light_cone (wickEmbedN_mem_forward_tube_n 2 h_ord_v)
      rw [osTwoPointTruncH_two_of_mem hOS hcluster α hz1,
        osTwoPointTruncH_two_of_mem hOS hcluster α hz2]
      have h_boost_eq :
          tubeSpinorBoost (wickEmbedN 2 x 1 - wickEmbedN 2 x 0) hz1 =
            tubeSpinorBoost (wickEmbedN 2 ![0, v] 1 - wickEmbedN 2 ![0, v] 0) hz2 := by
        apply Subtype.ext
        change (-(Complex.I / tubeProperTime (wickEmbedN 2 x 1 - wickEmbedN 2 x 0))) •
            vec_to_spinor (wickEmbedN 2 x 1 - wickEmbedN 2 x 0) =
          (-(Complex.I / tubeProperTime
            (wickEmbedN 2 ![0, v] 1 - wickEmbedN 2 ![0, v] 0))) •
            vec_to_spinor (wickEmbedN 2 ![0, v] 1 - wickEmbedN 2 ![0, v] 0)
        rw [h_diff_eq]
      have h_mat :
          repTensorHom R 2
            (tubeSpinorBoost (wickEmbedN 2 x 1 - wickEmbedN 2 x 0) hz1, 1) =
          repTensorHom R 2
            (tubeSpinorBoost (wickEmbedN 2 ![0, v] 1 - wickEmbedN 2 ![0, v] 0) hz2, 1) :=
        congrArg (fun b : SL2C => repTensorHom R 2 (b, 1)) h_boost_eq
      have h_rest_eq :
          (fun γ => osTwoPointRestH hOS hcluster γ
            (tubeProperTime (wickEmbedN 2 x 1 - wickEmbedN 2 x 0))) =
          (fun γ => osTwoPointRestH hOS hcluster γ
            (tubeProperTime (wickEmbedN 2 ![0, v] 1 - wickEmbedN 2 ![0, v] 0))) := by
        ext γ
        rw [h_diff_eq]
      exact congrFun (congrArg₂ (· *ᵥ ·) h_mat h_rest_eq) α
    rw [h_lhs_tr, h_rhs_tr, ← h_rot_pair,
      hOS.os1_rotation 2 U⁻¹ 1 ![0, euclidTimeVec r] h_ord_r (by rwa [h_rot_pair]) α,
      wickEmbedN_euclidRotN,
      osTwoPointTruncH_sl2c_covariant hOS hcluster 2 (su2ToSL2C U⁻¹) (su2ToSL2C 1)
        (wickEmbedN 2 ![0, euclidTimeVec r]) (wickEmbedN_mem_forward_tube_n 2 h_ord_r)
        (by rw [← wickEmbedN_euclidRotN, h_rot_pair]
            exact wickEmbedN_mem_forward_tube_n 2 h_ord_v) α]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [osTwoPointTruncH_wickEmbedN_euclidTimeVec hOS hcluster β hr]
  | m + 3 => omega

noncomputable def osTwoPointTruncSchwinger (𝒮 : SchwingerFamily ι) : SchwingerFamily ι :=
  fun n α x => if n ≤ 2 then 𝒮 n α x else 0

noncomputable def osTwoPointWightmanFamily
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hpow : OSPositiveTimeTwoPointPowerBound 𝒮) :
    WightmanFamily ι :=
  vladimirovFromTubeWightmanFamily
    (analyticOn_osTwoPointTruncH hOS hcluster)
    (ostubeGrowthBound_osTwoPointTruncH hOS hcluster hpow)

noncomputable def osTwoPointExtension
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hpow : OSPositiveTimeTwoPointPowerBound 𝒮) :
    TubeExtension (osTwoPointWightmanFamily hOS hcluster hpow) :=
  vladimirovFromTubeExtension
    (analyticOn_osTwoPointTruncH hOS hcluster)
    (ostubeGrowthBound_osTwoPointTruncH hOS hcluster hpow)

theorem os_two_point_wightman_reconstruction
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hpow : OSPositiveTimeTwoPointPowerBound 𝒮) :
    let W₂ := osTwoPointWightmanFamily hOS hcluster hpow
    let E₂ := osTwoPointExtension hOS hcluster hpow
    (∀ (n : ℕ), n ≤ 2 → ∀ (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E₂ n α x) ∧
    TubeCovariant R E₂ ∧
    TubeTranslationInvariant E₂ ∧
    SpectrumCondition W₂ ∧
    PoincareCovariant R W₂ ∧
    TubePCT η R E₂ ∧
    WeakLocality η W₂ ∧
    PositivityUpTo 1 S W₂ := by
  let h_ana := analyticOn_osTwoPointTruncH hOS hcluster
  let h_growth := ostubeGrowthBound_osTwoPointTruncH hOS hcluster hpow
  let 𝒮_tr := osTwoPointTruncSchwinger 𝒮
  have h_schw_tr : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮_tr n α x = osTwoPointTruncH hOS hcluster n α (wickEmbedN n x) := by
    intro n α x hx
    dsimp [𝒮_tr, osTwoPointTruncSchwinger]
    split_ifs with hn
    · exact schwinger_eq_osTwoPointTruncH hOS hcluster hn α hx
    · match n with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | m + 3 => rfl
  have h_trans_tr : OSTranslationInvariant 𝒮_tr := by
    intro n α x hx a
    dsimp [𝒮_tr, osTwoPointTruncSchwinger]
    split_ifs with hn
    · exact hOS.os1_translation n α x hx a
    · rfl
  have h_sym_tr : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n →
      𝒮_tr n α (-(x ∘ Fin.rev)) =
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * 𝒮_tr n (β ∘ Fin.rev) x := by
    intro n α x hx
    dsimp [𝒮_tr, osTwoPointTruncSchwinger]
    split_ifs with hn
    · exact hOS.os3_symmetry n α x hx
    · simp
  have hcov : TubeCovariant R (osTwoPointExtension hOS hcluster hpow) :=
    tubeCovariant_osTwoPointTruncH hOS hcluster hpow
  have htrans : TubeTranslationInvariant (osTwoPointExtension hOS hcluster hpow) :=
    vladimirovFromTube_tubeTranslationInvariant h_ana h_growth 𝒮_tr h_trans_tr h_schw_tr
  have hspec : SpectrumCondition (osTwoPointWightmanFamily hOS hcluster hpow) :=
    vladimirovFromTube_spectrumCondition h_ana h_growth htrans
  have hP : PoincareCovariant R (osTwoPointWightmanFamily hOS hcluster hpow) :=
    vladimirovFromTube_poincareCovariant R h_ana h_growth 𝒮_tr h_trans_tr h_schw_tr hcov
  have hpct : TubePCT η R (osTwoPointExtension hOS hcluster hpow) :=
    vladimirovFromTube_tubePCT R h_ana h_growth 𝒮_tr h_schw_tr h_sym_tr
  have hwloc : WeakLocality η (osTwoPointWightmanFamily hOS hcluster hpow) :=
    vladimirovFromTube_weakLocality R h_ana h_growth 𝒮_tr h_schw_tr h_sym_tr hcov
  have h_schw_le2 : ∀ (n : ℕ), n ≤ 2 → ∀ (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n →
      𝒮 n α x = schwingerFromTube (osTwoPointExtension hOS hcluster hpow) n α x :=
    fun n hn α _ hx => schwinger_eq_osTwoPointTruncH hOS hcluster hn α hx
  have hpos1 : PositivityUpTo 1 S (osTwoPointWightmanFamily hOS hcluster hpow) :=
    positivityUpTo_of_osAxioms_and_tube 1 hOS (osTwoPointExtension hOS hcluster hpow)
      (fun n hn α x hx => h_schw_le2 n (by omega) α x hx) hspec hP
  exact ⟨h_schw_le2, hcov, htrans, hspec, hP, hpct, hwloc, hpos1⟩

theorem osTwoPointWightmanFamily_eq_of_tubeExtensionData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hpow : OSPositiveTimeTwoPointPowerBound 𝒮)
    (T : OSTubeExtensionData R 𝒮) {n : ℕ} (hn : n ≤ 2) :
    osTwoPointWightmanFamily hOS hcluster hpow n = T.W n := by
  let E₁ := osTwoPointExtension hOS hcluster hpow
  let E₂ := T.E
  have hH_eq : ∀ (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → E₁.H n α z = E₂.H n α z := by
    intro α z hz
    refine analyticOn_forward_tube_eq_of_wickEmbedN_eq n
      (E₁.analytic n α) (E₂.analytic n α) (fun x hx => ?_) hz
    change osTwoPointTruncH hOS hcluster n α (wickEmbedN n x) = T.H n α (wickEmbedN n x)
    rw [← schwinger_eq_osTwoPointTruncH hOS hcluster hn α hx, T.schwinger_eq n α x hx]
  ext α f
  have hv : euclidTimeVec 1 ∈ forward_light_cone := timeUnitVec_mem_forward_light_cone
  have hb₁ := E₁.boundary n α f (euclidTimeVec 1) hv
  have hb₂ := E₂.boundary n α f (euclidTimeVec 1) hv
  have h_ev : (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
      E₁.H n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * euclidTimeVec 1 k : ℝ) : ℂ)) *
        f x) =ᶠ[𝓝[>] (0 : ℝ)]
    (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
      E₂.H n α
        (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * euclidTimeVec 1 k : ℝ) : ℂ)) *
        f x) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    congr 1
    ext x
    congr 1
    apply hH_eq α
    intro i hi
    have h_im : (fun k : Fin 4 => -((((fun j m => (x j m : ℂ) +
          Complex.I * ((t * (j : ℕ) * euclidTimeVec 1 m : ℝ) : ℂ)) i -
        (fun j m => (x j m : ℂ) +
          Complex.I * ((t * (j : ℕ) * euclidTimeVec 1 m : ℝ) : ℂ)) ⟨i.val + 1, hi⟩) k).im)) =
        fun k : Fin 4 => if k = 0 then t else 0 := by
      ext k
      fin_cases k
      · simp [euclidTimeVec, Complex.sub_im, Complex.add_im]; ring
      all_goals simp [euclidTimeVec, Complex.sub_im]
    change (fun k : Fin 4 => -((((fun j m => (x j m : ℂ) +
        Complex.I * ((t * (j : ℕ) * euclidTimeVec 1 m : ℝ) : ℂ)) i -
      (fun j m => (x j m : ℂ) +
        Complex.I * ((t * (j : ℕ) * euclidTimeVec 1 m : ℝ) : ℂ)) ⟨i.val + 1, hi⟩) k).im)) ∈
      forward_light_cone
    rw [h_im]
    dsimp [forward_light_cone]
    rw [minkowskiInner_explicit]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, sub_zero]
    exact ⟨ht, mul_pos ht ht⟩
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hb₁.congr' h_ev) hb₂

theorem os_to_wightman_full_synthesis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hnorm : OSVacuumNormalized 𝒮)
    (T : OSTubeExtensionData R 𝒮) :
    let P := T.toForwardConeOSReconstructedWightman hOS hcluster
    let G := T.toGeneralWightmanAxiomsWithUniqueVacuum hOS hcluster hnorm
    let U := T.osToWightmanUnitaryEquiv hOS hcluster
    G.WData.W = T.W ∧
    (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare R P.poincare) a (U Ψ)) ∧
    ((∀ {ε : ℂ}, R.HasSpinParity ε → (∃ β : Fin 2 → ι, T.W 2 β ≠ 0) → η = ε) ∧
      (∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
          x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) → η = ε)) ∧
    ((η = 1 ∨ η = -1) → LocalCommutativity η T.W →
      FullEuclidOSAxioms R S η P.permutedSchwinger ∧
      ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ orderedEuclidN n → P.permutedSchwinger n α x = 𝒮 n α x) := by
  let P := T.toForwardConeOSReconstructedWightman hOS hcluster
  have h_holo : P.semigroup.IsWeaklyHolomorphic :=
    hOS.isWeaklyHolomorphic_canonicalHolomorphicSemigroup_of_timeCluster hcluster
  refine ⟨rfl, fun n α _ hx => T.schwingerFromTube_eq n α hx,
    P.osToWightmanLinearIsometryEquiv_vacuum,
    P.osToWightmanLinearIsometryEquiv_spacetimeTranslate h_holo,
    ⟨fun hε h_nondeg => P.spin_statistics hε h_nondeg,
     fun hε h_nondeg => osAxioms_spin_statistics hOS hε h_nondeg⟩,
    fun hη hloc =>
      ⟨P.toFullEuclidOSAxioms hη hloc,
       fun n α _ hx => P.permutedSchwinger_eq_on_orderedEuclidN hη hloc n α hx⟩⟩

theorem os_to_wightman_synthesis_of_diagonalBounded
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hdiag : OSDiagonalKernelBounded S 𝒮)
    (T : OSTubeExtensionData R 𝒮) :
    let P := T.toForwardConeOSReconstructedWightmanOfDiagonalBounded hOS hdiag
    let A := T.toWightmanAxiomsOfDiagonalBounded hOS hdiag
    let U := T.osToWightmanUnitaryEquivOfDiagonalBounded hOS hdiag
    A.WData.W = T.W ∧
    (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare R P.poincare) a (U Ψ)) ∧
    ((∀ {ε : ℂ}, R.HasSpinParity ε → (∃ β : Fin 2 → ι, T.W 2 β ≠ 0) → η = ε) ∧
      (∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
          x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) → η = ε)) ∧
    ((η = 1 ∨ η = -1) → LocalCommutativity η T.W →
      FullEuclidOSAxioms R S η P.permutedSchwinger ∧
      ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ orderedEuclidN n → P.permutedSchwinger n α x = 𝒮 n α x) := by
  let P := T.toForwardConeOSReconstructedWightmanOfDiagonalBounded hOS hdiag
  have h_holo : P.semigroup.IsWeaklyHolomorphic :=
    hOS.isWeaklyHolomorphic_canonicalHolomorphicSemigroup_of_diagonalBounded hdiag
  refine ⟨rfl, fun n α _ hx => T.schwingerFromTube_eq n α hx,
    P.osToWightmanLinearIsometryEquiv_vacuum,
    P.osToWightmanLinearIsometryEquiv_spacetimeTranslate h_holo,
    ⟨fun hε h_nondeg => P.spin_statistics hε h_nondeg,
     fun hε h_nondeg => osAxioms_spin_statistics hOS hε h_nondeg⟩,
    fun hη hloc =>
      ⟨P.toFullEuclidOSAxioms hη hloc,
       fun n α _ hx => P.permutedSchwinger_eq_on_orderedEuclidN hη hloc n α hx⟩⟩

noncomputable def schwartzDilateEquiv (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (Fin n → Fin 4 → ℝ) ≃L[ℝ] (Fin n → Fin 4 → ℝ) where
  toFun p := r • p
  map_add' p q := smul_add r p q
  map_smul' c p := by
    simp only [RingHom.id_apply]
    exact smul_comm r c p
  invFun p := r⁻¹ • p
  left_inv p := inv_smul_smul₀ hr.ne' p
  right_inv p := smul_inv_smul₀ hr.ne' p
  continuous_toFun := continuous_id.const_smul r
  continuous_invFun := continuous_id.const_smul r⁻¹

noncomputable def schwartzDilateCLM (n : ℕ) {r : ℝ} (hr : 0 < r) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (schwartzDilateEquiv n hr)

lemma schwartzDilateCLM_apply (n : ℕ) {r : ℝ} (hr : 0 < r)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    schwartzDilateCLM n hr f p = f (r • p) := rfl

lemma seminorm_schwartzDilateCLM_le (n : ℕ) {r : ℝ} (hr : 1 ≤ r) (k m : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    SchwartzMap.seminorm ℝ k m (schwartzDilateCLM n (zero_lt_one.trans_le hr) f) ≤
      r ^ m * SchwartzMap.seminorm ℝ k m f := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  refine SchwartzMap.seminorm_le_bound ℝ k m _
    (mul_nonneg (pow_nonneg hr_pos.le m) (apply_nonneg _ _)) (fun p => ?_)
  have hf_sm : ContDiff ℝ m (f : (Fin n → Fin 4 → ℝ) → ℂ) := f.smooth m
  have h_fn : (schwartzDilateCLM n hr_pos f : (Fin n → Fin 4 → ℝ) → ℂ) =
      fun q => f (r • q) := rfl
  rw [h_fn]
  have h_sc := congrFun (iteratedFDeriv_comp_const_smul r hf_sm) p
  rw [h_sc, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hr_pos.le]
  have hp_le : ‖p‖ ^ k ≤ ‖r • p‖ ^ k := by
    refine pow_le_pow_left₀ (norm_nonneg p) ?_ k
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
    nlinarith [norm_nonneg p]
  calc ‖p‖ ^ k * (r ^ m * ‖iteratedFDeriv ℝ m (f : (Fin n → Fin 4 → ℝ) → ℂ) (r • p)‖)
      = r ^ m * (‖p‖ ^ k * ‖iteratedFDeriv ℝ m (f : (Fin n → Fin 4 → ℝ) → ℂ) (r • p)‖) := by
          ring
    _ ≤ r ^ m * (‖r • p‖ ^ k *
          ‖iteratedFDeriv ℝ m (f : (Fin n → Fin 4 → ℝ) → ℂ) (r • p)‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hp_le (norm_nonneg _)) (pow_nonneg hr_pos.le m)
    _ ≤ r ^ m * SchwartzMap.seminorm ℝ k m f :=
        mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ k m f (r • p))
          (pow_nonneg hr_pos.le m)

lemma spectralRegion_smul_mem {n : ℕ} {r : ℝ} (hr : 0 < r)
    {p : Fin n → Fin 4 → ℝ} (hp : p ∈ spectralRegion n) :
    r • p ∈ spectralRegion n := by
  refine ⟨?_, fun m => ?_⟩
  · change ∑ i : Fin n, r • p i = 0
    rw [← Finset.smul_sum, hp.1, smul_zero]
  · have h_ps : partial_sum_p n (r • p) m = r • partial_sum_p n p m := by
      dsimp [partial_sum_p]
      rw [← Finset.smul_sum]
    change partial_sum_p n (r • p) m ∈ closure forward_light_cone
    rw [h_ps, closure_forward_light_cone_eq]
    have hm_cl : partial_sum_p n p m ∈ closed_forward_light_cone :=
      closure_forward_light_cone_subset (hp.2 m)
    refine ⟨mul_nonneg hr.le hm_cl.1, ?_⟩
    have hm_in := hm_cl.2
    rw [minkowskiInner_explicit] at hm_in ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    have h_eq : (r * partial_sum_p n p m 0) * (r * partial_sum_p n p m 0) -
        (r * partial_sum_p n p m 1) * (r * partial_sum_p n p m 1) -
        (r * partial_sum_p n p m 2) * (r * partial_sum_p n p m 2) -
        (r * partial_sum_p n p m 3) * (r * partial_sum_p n p m 3) =
        r ^ 2 * (partial_sum_p n p m 0 * partial_sum_p n p m 0 -
          partial_sum_p n p m 1 * partial_sum_p n p m 1 -
          partial_sum_p n p m 2 * partial_sum_p n p m 2 -
          partial_sum_p n p m 3 * partial_sum_p n p m 3) := by ring
    rw [h_eq]
    exact mul_nonneg (sq_nonneg r) hm_in

lemma tubeGapFactor_ge_one_add_inv_coneGap {n : ℕ} {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n n) (i : Fin n) (hi : i.val + 1 < n) :
    1 + (coneGap (diff_im n z i hi))⁻¹ ≤ tubeGapFactor n z := by
  let j₀ : Fin (n - 1) := ⟨i.val, by omega⟩
  unfold tubeGapFactor
  have hj₀_mem : j₀ ∈ (Finset.univ : Finset (Fin (n - 1))) := Finset.mem_univ j₀
  rw [← Finset.mul_prod_erase Finset.univ _ hj₀_mem]
  have h_rest : 1 ≤ ∏ j ∈ Finset.univ.erase j₀,
      (1 + (coneGap (diff_im n z ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j)))⁻¹) := by
    refine one_le_prod_real _ _ (fun j _ => ?_)
    have hg : 0 < coneGap (diff_im n z ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j)) :=
      coneGap_pos _ (hz ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j))
    linarith [inv_nonneg.mpr hg.le]
  have hg₀ : 0 < coneGap (diff_im n z ⟨j₀.val, fin_sub_one_lt j₀⟩ (fin_sub_one_succ_lt j₀)) :=
    coneGap_pos _ (hz ⟨j₀.val, fin_sub_one_lt j₀⟩ (fin_sub_one_succ_lt j₀))
  have h_fac_pos : 0 ≤ 1 + (coneGap (diff_im n z ⟨j₀.val, fin_sub_one_lt j₀⟩
      (fin_sub_one_succ_lt j₀)))⁻¹ := by positivity
  have h_eq_cg : coneGap (diff_im n z i hi) =
      coneGap (diff_im n z ⟨j₀.val, fin_sub_one_lt j₀⟩ (fin_sub_one_succ_lt j₀)) := rfl
  calc 1 + (coneGap (diff_im n z i hi))⁻¹
      = (1 + (coneGap (diff_im n z ⟨j₀.val, fin_sub_one_lt j₀⟩
          (fin_sub_one_succ_lt j₀)))⁻¹) * 1 := by
        rw [h_eq_cg, mul_one]
    _ ≤ (1 + (coneGap (diff_im n z ⟨j₀.val, fin_sub_one_lt j₀⟩
          (fin_sub_one_succ_lt j₀)))⁻¹) *
        ∏ j ∈ Finset.univ.erase j₀,
          (1 + (coneGap (diff_im n z ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j)))⁻¹) :=
        mul_le_mul_of_nonneg_left h_rest h_fac_pos

theorem coneVladimirov_ostubeGrowthBound
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) :
    OSTubeGrowthBound (coneVladimirovTubeExtension R W hspec hP).H := by
  intro n α
  by_cases hn : n ≤ 1
  · refine ⟨‖cone_H W n α 0‖, 0, 0, norm_nonneg _, fun z hz => ?_⟩
    rw [pow_zero, pow_zero, mul_one, mul_one]
    change ‖cone_H W n α z‖ ≤ ‖cone_H W n α 0‖
    interval_cases n
    · have hz0 : z = 0 := Subsingleton.elim z 0
      rw [hz0]
    · have htr := coneVladimirov_tubeTranslationInvariant R W hspec hP 1 α 0 (z 0)
        (fun i hi => by omega)
      have hz_eq : (fun i : Fin 1 => (0 : Fin 1 → Fin 4 → ℂ) i + z 0) = z := by
        ext i μ
        fin_cases i
        simp
      change ‖(coneVladimirovTubeExtension R W hspec hP).H 1 α z‖ ≤
        ‖(coneVladimirovTubeExtension R W hspec hP).H 1 α 0‖
      rw [← hz_eq, htr]
  · let W_clm : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
      { toLinearMap := (W n α).toLinearMap, cont := (W n α).continuous }
    let L_W : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
      W_clm.comp (invMinkowskiFourierCLM n)
    let p_W : Seminorm ℝ (SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :=
      (normSeminorm ℝ ℂ).comp (L_W.restrictScalars ℝ).toLinearMap
    have hp_cont : Continuous p_W := continuous_norm.comp L_W.continuous
    obtain ⟨s_sem, C_W, _, hp_le⟩ :=
      Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (Fin n → Fin 4 → ℝ) ℂ) p_W hp_cont
    have h_pg : ∀ km : ℕ × ℕ, ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ (z' : Fin n → Fin 4 → ℂ) (hz' : z' ∈ forward_tube_n n), ‖z'‖ ≤ 1 →
          ∀ (s : ℝ), 0 < s → s ≤ 1 →
            (∀ (i : Fin n) (hi : i.val + 1 < n), s * 1 ≤ coneGap (diff_im n z' i hi)) →
            SchwartzMap.seminorm ℝ km.1 km.2 (cone_psi_schwartz n hn z' hz') ≤ C / s ^ N :=
      fun km => cone_psi_seminorm_poly_growth hn zero_le_one zero_lt_one km.1 km.2
    let N_fn : ℕ × ℕ → ℕ := fun km => (h_pg km).choose
    let C_fn : ℕ × ℕ → ℝ := fun km => (h_pg km).choose_spec.choose
    have hC_nn : ∀ km, 0 ≤ C_fn km := fun km => (h_pg km).choose_spec.choose_spec.1
    let M_tot : ℕ := s_sem.sup (fun km => km.2 + N_fn km)
    let N_tot : ℕ := s_sem.sup N_fn
    let C_tot : ℝ := (C_W : ℝ) * ∑ km ∈ s_sem, C_fn km
    refine ⟨C_tot, M_tot, N_tot,
      mul_nonneg C_W.coe_nonneg (Finset.sum_nonneg fun km _ => hC_nn km), fun z hz => ?_⟩
    let r : ℝ := 1 + ‖z‖
    have hr_ge1 : 1 ≤ r := by dsimp [r]; linarith [norm_nonneg z]
    have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
    let z' : Fin n → Fin 4 → ℂ := (r⁻¹ : ℂ) • z
    have h_diff_im_z' : ∀ (i : Fin n) (hi : i.val + 1 < n),
        diff_im n z' i hi = r⁻¹ • diff_im n z i hi := by
      intro i hi
      ext μ
      dsimp [diff_im, diff_z, z']
      simp [Complex.mul_im]
      ring
    have hz'_mem : z' ∈ forward_tube_n n := by
      intro i hi
      change diff_im n z' i hi ∈ forward_light_cone
      rw [h_diff_im_z' i hi]
      exact forward_light_cone_smul r⁻¹ (inv_pos.mpr hr_pos) _ (hz i hi)
    have hz'_norm : ‖z'‖ ≤ 1 := by
      dsimp [z']
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      calc r⁻¹ * ‖z‖ ≤ r⁻¹ * r :=
            mul_le_mul_of_nonneg_left (by dsimp [r]; linarith) (inv_nonneg.mpr hr_pos.le)
        _ = 1 := inv_mul_cancel₀ hr_pos.ne'
    let D_z := schwartzDilateCLM n hr_pos (cone_psi_schwartz n hn z' hz'_mem)
    have h_val_eq : (coneVladimirovTubeExtension R W hspec hP).H n α z = L_W D_z := by
      change cone_H W n α z = W n α (invMinkowskiFourierCLM n D_z)
      dsimp [cone_H]
      rw [dite_eq_right hn, cone_psi_schwartz_total_eq hn hz]
      let U := coneOpenNhd n ∩ (fun p : Fin n → Fin 4 → ℝ => r • p) ⁻¹' (coneOpenNhd n)
      have hU_open : IsOpen U :=
        (isOpen_coneOpenNhd n).inter
          ((isOpen_coneOpenNhd n).preimage (continuous_id.const_smul r))
      have hU_sub : spectralRegion n ⊆ U := fun p hp =>
        ⟨spectralRegion_subset_coneOpenNhd n hp,
         spectralRegion_subset_coneOpenNhd n (spectralRegion_smul_mem hr_pos hp)⟩
      refine W_eq_of_fourier_eq W hspec n α _ _ U hU_open hU_sub (fun p hp => ?_)
      rw [minkowskiFourier_invMinkowskiFourierCLM_all,
          minkowskiFourier_invMinkowskiFourierCLM_all]
      change cone_psi n z p = cone_psi n z' (r • p)
      dsimp [cone_psi]
      rw [coneSpectralCutoff_eq_one_of_mem_coneOpenNhd n hp.1,
          coneSpectralCutoff_eq_one_of_mem_coneOpenNhd n hp.2]
      dsimp [vladimirov_kernel]
      have h_sum_eq : (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)) =
          ∑ k : Fin n, minkowskiInnerC (fun μ => ((r • p) k μ : ℂ)) (z' k) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp [minkowskiInnerC, z']
        push_cast
        have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        field_simp [hr_c]
      rw [h_sum_eq]
      rfl
    rw [h_val_eq]
    have hg_ge1 : 1 ≤ tubeGapFactor n z := one_le_tubeGapFactor hz
    let s : ℝ := (r * tubeGapFactor n z)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (mul_pos hr_pos (zero_lt_one.trans_le hg_ge1))
    have hs_le1 : s ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hs_gap : ∀ (i : Fin n) (hi : i.val + 1 < n),
        s * 1 ≤ coneGap (diff_im n z' i hi) := by
      intro i hi
      rw [mul_one, h_diff_im_z' i hi, coneGap_smul_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      dsimp [s]
      rw [mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr_pos.le)
      have h_gi_pos : 0 < coneGap (diff_im n z i hi) := coneGap_pos _ (hz i hi)
      have h_le_tg := tubeGapFactor_ge_one_add_inv_coneGap hz i hi
      have h_inv_le : (coneGap (diff_im n z i hi))⁻¹ ≤ tubeGapFactor n z := by linarith
      have := inv_anti₀ (inv_pos.mpr h_gi_pos) h_inv_le
      rwa [inv_inv] at this
    have h_km_bd : ∀ km ∈ s_sem,
        (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ km) D_z ≤
          C_fn km * r ^ M_tot * (tubeGapFactor n z) ^ N_tot := by
      intro km hkm
      rw [SchwartzMap.schwartzSeminormFamily_apply]
      have h_dil := seminorm_schwartzDilateCLM_le n hr_ge1 km.1 km.2
        (cone_psi_schwartz n hn z' hz'_mem)
      have h_psi := (h_pg km).choose_spec.choose_spec.2 z' hz'_mem hz'_norm
        s hs_pos hs_le1 hs_gap
      have hs_inv : 1 / s ^ N_fn km = r ^ N_fn km * (tubeGapFactor n z) ^ N_fn km := by
        dsimp [s]
        rw [inv_pow, one_div, inv_inv, mul_pow]
      have h_mN_le : km.2 + N_fn km ≤ M_tot :=
        Finset.le_sup (f := fun ab : ℕ × ℕ => ab.2 + N_fn ab) hkm
      have h_N_le : N_fn km ≤ N_tot := Finset.le_sup (f := N_fn) hkm
      have hr_pow : r ^ (km.2 + N_fn km) ≤ r ^ M_tot := pow_le_pow_right₀ hr_ge1 h_mN_le
      have hg_pow : (tubeGapFactor n z) ^ N_fn km ≤ (tubeGapFactor n z) ^ N_tot :=
        pow_le_pow_right₀ hg_ge1 h_N_le
      calc SchwartzMap.seminorm ℝ km.1 km.2 D_z
          ≤ r ^ km.2 * (C_fn km / s ^ N_fn km) :=
            h_dil.trans (mul_le_mul_of_nonneg_left h_psi (pow_nonneg hr_pos.le _))
        _ = C_fn km * r ^ (km.2 + N_fn km) * (tubeGapFactor n z) ^ N_fn km := by
            rw [div_eq_mul_one_div, hs_inv, pow_add]
            ring
        _ ≤ C_fn km * r ^ M_tot * (tubeGapFactor n z) ^ N_tot := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hr_pow (hC_nn km))
              hg_pow (pow_nonneg (zero_le_one.trans hg_ge1) _)
              (mul_nonneg (hC_nn km) (pow_nonneg hr_pos.le _))
    have h_sup_le : (s_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) D_z ≤
        (∑ km ∈ s_sem, C_fn km) * r ^ M_tot * (tubeGapFactor n z) ^ N_tot := by
      have h_ind : ∀ u : Finset (ℕ × ℕ), u ⊆ s_sem →
          (u.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) D_z ≤
            (∑ km ∈ u, C_fn km) * r ^ M_tot * (tubeGapFactor n z) ^ N_tot := by
        intro u
        induction u using Finset.induction_on with
        | empty =>
          intro _
          simp
        | @insert a u ha ih =>
          intro hu
          rw [Finset.sup_insert, Seminorm.sup_apply, Finset.sum_insert ha]
          have ha_mem : a ∈ s_sem := hu (Finset.mem_insert_self a u)
          have h1 := h_km_bd a ha_mem
          have h2 := ih (fun x hx => hu (Finset.mem_insert_of_mem hx))
          have h_sum_nn : 0 ≤ ∑ km ∈ u, C_fn km :=
            Finset.sum_nonneg (fun km _ => hC_nn km)
          have h_fac_nn : 0 ≤ r ^ M_tot * (tubeGapFactor n z) ^ N_tot :=
            mul_nonneg (pow_nonneg hr_pos.le _) (pow_nonneg (zero_le_one.trans hg_ge1) _)
          refine max_le (h1.trans ?_) (h2.trans ?_)
          · calc C_fn a * r ^ M_tot * (tubeGapFactor n z) ^ N_tot
                = C_fn a * (r ^ M_tot * (tubeGapFactor n z) ^ N_tot) := by ring
              _ ≤ (C_fn a + ∑ km ∈ u, C_fn km) *
                    (r ^ M_tot * (tubeGapFactor n z) ^ N_tot) :=
                  mul_le_mul_of_nonneg_right (by linarith) h_fac_nn
              _ = (C_fn a + ∑ km ∈ u, C_fn km) * r ^ M_tot *
                    (tubeGapFactor n z) ^ N_tot := by ring
          · calc (∑ km ∈ u, C_fn km) * r ^ M_tot * (tubeGapFactor n z) ^ N_tot
                = (∑ km ∈ u, C_fn km) *
                    (r ^ M_tot * (tubeGapFactor n z) ^ N_tot) := by ring
              _ ≤ (C_fn a + ∑ km ∈ u, C_fn km) *
                    (r ^ M_tot * (tubeGapFactor n z) ^ N_tot) :=
                  mul_le_mul_of_nonneg_right (by linarith [hC_nn a]) h_fac_nn
              _ = (C_fn a + ∑ km ∈ u, C_fn km) * r ^ M_tot *
                    (tubeGapFactor n z) ^ N_tot := by ring
      exact h_ind s_sem (Finset.Subset.refl s_sem)
    have hp_W : ‖L_W D_z‖ ≤ (C_W : ℝ) *
        (s_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) D_z := hp_le D_z
    calc ‖L_W D_z‖
        ≤ (C_W : ℝ) * ((∑ km ∈ s_sem, C_fn km) * r ^ M_tot * (tubeGapFactor n z) ^ N_tot) :=
          hp_W.trans (mul_le_mul_of_nonneg_left h_sup_le C_W.coe_nonneg)
      _ = C_tot * (1 + ‖z‖) ^ M_tot * (tubeGapFactor n z) ^ N_tot := by
          dsimp [C_tot, r]
          ring

noncomputable def coneVladimirovOSTubeExtensionData
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) :
    OSTubeExtensionData R (schwingerFromTube (coneVladimirovTubeExtension R W hspec hP)) where
  H := (coneVladimirovTubeExtension R W hspec hP).H
  analytic := (coneVladimirovTubeExtension R W hspec hP).analytic
  growth := coneVladimirov_ostubeGrowthBound R W hspec hP
  schwinger_eq _ _ _ _ := rfl
  tube_covariant := coneVladimirov_tubeCovariant R W hspec hP

lemma exists_sl2c_mulVec_unit_time_vector {y : Fin 4 → ℝ} (hy : y ∈ forward_light_cone) :
    ∃ (t : ℝ) (_ : 0 < t) (P : SL2C),
      (lorentzOfSL2C P).mulVec (t • unit_time_vector) = y := by
  let t : ℝ := Real.sqrt (minkowskiInner y y)
  have ht : 0 < t := Real.sqrt_pos.mpr hy.2
  have hsq_t : t ^ 2 = minkowskiInner y y := Real.sq_sqrt hy.2.le
  let yc : Fin 4 → ℂ := fun μ => (y μ : ℂ)
  let M : Matrix (Fin 2) (Fin 2) ℂ := ((t⁻¹ : ℝ) : ℂ) • vec_to_spinor yc
  have htr_pos : 0 < 2 * (y 0 / t) + 2 := by
    have : 0 < y 0 / t := div_pos hy.1 ht
    linarith
  let c : ℝ := (Real.sqrt (2 * (y 0 / t) + 2))⁻¹
  have hc_sq : c ^ 2 * (2 * (y 0 / t) + 2) = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt htr_pos.le, inv_mul_cancel₀ htr_pos.ne']
  let P_mat : Matrix (Fin 2) (Fin 2) ℂ := (c : ℂ) • (M + 1)
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hM_det : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hM_c : M = ((t : ℂ)⁻¹) • vec_to_spinor yc := by
      ext i j
      simp [M]
      ring
    have hd : M.det = 1 := by
      rw [hM_c, Matrix.det_smul, Fintype.card_fin, vec_to_spinor_det]
      dsimp [yc]
      have hm := minkowskiInner_explicit y y
      have h_in : (y 0 : ℂ) ^ 2 - (y 1 : ℂ) ^ 2 - (y 2 : ℂ) ^ 2 - (y 3 : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
        norm_cast
        nlinarith [hsq_t, hm]
      rw [h_in]
      field_simp [ht_ne]
    rwa [Matrix.det_fin_two] at hd
  have hM_tr : M 0 0 + M 1 1 = 2 * ((y 0 : ℂ) / (t : ℂ)) := by
    dsimp [M, yc, vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
    push_cast
    ring
  have hP_det : P_mat.det = 1 := by
    rw [Matrix.det_fin_two]
    dsimp [P_mat]
    have h_alg : (c : ℂ) * (M 0 0 + 1) * ((c : ℂ) * (M 1 1 + 1)) -
        (c : ℂ) * M 0 1 * ((c : ℂ) * M 1 0) =
        (c : ℂ) ^ 2 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 + M 1 1) + 1) := by ring
    change (c : ℂ) * (M 0 0 + 1) * ((c : ℂ) * (M 1 1 + 1)) -
      (c : ℂ) * (M 0 1 + 0) * ((c : ℂ) * (M 1 0 + 0)) = 1
    simp only [add_zero]
    rw [h_alg, hM_det, hM_tr]
    have hc_real : c ^ 2 * (1 + 2 * (y 0 / t) + 1) = 1 := by linarith [hc_sq]
    exact_mod_cast hc_real
  let P : SL2C := ⟨P_mat, hP_det⟩
  have hP_herm : (sl2c_conj P).valᵀ = P_mat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, P_mat, M, yc, sl2c_conj, vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
  have hP_sq : P_mat * P_mat = M := by
    have h_ch : (M + 1) * (M + 1) = (2 * ((y 0 : ℂ) / (t : ℂ)) + 2) • M := by
      ext i j
      have hd := hM_det
      have htr := hM_tr
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination M 0 0 * htr - hd
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination M 0 1 * htr
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination M 1 0 * htr
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination M 1 1 * htr - hd
    have hc1 : (c : ℂ) * (c : ℂ) * (2 * ((y 0 : ℂ) / (t : ℂ)) + 2) = 1 := by
      have hc_real : c * c * (2 * (y 0 / t) + 2) = 1 := by linarith [hc_sq]
      exact_mod_cast hc_real
    have h_lhs : P_mat * P_mat = ((c : ℂ) * (c : ℂ)) • ((M + 1) * (M + 1)) := by
      ext i j
      simp [P_mat, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [h_lhs, h_ch]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination M i j * hc1
  refine ⟨t, ht, P, ?_⟩
  have h_coe : (fun μ => (((lorentzOfSL2C P).mulVec (t • unit_time_vector)) μ : ℂ)) = yc := by
    rw [lorentzOfSL2C_mulVec_coe]
    change (spinorPhi_matrix P (sl2c_conj P)).mulVec
      (fun μ => ((t • unit_time_vector) μ : ℂ)) = yc
    rw [spinorPhi_matrix_mulVec]
    have h_ut : vec_to_spinor (fun μ => ((t • unit_time_vector) μ : ℂ)) =
        (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [unit_time_vector, vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
    have h_prod : P_mat * ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * P_mat =
        vec_to_spinor yc := by
      have h_mid : P_mat * ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (t : ℂ) • P_mat := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      rw [h_mid, Matrix.smul_mul, hP_sq]
      ext i j
      simp only [M, Matrix.smul_apply, smul_eq_mul]
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul]
    unfold spinor_action
    change spinor_to_vec (P_mat * vec_to_spinor _ * (sl2c_conj P).valᵀ) = yc
    rw [h_ut, hP_herm, h_prod, spinor_to_vec_left_inv]
  ext μ
  exact Complex.ofReal_inj.mp (congrFun h_coe μ)

lemma unitary_det_mul_star_self {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    M.det * star M.det = 1 := by
  have h1 : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp hM
  have hd := congrArg Matrix.det h1
  rwa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
    Matrix.det_one] at hd

lemma unitary_norm_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖M.det‖ = 1 := by
  have h1 := unitary_det_mul_star_self hM
  rw [Complex.star_def, Complex.mul_conj] at h1
  have hsq : ‖M.det‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_inj.mp h1
  nlinarith [norm_nonneg M.det]

lemma exists_sl2c_kak_decomp (A : SL2C) :
    ∃ (U₁ U₂ : SU2) (χ : ℝ),
      A = su2ToSL2C U₁ * diagExpSL2C ((χ / 2 : ℝ) : ℂ) * su2ToSL2C U₂ := by
  have hA_unit : IsUnit A.val :=
    (Matrix.isUnit_iff_isUnit_det A.val).mpr (by rw [A.property]; exact isUnit_one)
  obtain ⟨U_mat, P, hU_unit, hP_pos, hA_eq⟩ :=
    MatrixAnalysis.matrix_polar_decomp A.val hA_unit
  let V_u := hP_pos.1.eigenvectorUnitary
  let V : Matrix (Fin 2) (Fin 2) ℂ := V_u.val
  have hV_unit : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := V_u.property
  let lam := hP_pos.1.eigenvalues
  have hlam0_pos : 0 < lam 0 := hP_pos.eigenvalues_pos 0
  have hlam1_pos : 0 < lam 1 := hP_pos.eigenvalues_pos 1
  have hP_spec : P = V * Matrix.diagonal (fun i => (lam i : ℂ)) * star V := by
    have hs := hP_pos.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hV_det_mul : V.det * star V.det = 1 := unitary_det_mul_star_self hV_unit
  have hP_det : P.det = ((lam 0 * lam 1 : ℝ) : ℂ) := by
    rw [hP_spec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two,
        Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
    push_cast
    calc V.det * ((lam 0 : ℂ) * (lam 1 : ℂ)) * star V.det
        = (V.det * star V.det) * ((lam 0 : ℂ) * (lam 1 : ℂ)) := by ring
      _ = (lam 0 : ℂ) * (lam 1 : ℂ) := by rw [hV_det_mul, one_mul]
  have h_prod_one : lam 0 * lam 1 = 1 := by
    have hAdet := congrArg (fun z : ℂ => ‖z‖) A.property
    rw [hA_eq, Matrix.det_mul, norm_mul, unitary_norm_det_eq_one hU_unit, one_mul,
        hP_det, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_one] at hAdet
    exact hAdet
  have hP_det_one : P.det = 1 := by
    rw [hP_det, h_prod_one, Complex.ofReal_one]
  have hU_det : U_mat.det = 1 := by
    have hd := A.property
    rwa [hA_eq, Matrix.det_mul, hP_det_one, mul_one] at hd
  let U₀ : SU2 := ⟨U_mat, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hU_unit, hU_det⟩⟩
  let c : ℂ := V.det
  have hc_ne : c ≠ 0 := left_ne_zero_of_mul_eq_one hV_det_mul
  have hc_inv_star : c⁻¹ * star c⁻¹ = 1 := by
    rw [star_inv₀, ← mul_inv, hV_det_mul, inv_one]
  have hc_inv_conj : c⁻¹ * ((starRingEnd ℂ) c)⁻¹ = 1 := by
    rw [← Complex.star_def, ← star_inv₀]
    exact hc_inv_star
  let D_c : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![c⁻¹, 1]
  have hDc_unit : D_c * star D_c = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D_c, Matrix.diagonal, Matrix.mul_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hc_inv_conj]
  let V' : Matrix (Fin 2) (Fin 2) ℂ := V * D_c
  have hV'_unit : V' ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    dsimp [V']
    rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D_c, hDc_unit, Matrix.one_mul]
    exact Matrix.mem_unitaryGroup_iff.mp hV_unit
  have hV'_det : V'.det = 1 := by
    have hDc_det : D_c.det = c⁻¹ := by
      simp [D_c, Matrix.det_diagonal, Fin.prod_univ_two]
    dsimp [V']
    rw [Matrix.det_mul, hDc_det]
    exact mul_inv_cancel₀ hc_ne
  let V₁ : SU2 := ⟨V', Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hV'_unit, hV'_det⟩⟩
  have hDc_comm : D_c * Matrix.diagonal (fun i => (lam i : ℂ)) * star D_c =
      Matrix.diagonal (fun i => (lam i : ℂ)) := by
    have h00 : c⁻¹ * (lam 0 : ℂ) * ((starRingEnd ℂ) c)⁻¹ = (lam 0 : ℂ) := by
      calc c⁻¹ * (lam 0 : ℂ) * ((starRingEnd ℂ) c)⁻¹
          = (c⁻¹ * ((starRingEnd ℂ) c)⁻¹) * (lam 0 : ℂ) := by ring
        _ = (lam 0 : ℂ) := by rw [hc_inv_conj, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D_c, Matrix.diagonal, Matrix.mul_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, h00]
  let χ : ℝ := 2 * Real.log (lam 0)
  have h_diag_eq : (diagExpSL2C ((χ / 2 : ℝ) : ℂ)).val =
      Matrix.diagonal (fun i => (lam i : ℂ)) := by
    have hχ2 : χ / 2 = Real.log (lam 0) := by dsimp [χ]; ring
    have he1 : Complex.exp ((χ : ℂ) / 2) = (lam 0 : ℂ) := by
      have hc : (χ : ℂ) / 2 = ((χ / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, hχ2, ← Complex.ofReal_exp, Real.exp_log hlam0_pos]
    have he2 : Complex.exp (-((χ : ℂ) / 2)) = (lam 1 : ℂ) := by
      have hl1 : lam 1 = (lam 0)⁻¹ := eq_inv_of_mul_eq_one_right h_prod_one
      have hc : (χ : ℂ) / 2 = ((χ / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, hχ2, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
          Real.exp_log hlam0_pos, hl1, Complex.ofReal_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagExpSL2C, Matrix.diagonal, he1, he2]
  have hV₁_inv_val : (su2ToSL2C V₁⁻¹).val = star V' := rfl
  refine ⟨U₀ * V₁, V₁⁻¹, χ, ?_⟩
  apply Subtype.ext
  change A.val = U_mat * V' * (diagExpSL2C ((χ / 2 : ℝ) : ℂ)).val * star V'
  rw [h_diag_eq]
  have hV'_star : V * D_c * Matrix.diagonal (fun i => (lam i : ℂ)) * star V' = P := by
    dsimp [V']
    rw [star_mul]
    calc V * D_c * Matrix.diagonal (fun i => (lam i : ℂ)) * (star D_c * star V)
        = V * (D_c * Matrix.diagonal (fun i => (lam i : ℂ)) * star D_c) * star V := by
            simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => (lam i : ℂ)) * star V := by rw [hDc_comm]
      _ = P := hP_spec.symm
  calc A.val = U_mat * P := hA_eq
    _ = U_mat * (V * D_c * Matrix.diagonal (fun i => (lam i : ℂ)) * star V') := by
        rw [hV'_star]
    _ = U_mat * V' * Matrix.diagonal (fun i => (lam i : ℂ)) * star V' := by
        dsimp [V']; simp only [Matrix.mul_assoc]

def IsWightmanLorentzCovariant (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (A : SL2C) : Prop :=
  ∀ (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (α : Fin n → ι),
    W n α (schwartzLorentzCLM n A⁻¹ f) =
      ∑ β : Fin n → ι, (∏ i : Fin n, R.rep A (α i) (β i)) * W n β f

lemma schwartzLorentzCLM_mul_inv (n : ℕ) (A B : SL2C)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    schwartzLorentzCLM n (A * B)⁻¹ f =
      schwartzLorentzCLM n A⁻¹ (schwartzLorentzCLM n B⁻¹ f) := by
  ext x
  rw [schwartzLorentzCLM_apply, schwartzLorentzCLM_apply, schwartzLorentzCLM_apply,
      _root_.mul_inv_rev]
  simp_rw [lorentzOfSL2C_mul, Matrix.mulVec_mulVec]

lemma isWightmanLorentzCovariant_mul {R : HolomorphicLorentzRep ι} {W : WightmanFamily ι}
    {A B : SL2C} (hA : IsWightmanLorentzCovariant R W A)
    (hB : IsWightmanLorentzCovariant R W B) :
    IsWightmanLorentzCovariant R W (A * B) := by
  intro n f α
  rw [schwartzLorentzCLM_mul_inv, hA n _ α]
  have h_in : ∀ γ : Fin n → ι,
      (∏ i : Fin n, R.rep A (α i) (γ i)) * W n γ (schwartzLorentzCLM n B⁻¹ f) =
      ∑ β : Fin n → ι,
        ((∏ i : Fin n, R.rep A (α i) (γ i)) * (∏ i : Fin n, R.rep B (γ i) (β i))) *
          W n β f := by
    intro γ
    rw [hB n f γ, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun β _ => by ring)
  simp_rw [h_in]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i g => R.rep A (α i) g * R.rep B g (β i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_mul]
  rfl

lemma poincareCovariant_of_translation_su2_and_diagBoost
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (htr : WightmanTranslationInvariant W)
    (hsu2 : ∀ U : SU2, IsWightmanLorentzCovariant R W (su2ToSL2C U))
    (hboost : ∀ χ : ℝ, IsWightmanLorentzCovariant R W (diagExpSL2C ((χ / 2 : ℝ) : ℂ))) :
    PoincareCovariant R W := by
  have hall : ∀ A : SL2C, IsWightmanLorentzCovariant R W A := by
    intro A
    rcases exists_sl2c_kak_decomp A with ⟨U₁, U₂, χ, rfl⟩
    exact isWightmanLorentzCovariant_mul
      (isWightmanLorentzCovariant_mul (hsu2 U₁) (hboost χ)) (hsu2 U₂)
  intro n a A f f' hf α
  let g := schwartzLorentzCLM n A⁻¹ f
  have h_shift : ∀ y : Fin n → Fin 4 → ℝ, f' (fun i => y i + a) = g y := by
    intro y
    have hx := hf (fun i => (lorentzOfSL2C A⁻¹).mulVec (y i))
    have h_act : (fun i => poincareAct a A ((lorentzOfSL2C A⁻¹).mulVec (y i))) =
        fun i => y i + a := by
      ext i
      dsimp [poincareAct]
      have h_mv : (lorentzOfSL2C A).mulVec ((lorentzOfSL2C A⁻¹).mulVec (y i)) = y i := by
        rw [Matrix.mulVec_mulVec, ← lorentzOfSL2C_mul, mul_inv_cancel,
            lorentzOfSL2C_one, Matrix.one_mulVec]
      rw [h_mv]
    rwa [h_act] at hx
  rw [htr n α a g f' h_shift]
  exact hall A n f α

def osTimeOrderedR (n : ℕ) : Set (Fin n → ℝ) :=
  {y_t | ∀ k : Fin (n - 1),
    y_t ⟨k.val, fin_sub_one_lt k⟩ < y_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩}

def osTimeOrderedC (n : ℕ) : Set (Fin n → ℂ) :=
  {z_t | ∀ k : Fin (n - 1),
    (z_t ⟨k.val, fin_sub_one_lt k⟩).im < (z_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im}

lemma isOpen_osTimeOrderedC (n : ℕ) : IsOpen (osTimeOrderedC n) := by
  have h_eq : osTimeOrderedC n = ⋂ k : Fin (n - 1),
      {z_t : Fin n → ℂ |
        (z_t ⟨k.val, fin_sub_one_lt k⟩).im < (z_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im} := by
    ext z_t
    simp [osTimeOrderedC]
  rw [h_eq]
  exact isOpen_iInter_of_finite (fun k =>
    isOpen_lt (Complex.continuous_im.comp (continuous_apply _))
      (Complex.continuous_im.comp (continuous_apply _)))

def osTauOfTimeZ (n : ℕ) (z_t : Fin n → ℂ) : Fin (n - 1) → ℂ :=
  fun k => -Complex.I * (z_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩ - z_t ⟨k.val, fin_sub_one_lt k⟩)

noncomputable def osTauOfTimeZCLM (n : ℕ) : (Fin n → ℂ) →L[ℂ] (Fin (n - 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := osTauOfTimeZ n
      map_add' := fun u v => by
        ext k
        dsimp [osTauOfTimeZ]
        ring
      map_smul' := fun c u => by
        ext k
        dsimp [osTauOfTimeZ]
        ring }

@[simp]
lemma osTauOfTimeZ_re (n : ℕ) (z_t : Fin n → ℂ) (k : Fin (n - 1)) :
    (osTauOfTimeZ n z_t k).re =
      (z_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im - (z_t ⟨k.val, fin_sub_one_lt k⟩).im := by
  dsimp [osTauOfTimeZ]
  simp [Complex.mul_re]

lemma mem_osTimeOrderedC_iff (n : ℕ) (z_t : Fin n → ℂ) :
    z_t ∈ osTimeOrderedC n ↔ ∀ k : Fin (n - 1), 0 < (osTauOfTimeZ n z_t k).re := by
  simp only [osTimeOrderedC, Set.mem_ofPred_eq, osTauOfTimeZ_re, sub_pos]

def osTimeZIm (n : ℕ) (x : Fin n → Fin 4 → ℝ) (y_t : Fin n → ℝ) : Fin n → ℂ :=
  fun i => (x i 0 : ℂ) + Complex.I * (y_t i : ℂ)

@[simp]
lemma osTauOfTimeZ_osTimeZIm_re (n : ℕ) (x : Fin n → Fin 4 → ℝ) (y_t : Fin n → ℝ)
    (k : Fin (n - 1)) :
    (osTauOfTimeZ n (osTimeZIm n x y_t) k).re =
      y_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩ - y_t ⟨k.val, fin_sub_one_lt k⟩ := by
  simp [osTimeZIm]

lemma osTimeZIm_mem_osTimeOrderedC {n : ℕ} (x : Fin n → Fin 4 → ℝ) {y_t : Fin n → ℝ}
    (hy : y_t ∈ osTimeOrderedR n) :
    osTimeZIm n x y_t ∈ osTimeOrderedC n := by
  rw [mem_osTimeOrderedC_iff]
  intro k
  rw [osTauOfTimeZ_osTimeZIm_re]
  exact sub_pos.mpr (hy k)

structure OSMultiTimeData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) where
  H : ∀ (n : ℕ), (Fin n → ι) → (Fin n → Fin 3 → ℝ) → (Fin (n - 1) → ℂ) → ℂ
  differentiableOn : ∀ (n : ℕ) (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ),
    DifferentiableOn ℂ (H n α x_sp) {τ : Fin (n - 1) → ℂ | ∀ k, 0 < (τ k).re}
  continuousOn : ∀ (n : ℕ) (α : Fin n → ι),
    ContinuousOn (fun p : (Fin n → Fin 3 → ℝ) × (Fin (n - 1) → ℂ) => H n α p.1 p.2)
      (Set.univ ×ˢ {τ : Fin (n - 1) → ℂ | ∀ k, 0 < (τ k).re})
  real_eq_schwinger : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n →
    H n α (fun i => spatialPart (x i))
      (fun k : Fin (n - 1) =>
        ((x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0 : ℝ) : ℂ)) = 𝒮 n α x
  spatial_shift : ∀ (n : ℕ) (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ)
    (τ : Fin (n - 1) → ℂ) (a : Fin 3 → ℝ),
    H n α (fun i => x_sp i + a) τ = H n α x_sp τ
  spinorRot : ∀ (n : ℕ) (U : SU2) (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ)
    (τ : Fin (n - 1) → ℂ),
    H n α (fun i => euclidSpatialRot U (x_sp i)) τ =
      ∑ β : Fin n → ι, (∏ i : Fin n, osSpinorRotMatrix R U (α i) (β i)) * H n β x_sp τ
  growth_bound : ∀ (n : ℕ), ∃ (C_n : ℝ) (M_n : ℕ), 0 ≤ C_n ∧
    ∀ (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ) (τ : Fin (n - 1) → ℂ),
      (∀ k : Fin (n - 1), 0 < (τ k).re) →
      ‖H n α x_sp τ‖ ≤ C_n * ∏ k : Fin (n - 1), (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ M_n

noncomputable def osMultiTimeData_of_damped
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    OSMultiTimeData hOS where
  H := osMultiTimeH hOS hcluster hdamped
  differentiableOn := differentiableOn_osMultiTimeH hOS hcluster hdamped
  continuousOn := continuousOn_osMultiTimeH hOS hcluster hdamped
  real_eq_schwinger := osMultiTimeH_real_eq_schwinger hOS hcluster hdamped
  spatial_shift := osMultiTimeH_spatial_shift hOS hcluster hdamped
  spinorRot := osMultiTimeH_spinorRot hOS hcluster hdamped
  growth_bound n := by
    obtain ⟨C_n, M_n, hCn, h_bd⟩ := exists_osMultiTimeH_growth_bound hOS hcluster hdamped n
    refine ⟨C_n, M_n, hCn, fun α x_sp τ hτ => (h_bd α x_sp τ hτ).trans ?_⟩
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)) hCn
    · have hk := hτ k; positivity
    · exact pow_le_pow_left₀ (by have hk := hτ k; positivity)
        (by linarith [norm_nonneg (τ k)]) M_n

noncomputable def osMultiTimeData_of_linearGrowth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    OSMultiTimeData hOS where
  H := osMultiTimeH_of_linearGrowth hOS hlg
  differentiableOn := differentiableOn_osMultiTimeH_of_linearGrowth hOS hlg
  continuousOn := continuousOn_osMultiTimeH_of_linearGrowth hOS hlg
  real_eq_schwinger := osMultiTimeH_of_linearGrowth_real_eq_schwinger hOS hlg
  spatial_shift := osMultiTimeH_of_linearGrowth_spatial_shift hOS hlg
  spinorRot := osMultiTimeH_of_linearGrowth_spinorRot hOS hlg
  growth_bound := exists_osMultiTimeH_of_linearGrowth_growth_bound hOS hlg

noncomputable def osMultiTimeTubeH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ) (z_t : Fin n → ℂ) : ℂ :=
  D_mt.H n α x_sp (osTauOfTimeZ n z_t)

theorem differentiableOn_osMultiTimeTubeH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ) :
    DifferentiableOn ℂ (osMultiTimeTubeH hOS D_mt n α x_sp) (osTimeOrderedC n) :=
  (D_mt.differentiableOn n α x_sp).comp
    (osTauOfTimeZCLM n).differentiableOn
    (fun z_t hz => (mem_osTimeOrderedC_iff n z_t).mp hz)

theorem continuousOn_osMultiTimeTubeH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) :
    ContinuousOn
      (fun p : (Fin n → Fin 3 → ℝ) × (Fin n → ℂ) =>
        osMultiTimeTubeH hOS D_mt n α p.1 p.2)
      (Set.univ ×ˢ osTimeOrderedC n) :=
  (D_mt.continuousOn n α).comp
    (continuous_fst.prodMk ((osTauOfTimeZCLM n).continuous.comp continuous_snd)).continuousOn
    (fun p hp => ⟨trivial, (mem_osTimeOrderedC_iff n p.2).mp hp.2⟩)

lemma continuous_osMultiTimeTubeH_zIm
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) {y_t : Fin n → ℝ} (hy : y_t ∈ osTimeOrderedR n) :
    Continuous (fun x : Fin n → Fin 4 → ℝ =>
      osMultiTimeTubeH hOS D_mt n α
        (fun i => spatialPart (x i)) (osTimeZIm n x y_t)) := by
  have h_sp : Continuous (fun x : Fin n → Fin 4 → ℝ => fun i => spatialPart (x i)) :=
    continuous_pi (fun i => continuous_pi (fun j =>
      (continuous_apply j.succ).comp (continuous_apply i)))
  have h_zt : Continuous (fun x : Fin n → Fin 4 → ℝ => osTimeZIm n x y_t) :=
    continuous_pi (fun i =>
      (Complex.continuous_ofReal.comp
        ((continuous_apply (0 : Fin 4)).comp (continuous_apply i))).add
        continuous_const)
  exact (continuousOn_osMultiTimeTubeH hOS D_mt n α).comp_continuous
    (h_sp.prodMk h_zt) (fun x => ⟨trivial, osTimeZIm_mem_osTimeOrderedC x hy⟩)

noncomputable def osTimeGapFactor (n : ℕ) (z_t : Fin n → ℂ) : ℝ :=
  ∏ k : Fin (n - 1),
    (1 + ((z_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im -
      (z_t ⟨k.val, fin_sub_one_lt k⟩).im)⁻¹)

lemma osTimeGapFactor_osTimeZIm_eq (n : ℕ) (x : Fin n → Fin 4 → ℝ) (y_t : Fin n → ℝ) :
    osTimeGapFactor n (osTimeZIm n x y_t) = osTimeGapFactor n (osTimeZIm n 0 y_t) := by
  unfold osTimeGapFactor
  refine Finset.prod_congr rfl (fun k _ => ?_)
  simp [osTimeZIm]

lemma osTimeGapFactor_nonneg {n : ℕ} {z_t : Fin n → ℂ} (hz : z_t ∈ osTimeOrderedC n) :
    0 ≤ osTimeGapFactor n z_t := by
  unfold osTimeGapFactor
  refine Finset.prod_nonneg (fun k _ => ?_)
  have hk : 0 < (z_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im -
      (z_t ⟨k.val, fin_sub_one_lt k⟩).im := sub_pos.mpr (hz k)
  positivity

noncomputable def osTimePolyFactor (n : ℕ) (z_t : Fin n → ℂ) : ℝ :=
  ∏ k : Fin (n - 1),
    (1 + ((osTauOfTimeZ n z_t k).re)⁻¹ + ‖osTauOfTimeZ n z_t k‖)

lemma osTimePolyFactor_nonneg {n : ℕ} {z_t : Fin n → ℂ} (hz : z_t ∈ osTimeOrderedC n) :
    0 ≤ osTimePolyFactor n z_t := by
  unfold osTimePolyFactor
  refine Finset.prod_nonneg (fun k _ => ?_)
  have hk : 0 < (osTauOfTimeZ n z_t k).re := (mem_osTimeOrderedC_iff n z_t).mp hz k
  positivity

lemma norm_osTauOfTimeZ_le {n : ℕ} (z_t : Fin n → ℂ) (k : Fin (n - 1)) :
    ‖osTauOfTimeZ n z_t k‖ ≤ 2 * ‖z_t‖ := by
  dsimp [osTauOfTimeZ]
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  calc ‖z_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩ - z_t ⟨k.val, fin_sub_one_lt k⟩‖
      ≤ ‖z_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩‖ + ‖z_t ⟨k.val, fin_sub_one_lt k⟩‖ :=
        norm_sub_le _ _
    _ ≤ ‖z_t‖ + ‖z_t‖ := add_le_add (norm_le_pi_norm z_t _) (norm_le_pi_norm z_t _)
    _ = 2 * ‖z_t‖ := by ring

lemma norm_osTimeZIm_le (n : ℕ) (x : Fin n → Fin 4 → ℝ) (y_t : Fin n → ℝ) :
    ‖osTimeZIm n x y_t‖ ≤ ‖x‖ + ‖y_t‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  dsimp [osTimeZIm]
  calc ‖(x i 0 : ℂ) + Complex.I * (y_t i : ℂ)‖
      ≤ ‖(x i 0 : ℂ)‖ + ‖Complex.I * (y_t i : ℂ)‖ := norm_add_le _ _
    _ = ‖x i 0‖ + ‖y_t i‖ := by simp [Complex.norm_real]
    _ ≤ ‖x‖ + ‖y_t‖ := add_le_add
        ((norm_le_pi_norm (x i) 0).trans (norm_le_pi_norm x i)) (norm_le_pi_norm y_t i)

lemma osTimePolyFactor_le_gap_mul_norm {n : ℕ} {z_t : Fin n → ℂ} (hz : z_t ∈ osTimeOrderedC n) :
    osTimePolyFactor n z_t ≤ osTimeGapFactor n z_t * (1 + 2 * ‖z_t‖) ^ (n - 1) := by
  unfold osTimePolyFactor osTimeGapFactor
  have h_pow : (1 + 2 * ‖z_t‖) ^ (n - 1) = ∏ _k : Fin (n - 1), (1 + 2 * ‖z_t‖) := by
    rw [Finset.prod_const, Finset.card_fin]
  rw [h_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
  · have hk : 0 < (osTauOfTimeZ n z_t k).re := (mem_osTimeOrderedC_iff n z_t).mp hz k
    positivity
  · rw [osTauOfTimeZ_re]
    have hk : 0 < (z_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im -
        (z_t ⟨k.val, fin_sub_one_lt k⟩).im := sub_pos.mpr (hz k)
    have hinv : 0 < ((z_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im -
        (z_t ⟨k.val, fin_sub_one_lt k⟩).im)⁻¹ := inv_pos.mpr hk
    have hτ := norm_osTauOfTimeZ_le z_t k
    nlinarith [norm_nonneg z_t]

lemma osTimePolyFactor_le_of_ball {n : ℕ} (x : Fin n → Fin 4 → ℝ) (y_t : Fin n → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {w : Fin n → ℂ} (hw_mem : w ∈ osTimeOrderedC n)
    (hw_dist : ‖w - osTimeZIm n x y_t‖ ≤ ρ) :
    osTimePolyFactor n w ≤
      osTimeGapFactor n w * (2 * (1 + ‖y_t‖ + ρ)) ^ (n - 1) * (1 + ‖x‖) ^ (n - 1) := by
  have hw_norm : ‖w‖ ≤ ‖x‖ + ‖y_t‖ + ρ := by
    have h_tri : ‖w‖ ≤ ‖w - osTimeZIm n x y_t‖ + ‖osTimeZIm n x y_t‖ := by
      simpa using norm_add_le (w - osTimeZIm n x y_t) (osTimeZIm n x y_t)
    linarith [norm_osTimeZIm_le n x y_t]
  have h1 : 1 + 2 * ‖w‖ ≤ (2 * (1 + ‖y_t‖ + ρ)) * (1 + ‖x‖) := by
    nlinarith [norm_nonneg x, norm_nonneg y_t]
  have hpow : (1 + 2 * ‖w‖) ^ (n - 1) ≤ (2 * (1 + ‖y_t‖ + ρ)) ^ (n - 1) * (1 + ‖x‖) ^ (n - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 (n - 1)
  calc osTimePolyFactor n w
      ≤ osTimeGapFactor n w * (1 + 2 * ‖w‖) ^ (n - 1) :=
        osTimePolyFactor_le_gap_mul_norm hw_mem
    _ ≤ osTimeGapFactor n w * ((2 * (1 + ‖y_t‖ + ρ)) ^ (n - 1) * (1 + ‖x‖) ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left hpow (osTimeGapFactor_nonneg hw_mem)
    _ = osTimeGapFactor n w * (2 * (1 + ‖y_t‖ + ρ)) ^ (n - 1) * (1 + ‖x‖) ^ (n - 1) := by ring

lemma norm_osMultiTimeTubeH_le
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    {n : ℕ} {C_n : ℝ} {M_n : ℕ}
    (h_bd : ∀ (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ) (τ : Fin (n - 1) → ℂ),
      (∀ k : Fin (n - 1), 0 < (τ k).re) →
      ‖D_mt.H n α x_sp τ‖ ≤
        C_n * ∏ k : Fin (n - 1), (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ M_n)
    (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ) {z_t : Fin n → ℂ}
    (hz : z_t ∈ osTimeOrderedC n) :
    ‖osMultiTimeTubeH hOS D_mt n α x_sp z_t‖ ≤
      C_n * (osTimePolyFactor n z_t) ^ M_n := by
  have h1 := h_bd α x_sp (osTauOfTimeZ n z_t) ((mem_osTimeOrderedC_iff n z_t).mp hz)
  rw [Finset.prod_pow] at h1
  simpa only [osMultiTimeTubeH, osTimePolyFactor] using h1

lemma exists_uniform_ball_in_osTimeOrderedC {n : ℕ} {y_t : Fin n → ℝ}
    (hy : y_t ∈ osTimeOrderedR n) :
    ∃ (ρ B_gap : ℝ), 0 < ρ ∧ 0 ≤ B_gap ∧
      ∀ (x : Fin n → Fin 4 → ℝ) {w : Fin n → ℂ},
        w ∈ Metric.ball (osTimeZIm n x y_t) ρ →
        w ∈ osTimeOrderedC n ∧ osTimeGapFactor n w ≤ B_gap := by
  by_cases hn : n ≤ 1
  · refine ⟨1, 1, zero_lt_one, zero_le_one, fun x w _ => ⟨fun k => ?_, ?_⟩⟩
    · exact False.elim (by have := k.isLt; omega)
    · unfold osTimeGapFactor
      have h_emp : (Finset.univ : Finset (Fin (n - 1))) = ∅ := by
        ext k
        exact False.elim (by have := k.isLt; omega)
      rw [h_emp, Finset.prod_empty]
  · have hn_pos : 0 < n - 1 := by omega
    have : Nonempty (Fin (n - 1)) := ⟨⟨0, hn_pos⟩⟩
    let g_fn : Fin (n - 1) → ℝ := fun k =>
      y_t ⟨k.val + 1, fin_sub_one_succ_lt k⟩ - y_t ⟨k.val, fin_sub_one_lt k⟩
    obtain ⟨k_min, _, hk_min⟩ := Finset.exists_min_image Finset.univ g_fn Finset.univ_nonempty
    have hg_pos : 0 < g_fn k_min := sub_pos.mpr (hy k_min)
    let ρ : ℝ := g_fn k_min / 4
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    let B_gap : ℝ := (1 + (g_fn k_min / 2)⁻¹) ^ (n - 1)
    refine ⟨ρ, B_gap, hρ_pos, by positivity, fun x w hw => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_gap : ∀ k : Fin (n - 1),
        g_fn k_min / 2 ≤
          (w ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im - (w ⟨k.val, fin_sub_one_lt k⟩).im := by
      intro k
      let i0 : Fin n := ⟨k.val, fin_sub_one_lt k⟩
      let i1 : Fin n := ⟨k.val + 1, fin_sub_one_succ_lt k⟩
      have hd0 : |(w i0).im - y_t i0| < ρ := by
        have h1 : |(w i0).im - (osTimeZIm n x y_t i0).im| ≤ ‖w i0 - osTimeZIm n x y_t i0‖ := by
          simpa using Complex.abs_im_le_norm (w i0 - osTimeZIm n x y_t i0)
        have h2 : (osTimeZIm n x y_t i0).im = y_t i0 := by simp [osTimeZIm]
        rw [h2] at h1
        exact h1.trans_lt ((norm_le_pi_norm (w - osTimeZIm n x y_t) i0).trans_lt hw)
      have hd1 : |(w i1).im - y_t i1| < ρ := by
        have h1 : |(w i1).im - (osTimeZIm n x y_t i1).im| ≤ ‖w i1 - osTimeZIm n x y_t i1‖ := by
          simpa using Complex.abs_im_le_norm (w i1 - osTimeZIm n x y_t i1)
        have h2 : (osTimeZIm n x y_t i1).im = y_t i1 := by simp [osTimeZIm]
        rw [h2] at h1
        exact h1.trans_lt ((norm_le_pi_norm (w - osTimeZIm n x y_t) i1).trans_lt hw)
      have hk_le : g_fn k_min ≤ y_t i1 - y_t i0 := hk_min k (Finset.mem_univ k)
      have h0' := (abs_lt.mp hd0).2
      have h1' := (abs_lt.mp hd1).1
      dsimp [ρ] at h0' h1'
      linarith
    have hw_mem : w ∈ osTimeOrderedC n := fun k => by linarith [hw_gap k]
    refine ⟨hw_mem, ?_⟩
    unfold osTimeGapFactor
    calc ∏ k : Fin (n - 1),
          (1 + ((w ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im -
            (w ⟨k.val, fin_sub_one_lt k⟩).im)⁻¹)
        ≤ ∏ _k : Fin (n - 1), (1 + (g_fn k_min / 2)⁻¹) := by
          refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
          · have hk := sub_pos.mpr (hw_mem k)
            positivity
          · gcongr
            exact hw_gap k
      _ = B_gap := by rw [Finset.prod_const, Finset.card_fin]

lemma norm_fderiv_osTimeOrderedC_le_of_ball_bound {n : ℕ}
    {H : (Fin n → ℂ) → ℂ} (h_diff : DifferentiableOn ℂ H (osTimeOrderedC n))
    {z₀ : Fin n → ℂ} {R B : ℝ} (hR : 0 < R) (_hB : 0 ≤ B)
    (h_sub : Metric.ball z₀ (2 * R) ⊆ osTimeOrderedC n)
    (h_bd : ∀ w ∈ Metric.ball z₀ (2 * R), ‖H w‖ ≤ B)
    (d : Fin n → ℂ) :
    ‖fderiv ℂ H z₀ d‖ ≤ ((‖d‖ + 1) / R) * B := by
  let r : ℝ := R / (‖d‖ + 1)
  have hd1_pos : 0 < ‖d‖ + 1 := by positivity
  have hr_pos : 0 < r := div_pos hR hd1_pos
  let φ : ℂ → ℂ := fun ζ => H (z₀ + ζ • d)
  have h_maps : Set.MapsTo (fun ζ : ℂ => z₀ + ζ • d) (Metric.ball 0 (2 * r))
      (Metric.ball z₀ (2 * R)) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖ζ‖ * ‖d‖ ≤ ‖ζ‖ * (‖d‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg ζ)
      _ < (2 * r) * (‖d‖ + 1) := mul_lt_mul_of_pos_right hζ hd1_pos
      _ = 2 * R := by dsimp [r]; field_simp [hd1_pos.ne']
  have hφ_diff2 : DifferentiableOn ℂ φ (Metric.ball 0 (2 * r)) :=
    (h_diff.mono h_sub).comp (differentiableOn_const z₀ |>.add
      (differentiableOn_id.smul_const d)) h_maps
  have h_cl_sub : closure (Metric.ball (0 : ℂ) r) ⊆ Metric.ball (0 : ℂ) (2 * r) :=
    Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by linarith))
  have hφ_dc : DiffContOnCl ℂ φ (Metric.ball 0 r) :=
    ⟨hφ_diff2.mono (Metric.ball_subset_ball (by linarith)),
      hφ_diff2.continuousOn.mono h_cl_sub⟩
  have hz0_mem : z₀ ∈ osTimeOrderedC n := h_sub (Metric.mem_ball_self (by linarith))
  have hdf_z0 : HasFDerivAt H (fderiv ℂ H z₀) z₀ :=
    (h_diff.differentiableAt ((isOpen_osTimeOrderedC n).mem_nhds hz0_mem)).hasFDerivAt
  have hd_aff : HasDerivAt (fun ζ : ℂ => z₀ + ζ • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const d).const_add z₀
  have hφ_deriv0 : deriv φ 0 = fderiv ℂ H z₀ d := by
    have hz0_eq : z₀ + (0 : ℂ) • d = z₀ := by simp
    have hdf_z0' : HasFDerivAt H (fderiv ℂ H z₀) (z₀ + (0 : ℂ) • d) := hz0_eq.symm ▸ hdf_z0
    exact (hdf_z0'.comp_hasDerivAt 0 hd_aff).deriv
  rw [← hφ_deriv0]
  have h_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖φ ζ‖ ≤ B := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    refine h_bd _ (h_maps ?_)
    rw [Metric.mem_ball, dist_zero_right, hζ_norm]
    linarith
  have h_cauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hφ_dc h_sph
  refine h_cauchy.trans (le_of_eq ?_)
  dsimp [r]
  field_simp [hR.ne', hd1_pos.ne']

lemma integrable_osMultiTimeTubeH_mul_schwartz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    {n : ℕ} (α : Fin n → ι) {y_t : Fin n → ℝ} (hy : y_t ∈ osTimeOrderedR n)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    Integrable (fun x : Fin n → Fin 4 → ℝ =>
      osMultiTimeTubeH hOS D_mt n α
        (fun i => spatialPart (x i)) (osTimeZIm n x y_t) * g x) volume := by
  obtain ⟨C_n, M_n, hCn, h_bd⟩ := D_mt.growth_bound n
  let K : ℝ := C_n * (osTimeGapFactor n (osTimeZIm n 0 y_t) * (2 * (1 + ‖y_t‖)) ^ (n - 1)) ^ M_n
  refine ((integrable_one_add_norm_pow_mul_schwartz n ((n - 1) * M_n) g).const_mul K).mono'
    ((continuous_osMultiTimeTubeH_zIm hOS D_mt n α hy).mul
      g.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => ?_))
  rw [norm_mul]
  have h_mem := osTimeZIm_mem_osTimeOrderedC x hy
  have h1 := norm_osMultiTimeTubeH_le hOS D_mt h_bd α (fun i => spatialPart (x i)) h_mem
  have h2 := osTimePolyFactor_le_of_ball x y_t le_rfl h_mem (by simp)
  rw [add_zero, osTimeGapFactor_osTimeZIm_eq n x y_t] at h2
  have h3 : (osTimePolyFactor n (osTimeZIm n x y_t)) ^ M_n ≤
      (osTimeGapFactor n (osTimeZIm n 0 y_t) * (2 * (1 + ‖y_t‖)) ^ (n - 1)) ^ M_n *
        (1 + ‖x‖) ^ ((n - 1) * M_n) := by
    have hp := pow_le_pow_left₀ (osTimePolyFactor_nonneg h_mem) h2 M_n
    rwa [mul_pow, ← pow_mul] at hp
  have h4 : ‖osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)) (osTimeZIm n x y_t)‖ ≤
      K * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
    calc _ ≤ C_n * ((osTimeGapFactor n (osTimeZIm n 0 y_t) * (2 * (1 + ‖y_t‖)) ^ (n - 1)) ^ M_n *
              (1 + ‖x‖) ^ ((n - 1) * M_n)) := h1.trans (mul_le_mul_of_nonneg_left h3 hCn)
      _ = K * (1 + ‖x‖) ^ ((n - 1) * M_n) := by dsimp [K]; ring
  calc ‖osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)) (osTimeZIm n x y_t)‖ * ‖g x‖
      ≤ (K * (1 + ‖x‖) ^ ((n - 1) * M_n)) * ‖g x‖ :=
        mul_le_mul_of_nonneg_right h4 (norm_nonneg (g x))
    _ = K * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖) := by ring

lemma aestronglyMeasurable_fderiv_osMultiTimeTubeH_zIm
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    {n : ℕ} (α : Fin n → ι) {y_t : Fin n → ℝ} (hy : y_t ∈ osTimeOrderedR n)
    (d_c : Fin n → ℂ) :
    AEStronglyMeasurable (fun x : Fin n → Fin 4 → ℝ =>
      fderiv ℂ (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
        (osTimeZIm n x y_t) d_c) volume := by
  obtain ⟨ρ, _, hρ_pos, _, h_ball⟩ := exists_uniform_ball_in_osTimeOrderedC hy
  let r₀ : ℝ := ρ / 2
  have hr₀_pos : 0 < r₀ := half_pos hρ_pos
  let eps_seq : ℕ → ℝ := fun k => (r₀ / (‖d_c‖ + 1)) / ((k : ℝ) + 1)
  have heps_pos : ∀ k : ℕ, 0 < eps_seq k := fun k => by dsimp [eps_seq]; positivity
  have heps_tend : Tendsto eps_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [eps_seq, div_eq_mul_inv] using h1.const_mul (r₀ / (‖d_c‖ + 1))
  let F_fn : (Fin n → Fin 4 → ℝ) → (Fin n → ℂ) → ℂ :=
    fun x z_t => osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)) z_t
  let q_seq : ℕ → (Fin n → Fin 4 → ℝ) → ℂ := fun k x =>
    ((eps_seq k : ℂ))⁻¹ *
      (F_fn x (osTimeZIm n x y_t + (eps_seq k : ℂ) • d_c) - F_fn x (osTimeZIm n x y_t))
  have h_mem_shift : ∀ (k : ℕ) (x : Fin n → Fin 4 → ℝ),
      osTimeZIm n x y_t + (eps_seq k : ℂ) • d_c ∈ osTimeOrderedC n := by
    intro k x
    refine (h_ball x ?_).1
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (heps_pos k).le]
    have h_le : eps_seq k ≤ r₀ / (‖d_c‖ + 1) := by
      dsimp [eps_seq]
      exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc eps_seq k * ‖d_c‖
        ≤ (r₀ / (‖d_c‖ + 1)) * (‖d_c‖ + 1) :=
          mul_le_mul h_le (by linarith) (norm_nonneg d_c) (by positivity)
      _ = r₀ := div_mul_cancel₀ r₀ (by positivity)
      _ < ρ := half_lt_self hρ_pos
  have hq_meas : ∀ k : ℕ, AEStronglyMeasurable (q_seq k) volume := by
    intro k
    have h_sp : Continuous (fun x : Fin n → Fin 4 → ℝ => fun i => spatialPart (x i)) :=
      continuous_pi (fun i => continuous_pi (fun j =>
        (continuous_apply j.succ).comp (continuous_apply i)))
    have h_zt : Continuous (fun x : Fin n → Fin 4 → ℝ => osTimeZIm n x y_t) :=
      continuous_pi (fun i =>
        (Complex.continuous_ofReal.comp
          ((continuous_apply (0 : Fin 4)).comp (continuous_apply i))).add continuous_const)
    have h_c1 : Continuous (fun x => F_fn x (osTimeZIm n x y_t + (eps_seq k : ℂ) • d_c)) :=
      (continuousOn_osMultiTimeTubeH hOS D_mt n α).comp_continuous
        (h_sp.prodMk (h_zt.add continuous_const))
        (fun x => ⟨trivial, h_mem_shift k x⟩)
    have h_c2 : Continuous (fun x => F_fn x (osTimeZIm n x y_t)) :=
      continuous_osMultiTimeTubeH_zIm hOS D_mt n α hy
    exact (continuous_const.mul (h_c1.sub h_c2)).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hq_meas
    (Filter.Eventually.of_forall (fun x => ?_))
  have hz_mem : osTimeZIm n x y_t ∈ osTimeOrderedC n := osTimeZIm_mem_osTimeOrderedC x hy
  have hdf : HasFDerivAt (F_fn x) (fderiv ℂ (F_fn x) (osTimeZIm n x y_t)) (osTimeZIm n x y_t) :=
    ((differentiableOn_osMultiTimeTubeH hOS D_mt n α
      (fun i => spatialPart (x i))).differentiableAt
      ((isOpen_osTimeOrderedC n).mem_nhds hz_mem)).hasFDerivAt
  have hd_line : HasDerivAt (fun s : ℝ => osTimeZIm n x y_t + (s : ℂ) • d_c) d_c 0 := by
    have hc : HasDerivAt (fun s : ℝ => (s : ℂ) • d_c) ((1 : ℂ) • d_c) 0 :=
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := 0)).smul_const d_c
    simpa using hc.const_add (osTimeZIm n x y_t)
  have hz0_eq : osTimeZIm n x y_t + (0 : ℂ) • d_c = osTimeZIm n x y_t := by simp
  have hdf' : HasFDerivAt (F_fn x) (fderiv ℂ (F_fn x) (osTimeZIm n x y_t))
      (osTimeZIm n x y_t + (0 : ℂ) • d_c) := hz0_eq.symm ▸ hdf
  have hd_comp : HasDerivAt (fun s : ℝ => F_fn x (osTimeZIm n x y_t + (s : ℂ) • d_c))
      (fderiv ℂ (F_fn x) (osTimeZIm n x y_t) d_c) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] using
      (hdf'.restrictScalars ℝ).comp_hasDerivAt 0 hd_line
  have h_slope := hd_comp.tendsto_slope_zero
  have h_sub_pos : Tendsto eps_seq atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within eps_seq heps_tend
      (Filter.Eventually.of_forall (fun k => (heps_pos k).ne'))
  have h_lim := h_slope.comp h_sub_pos
  refine h_lim.congr (fun k => ?_)
  dsimp [Function.comp_def, q_seq]
  simp

lemma hasDerivAt_osMultiTimeTubeH_schwartz
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    {n : ℕ} (α : Fin n → ι) (y₀ d_t : Fin n → ℝ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    {s : ℝ} (hs : y₀ + s • d_t ∈ osTimeOrderedR n) :
    HasDerivAt
      (fun τ : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) * g x)
      (Complex.I * ∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + s • d_t)) *
          (schwartzDirDerivCLM n (-(fun i => euclidTimeVec (d_t i))) g) x) s := by
  obtain ⟨C_n, M_n, hCn, h_bd⟩ := D_mt.growth_bound n
  obtain ⟨ρ, B_gap, hρ_pos, hB_nn, h_ball⟩ := exists_uniform_ball_in_osTimeOrderedC hs
  let ys : Fin n → ℝ := y₀ + s • d_t
  let d : Fin n → Fin 4 → ℝ := fun i => euclidTimeVec (d_t i)
  let d_c : Fin n → ℂ := fun i => (d_t i : ℂ)
  let R₀ : ℝ := ρ / 4
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  let δ : ℝ := min 1 (R₀ / (‖d_t‖ + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hR₀_pos (by positivity))
  let B_H : ℝ := C_n * (B_gap * (2 * (1 + ‖ys‖ + ρ)) ^ (n - 1)) ^ M_n
  have hBH_nn : 0 ≤ B_H := by dsimp [B_H]; positivity
  let K_der : ℝ := ((‖d_c‖ + 1) / R₀) * B_H
  have h_c_bd : ∀ (x : Fin n → Fin 4 → ℝ) {z_t : Fin n → ℂ},
      ‖z_t - osTimeZIm n x ys‖ < R₀ →
      ‖fderiv ℂ (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
        z_t d_c‖ ≤ K_der * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
    intro x z_t hz_lt
    have h_sub2 : Metric.ball z_t (2 * R₀) ⊆ osTimeOrderedC n := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      refine (h_ball x ?_).1
      rw [Metric.mem_ball, dist_eq_norm]
      have h_tri : ‖w - osTimeZIm n x ys‖ ≤ ‖w - z_t‖ + ‖z_t - osTimeZIm n x ys‖ := by
        simpa using norm_add_le (w - z_t) (z_t - osTimeZIm n x ys)
      dsimp [R₀] at hw hz_lt
      linarith
    have h_bd2 : ∀ w ∈ Metric.ball z_t (2 * R₀),
        ‖osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)) w‖ ≤
          B_H * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_ρ : w ∈ Metric.ball (osTimeZIm n x ys) ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h_tri : ‖w - osTimeZIm n x ys‖ ≤ ‖w - z_t‖ + ‖z_t - osTimeZIm n x ys‖ := by
          simpa using norm_add_le (w - z_t) (z_t - osTimeZIm n x ys)
        dsimp [R₀] at hw hz_lt
        linarith
      obtain ⟨hw_mem, hw_gap⟩ := h_ball x hw_ρ
      have h_dist_le : ‖w - osTimeZIm n x ys‖ ≤ ρ := by
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.mp hw_ρ).le
      have h_poly := osTimePolyFactor_le_of_ball x ys hρ_pos.le hw_mem h_dist_le
      have h_poly_le : osTimePolyFactor n w ≤
          (B_gap * (2 * (1 + ‖ys‖ + ρ)) ^ (n - 1)) * (1 + ‖x‖) ^ (n - 1) :=
        h_poly.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hw_gap (by positivity)) (by positivity))
      have h_pow := pow_le_pow_left₀ (osTimePolyFactor_nonneg hw_mem) h_poly_le M_n
      rw [mul_pow, ← pow_mul] at h_pow
      calc ‖osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)) w‖
          ≤ C_n * (osTimePolyFactor n w) ^ M_n :=
            norm_osMultiTimeTubeH_le hOS D_mt h_bd α _ hw_mem
        _ ≤ C_n * ((B_gap * (2 * (1 + ‖ys‖ + ρ)) ^ (n - 1)) ^ M_n *
              (1 + ‖x‖) ^ ((n - 1) * M_n)) := mul_le_mul_of_nonneg_left h_pow hCn
        _ = B_H * (1 + ‖x‖) ^ ((n - 1) * M_n) := by dsimp [B_H]; ring
    have h_fder := norm_fderiv_osTimeOrderedC_le_of_ball_bound
      (differentiableOn_osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
      hR₀_pos (mul_nonneg hBH_nn (by positivity)) h_sub2 h_bd2 d_c
    exact h_fder.trans_eq (by dsimp [K_der]; ring)
  have h_im_deriv : HasDerivAt
      (fun τ : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) * g x)
      (∫ x : Fin n → Fin 4 → ℝ,
        (Complex.I * fderiv ℂ
          (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
          (osTimeZIm n x ys) d_c) * g x) s := by
    have h_nhds_s : Set.Ioo (s - δ) (s + δ) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun τ x => osMultiTimeTubeH hOS D_mt n α
        (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) * g x)
      (F' := fun τ x => (Complex.I * fderiv ℂ
        (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
        (osTimeZIm n x (y₀ + τ • d_t)) d_c) * g x)
      (bound := fun x => K_der * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖))
      h_nhds_s ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [h_nhds_s] with τ hτ
      have hτ_lt : |τ - s| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hτ_ord : y₀ + τ • d_t ∈ osTimeOrderedR n := by
        intro k
        have hw_mem : osTimeZIm n 0 (y₀ + τ • d_t) ∈ osTimeOrderedC n := by
          refine (h_ball 0 ?_).1
          rw [Metric.mem_ball, dist_eq_norm]
          have h_sub : ‖osTimeZIm n 0 (y₀ + τ • d_t) - osTimeZIm n 0 ys‖ ≤ |τ - s| * ‖d_t‖ := by
            refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
            simp only [Pi.sub_apply]
            have h_eq : osTimeZIm n 0 (y₀ + τ • d_t) i - osTimeZIm n 0 ys i =
                Complex.I * (((τ - s) * d_t i : ℝ) : ℂ) := by
              dsimp [osTimeZIm, ys]
              push_cast
              ring
            rw [h_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (d_t i)]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm d_t i) (abs_nonneg _)
          have hδ_le : δ ≤ R₀ / (‖d_t‖ + 1) := min_le_right _ _
          have h1 : |τ - s| * ‖d_t‖ < R₀ := by
            calc |τ - s| * ‖d_t‖ ≤ |τ - s| * (‖d_t‖ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
              _ < (R₀ / (‖d_t‖ + 1)) * (‖d_t‖ + 1) :=
                  mul_lt_mul_of_pos_right (hτ_lt.trans_le hδ_le) (by positivity)
              _ = R₀ := div_mul_cancel₀ R₀ (by positivity)
          dsimp [R₀] at h1
          linarith
        simpa [osTimeZIm] using hw_mem k
      exact (integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α hτ_ord
        g).aestronglyMeasurable
    · exact integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α hs g
    · exact ((aestronglyMeasurable_fderiv_osMultiTimeTubeH_zIm hOS D_mt α hs
        d_c).const_mul Complex.I).mul g.continuous.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun x τ hτ => ?_)
      have hτ_lt : |τ - s| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hz_lt : ‖osTimeZIm n x (y₀ + τ • d_t) - osTimeZIm n x ys‖ < R₀ := by
        have h_sub : ‖osTimeZIm n x (y₀ + τ • d_t) - osTimeZIm n x ys‖ ≤ |τ - s| * ‖d_t‖ := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
          simp only [Pi.sub_apply]
          have h_eq : osTimeZIm n x (y₀ + τ • d_t) i - osTimeZIm n x ys i =
              Complex.I * (((τ - s) * d_t i : ℝ) : ℂ) := by
            dsimp [osTimeZIm, ys]
            push_cast
            ring
          rw [h_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (d_t i)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm d_t i) (abs_nonneg _)
        have hδ_le : δ ≤ R₀ / (‖d_t‖ + 1) := min_le_right _ _
        calc ‖osTimeZIm n x (y₀ + τ • d_t) - osTimeZIm n x ys‖
            ≤ |τ - s| * (‖d_t‖ + 1) :=
              h_sub.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
          _ < (R₀ / (‖d_t‖ + 1)) * (‖d_t‖ + 1) :=
              mul_lt_mul_of_pos_right (hτ_lt.trans_le hδ_le) (by positivity)
          _ = R₀ := div_mul_cancel₀ R₀ (by positivity)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      calc _ ≤ (K_der * (1 + ‖x‖) ^ ((n - 1) * M_n)) * ‖g x‖ :=
            mul_le_mul_of_nonneg_right (h_c_bd x hz_lt) (norm_nonneg (g x))
        _ = K_der * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖) := by ring
    · exact (integrable_one_add_norm_pow_mul_schwartz n ((n - 1) * M_n) g).const_mul K_der
    · refine Filter.Eventually.of_forall (fun x τ hτ => ?_)
      have hτ_lt : |τ - s| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hz_mem : osTimeZIm n x (y₀ + τ • d_t) ∈ osTimeOrderedC n := by
        refine (h_ball x ?_).1
        rw [Metric.mem_ball, dist_eq_norm]
        have h_sub : ‖osTimeZIm n x (y₀ + τ • d_t) - osTimeZIm n x ys‖ ≤ |τ - s| * ‖d_t‖ := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
          simp only [Pi.sub_apply]
          have h_eq : osTimeZIm n x (y₀ + τ • d_t) i - osTimeZIm n x ys i =
              Complex.I * (((τ - s) * d_t i : ℝ) : ℂ) := by
            dsimp [osTimeZIm, ys]
            push_cast
            ring
          rw [h_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (d_t i)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm d_t i) (abs_nonneg _)
        have hδ_le : δ ≤ R₀ / (‖d_t‖ + 1) := min_le_right _ _
        have h1 : |τ - s| * ‖d_t‖ < R₀ := by
          calc |τ - s| * ‖d_t‖ ≤ |τ - s| * (‖d_t‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            _ < (R₀ / (‖d_t‖ + 1)) * (‖d_t‖ + 1) :=
                mul_lt_mul_of_pos_right (hτ_lt.trans_le hδ_le) (by positivity)
            _ = R₀ := div_mul_cancel₀ R₀ (by positivity)
        dsimp [R₀] at h1
        linarith
      have hdf_zt : HasFDerivAt
          (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
          (fderiv ℂ (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
            (osTimeZIm n x (y₀ + τ • d_t)))
          (osTimeZIm n x (y₀ + τ • d_t)) :=
        ((differentiableOn_osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i))).differentiableAt
          ((isOpen_osTimeOrderedC n).mem_nhds hz_mem)).hasFDerivAt
      have hd_line : HasDerivAt (fun u : ℝ => osTimeZIm n x (y₀ + u • d_t))
          (Complex.I • d_c) τ := by
        rw [hasDerivAt_pi]
        intro i
        have hr : HasDerivAt (fun u : ℝ => y₀ i + u * d_t i) (d_t i) τ := by
          simpa using ((hasDerivAt_id τ).mul_const (d_t i)).const_add (y₀ i)
        have hc := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hr).const_mul
          Complex.I).const_add (x i 0 : ℂ)
        simpa [osTimeZIm, d_c] using hc
      have hd_H : HasDerivAt
          (fun u : ℝ => osMultiTimeTubeH hOS D_mt n α
            (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + u • d_t)))
          (Complex.I * fderiv ℂ
            (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
            (osTimeZIm n x (y₀ + τ • d_t)) d_c) τ := by
        have hc := (hdf_zt.restrictScalars ℝ).comp_hasDerivAt τ hd_line
        rwa [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul] at hc
      exact hd_H.mul_const (g x)
  have h_sp_shift : ∀ (x : Fin n → Fin 4 → ℝ) (r : ℝ),
      (fun i => spatialPart ((x + r • d) i)) = fun i => spatialPart (x i) := by
    intro x r
    ext i j
    simp [d, euclidTimeVec, spatialPart]
  let G_re : ℝ → ℂ := fun r => ∫ x : Fin n → Fin 4 → ℝ,
    osMultiTimeTubeH hOS D_mt n α
      (fun i => spatialPart ((x + r • d) i)) (osTimeZIm n (x + r • d) ys) * g x
  have h_re1 : HasDerivAt G_re
      (∫ x : Fin n → Fin 4 → ℝ,
        fderiv ℂ (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
          (osTimeZIm n x ys) d_c * g x) 0 := by
    have h_nhds0 : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
    have h_fn_re : G_re = fun r => ∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n (x + r • d) ys) * g x := by
      ext r
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp only
      rw [h_sp_shift]
    rw [h_fn_re]
    have h_val0 : (∫ x : Fin n → Fin 4 → ℝ,
        fderiv ℂ (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
          (osTimeZIm n x ys) d_c * g x) =
        ∫ x : Fin n → Fin 4 → ℝ,
          fderiv ℂ (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
            (osTimeZIm n (x + (0 : ℝ) • d) ys) d_c * g x := by
      simp only [zero_smul, add_zero]
    rw [h_val0]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun r x => osMultiTimeTubeH hOS D_mt n α
        (fun i => spatialPart (x i)) (osTimeZIm n (x + r • d) ys) * g x)
      (F' := fun r x => fderiv ℂ
        (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
        (osTimeZIm n (x + r • d) ys) d_c * g x)
      (bound := fun x => K_der * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖))
      h_nhds0 ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [h_nhds0] with r _
      have hc : Continuous (fun x : Fin n → Fin 4 → ℝ =>
          osMultiTimeTubeH hOS D_mt n α
            (fun i => spatialPart (x i)) (osTimeZIm n (x + r • d) ys)) := by
        have hc0 := (continuous_osMultiTimeTubeH_zIm hOS D_mt n α hs).comp
          (continuous_id.add (continuous_const (y := r • d)))
        exact hc0.congr (fun x => by
          change osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart ((x + r • d) i)) (osTimeZIm n (x + r • d) ys) = _
          rw [h_sp_shift])
      exact (hc.mul g.continuous).aestronglyMeasurable
    · simpa using integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α hs g
    · simp only [zero_smul, add_zero]
      exact (aestronglyMeasurable_fderiv_osMultiTimeTubeH_zIm hOS D_mt α hs d_c).mul
        g.continuous.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun x r hr => ?_)
      have hr_lt : |r| < δ := abs_lt.mpr hr
      have hz_lt : ‖osTimeZIm n (x + r • d) ys - osTimeZIm n x ys‖ < R₀ := by
        have h_sub : ‖osTimeZIm n (x + r • d) ys - osTimeZIm n x ys‖ ≤ |r| * ‖d_t‖ := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
          simp only [Pi.sub_apply]
          have h_eq : osTimeZIm n (x + r • d) ys i - osTimeZIm n x ys i =
              ((r * d_t i : ℝ) : ℂ) := by
            dsimp [osTimeZIm, d, euclidTimeVec]
            push_cast
            ring
          rw [h_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (d_t i)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm d_t i) (abs_nonneg _)
        have hδ_le : δ ≤ R₀ / (‖d_t‖ + 1) := min_le_right _ _
        calc ‖osTimeZIm n (x + r • d) ys - osTimeZIm n x ys‖
            ≤ |r| * (‖d_t‖ + 1) :=
              h_sub.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
          _ < (R₀ / (‖d_t‖ + 1)) * (‖d_t‖ + 1) :=
              mul_lt_mul_of_pos_right (hr_lt.trans_le hδ_le) (by positivity)
          _ = R₀ := div_mul_cancel₀ R₀ (by positivity)
      rw [norm_mul]
      calc _ ≤ (K_der * (1 + ‖x‖) ^ ((n - 1) * M_n)) * ‖g x‖ :=
            mul_le_mul_of_nonneg_right (h_c_bd x hz_lt) (norm_nonneg (g x))
        _ = K_der * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖) := by ring
    · exact (integrable_one_add_norm_pow_mul_schwartz n ((n - 1) * M_n) g).const_mul K_der
    · refine Filter.Eventually.of_forall (fun x r _ => ?_)
      have hz_mem : osTimeZIm n (x + r • d) ys ∈ osTimeOrderedC n :=
        osTimeZIm_mem_osTimeOrderedC (x + r • d) hs
      have hdf_zr : HasFDerivAt
          (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
          (fderiv ℂ (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
            (osTimeZIm n (x + r • d) ys))
          (osTimeZIm n (x + r • d) ys) :=
        ((differentiableOn_osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i))).differentiableAt
          ((isOpen_osTimeOrderedC n).mem_nhds hz_mem)).hasFDerivAt
      have hd_line : HasDerivAt (fun τ : ℝ => osTimeZIm n (x + τ • d) ys) d_c r := by
        rw [hasDerivAt_pi]
        intro i
        have hr' : HasDerivAt (fun τ : ℝ => x i 0 + τ * d_t i) (d_t i) r := by
          simpa using ((hasDerivAt_id r).mul_const (d_t i)).const_add (x i 0)
        have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hr').add_const
          (Complex.I * (ys i : ℂ))
        simpa [osTimeZIm, d, euclidTimeVec, d_c] using hc
      exact ((hdf_zr.restrictScalars ℝ).comp_hasDerivAt r hd_line).mul_const (g x)
  have hG_shift : ∀ r : ℝ, G_re r = ∫ x : Fin n → Fin 4 → ℝ,
      osMultiTimeTubeH hOS D_mt n α
        (fun i => spatialPart (x i)) (osTimeZIm n x ys) * g (x - r • d) := by
    intro r
    change (∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart ((x + r • d) i)) (osTimeZIm n (x + r • d) ys) * g x) = _
    have h_eq : (fun x : Fin n → Fin 4 → ℝ =>
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart ((x + r • d) i)) (osTimeZIm n (x + r • d) ys) * g x) =
        fun x => osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart ((x + r • d) i)) (osTimeZIm n (x + r • d) ys) *
          g ((x + r • d) - r • d) := by
      ext x
      rw [add_sub_cancel_right]
    rw [h_eq]
    exact MeasureTheory.integral_add_right_eq_self
      (fun u => osMultiTimeTubeH hOS D_mt n α
        (fun i => spatialPart (u i)) (osTimeZIm n u ys) * g (u - r • d)) (r • d)
  let dg := schwartzDirDerivCLM n (-d) g
  let P_int : ℕ := (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower
  let P_tot : ℕ := (n - 1) * M_n + P_int
  let S_dg : ℝ := (2 : ℝ) ^ P_tot *
    (SchwartzMap.seminorm ℝ 0 0 dg + SchwartzMap.seminorm ℝ P_tot 0 dg)
  let K_H0 : ℝ := C_n * (osTimeGapFactor n (osTimeZIm n 0 ys) * (2 * (1 + ‖ys‖)) ^ (n - 1)) ^ M_n
  let K_g : ℝ := K_H0 * (S_dg * (1 + ‖d‖) ^ P_tot)
  have hKH0_nn : 0 ≤ K_H0 := by
    have hgnn := osTimeGapFactor_nonneg (osTimeZIm_mem_osTimeOrderedC 0 hs)
    dsimp [K_H0]; positivity
  have h_re2 : HasDerivAt G_re
      (∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x ys) * dg x) 0 := by
    rw [funext hG_shift]
    have h_nhds1 : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have h_val1 : (∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x ys) * dg x) =
        ∫ x : Fin n → Fin 4 → ℝ,
          osMultiTimeTubeH hOS D_mt n α
            (fun i => spatialPart (x i)) (osTimeZIm n x ys) * dg (x - (0 : ℝ) • d) := by
      simp only [zero_smul, sub_zero]
    rw [h_val1]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun r x => osMultiTimeTubeH hOS D_mt n α
        (fun i => spatialPart (x i)) (osTimeZIm n x ys) * g (x - r • d))
      (F' := fun r x => osMultiTimeTubeH hOS D_mt n α
        (fun i => spatialPart (x i)) (osTimeZIm n x ys) * dg (x - r • d))
      (bound := fun x => K_g * (1 + ‖x‖) ^ (-(P_int : ℝ)))
      h_nhds1 ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [h_nhds1] with r _
      exact ((continuous_osMultiTimeTubeH_zIm hOS D_mt n α hs).mul
        (g.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    · simpa using integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α hs g
    · simp only [zero_smul, sub_zero]
      exact (integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α hs
        dg).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun x r hr => ?_)
      have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨hr.1.le, hr.2.le⟩
      have h_Hz : ‖osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x ys)‖ ≤
            K_H0 * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
        have h_mem := osTimeZIm_mem_osTimeOrderedC x hs
        have h1 := norm_osMultiTimeTubeH_le hOS D_mt h_bd α (fun i => spatialPart (x i)) h_mem
        have h2 := osTimePolyFactor_le_of_ball x ys le_rfl h_mem (by rw [sub_self, norm_zero])
        rw [add_zero, osTimeGapFactor_osTimeZIm_eq n x ys] at h2
        have hp := pow_le_pow_left₀ (osTimePolyFactor_nonneg h_mem) h2 M_n
        rw [mul_pow, ← pow_mul] at hp
        calc _ ≤ C_n * ((osTimeGapFactor n (osTimeZIm n 0 ys) * (2 * (1 + ‖ys‖)) ^ (n - 1)) ^ M_n *
                  (1 + ‖x‖) ^ ((n - 1) * M_n)) := h1.trans (mul_le_mul_of_nonneg_left hp hCn)
          _ = K_H0 * (1 + ‖x‖) ^ ((n - 1) * M_n) := by dsimp [K_H0]; ring
      let u := x - r • d
      have hu_dg : (1 + ‖u‖) ^ P_tot * ‖dg u‖ ≤ S_dg := by
        have h00 : ‖u‖ ^ 0 * ‖dg u‖ ≤ SchwartzMap.seminorm ℝ 0 0 dg := by
          simpa [norm_iteratedFDeriv_zero] using dg.norm_iteratedFDeriv_le_seminorm ℝ 0 u
        have hL0 : ‖u‖ ^ P_tot * ‖dg u‖ ≤ SchwartzMap.seminorm ℝ P_tot 0 dg := by
          simpa [norm_iteratedFDeriv_zero] using dg.le_seminorm ℝ P_tot 0 u
        calc (1 + ‖u‖) ^ P_tot * ‖dg u‖
            ≤ ((2 : ℝ) ^ P_tot * (‖u‖ ^ 0 + ‖u‖ ^ P_tot)) * ‖dg u‖ :=
              mul_le_mul_of_nonneg_right (one_add_norm_pow_le_two_pow_mul P_tot u) (norm_nonneg _)
          _ = (2 : ℝ) ^ P_tot * (‖u‖ ^ 0 * ‖dg u‖ + ‖u‖ ^ P_tot * ‖dg u‖) := by ring
          _ ≤ S_dg :=
              mul_le_mul_of_nonneg_left (add_le_add h00 hL0) (by positivity)
      have hx_le : 1 + ‖x‖ ≤ (1 + ‖d‖) * (1 + ‖u‖) := by
        have hx_eq : x = u + r • d := by simp [u]
        have hx_norm : ‖x‖ ≤ ‖u‖ + ‖d‖ := by
          rw [hx_eq]
          calc ‖u + r • d‖ ≤ ‖u‖ + ‖r • d‖ := norm_add_le _ _
            _ = ‖u‖ + |r| * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖u‖ + 1 * ‖d‖ :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hr_abs (norm_nonneg d))
            _ = ‖u‖ + ‖d‖ := by ring
        nlinarith [norm_nonneg u, norm_nonneg d]
      have hx_pow : (1 + ‖x‖) ^ P_tot ≤ (1 + ‖d‖) ^ P_tot * (1 + ‖u‖) ^ P_tot :=
        (pow_le_pow_left₀ (by positivity) hx_le P_tot).trans_eq (mul_pow _ _ P_tot)
      have hx_dg_mul : ‖dg u‖ * (1 + ‖x‖) ^ P_tot ≤ S_dg * (1 + ‖d‖) ^ P_tot := by
        calc ‖dg u‖ * (1 + ‖x‖) ^ P_tot
            ≤ ‖dg u‖ * ((1 + ‖d‖) ^ P_tot * (1 + ‖u‖) ^ P_tot) :=
              mul_le_mul_of_nonneg_left hx_pow (norm_nonneg _)
          _ = (1 + ‖d‖) ^ P_tot * ((1 + ‖u‖) ^ P_tot * ‖dg u‖) := by ring
          _ ≤ (1 + ‖d‖) ^ P_tot * S_dg :=
              mul_le_mul_of_nonneg_left hu_dg (by positivity)
          _ = S_dg * (1 + ‖d‖) ^ P_tot := mul_comm _ _
      have hx_dg : (1 + ‖x‖) ^ ((n - 1) * M_n) * ‖dg u‖ ≤
          (S_dg * (1 + ‖d‖) ^ P_tot) * (1 + ‖x‖) ^ (-(P_int : ℝ)) := by
        have hx_pos_pow : 0 < (1 + ‖x‖) ^ P_int := by positivity
        have hrpow_eq : (1 + ‖x‖) ^ (-(P_int : ℝ)) = ((1 + ‖x‖) ^ P_int)⁻¹ := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
        rw [hrpow_eq, ← div_eq_mul_inv, le_div_iff₀ hx_pos_pow]
        have h_exp : (1 + ‖x‖) ^ ((n - 1) * M_n) * ‖dg u‖ * (1 + ‖x‖) ^ P_int =
            ‖dg u‖ * (1 + ‖x‖) ^ P_tot := by dsimp [P_tot]; rw [pow_add]; ring
        rw [h_exp]
        exact hx_dg_mul
      rw [norm_mul]
      calc ‖osMultiTimeTubeH hOS D_mt n α
            (fun i => spatialPart (x i)) (osTimeZIm n x ys)‖ * ‖dg (x - r • d)‖
          ≤ (K_H0 * (1 + ‖x‖) ^ ((n - 1) * M_n)) * ‖dg u‖ :=
            mul_le_mul_of_nonneg_right h_Hz (norm_nonneg _)
        _ = K_H0 * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖dg u‖) := by ring
        _ ≤ K_H0 * ((S_dg * (1 + ‖d‖) ^ P_tot) * (1 + ‖x‖) ^ (-(P_int : ℝ))) :=
            mul_le_mul_of_nonneg_left hx_dg hKH0_nn
        _ = K_g * (1 + ‖x‖) ^ (-(P_int : ℝ)) := by dsimp [K_g]; ring
    · exact ((volume : Measure (Fin n → Fin 4 → ℝ)).integrable_pow_neg_integrablePower).const_mul
        K_g
    · refine Filter.Eventually.of_forall (fun x r _ => ?_)
      have h_dg_eq : dg (x - r • d) =
          (fderiv ℝ g (x - r • d)) ((0 : Fin n → Fin 4 → ℝ) - (1 : ℝ) • d) := by
        simp [dg]
      rw [h_dg_eq]
      exact ((g.differentiableAt.hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_const r x).sub ((hasDerivAt_id r).smul_const d))).const_mul
          (osMultiTimeTubeH hOS D_mt n α
            (fun i => spatialPart (x i)) (osTimeZIm n x ys)))
  have h_eq_re := h_re1.unique h_re2
  have h_pull : (∫ x : Fin n → Fin 4 → ℝ,
      (Complex.I * fderiv ℂ
        (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
        (osTimeZIm n x ys) d_c) * g x) =
      Complex.I * ∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x ys) * dg x := by
    have h_assoc : (fun x : Fin n → Fin 4 → ℝ =>
        (Complex.I * fderiv ℂ
          (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
          (osTimeZIm n x ys) d_c) * g x) =
        fun x => Complex.I * (fderiv ℂ
          (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
          (osTimeZIm n x ys) d_c * g x) := by
      ext x
      exact mul_assoc _ _ _
    rw [h_assoc, MeasureTheory.integral_const_mul, h_eq_re]
  rwa [h_pull] at h_im_deriv

def osUnitTimeDir (n : ℕ) : Fin n → ℝ :=
  fun i => (i.val : ℝ)

lemma euclidTimeVec_osUnitTimeDir_eq_tubeImDir (n : ℕ) :
    (fun i : Fin n => euclidTimeVec (osUnitTimeDir n i)) =
      tubeImDir n unit_time_vector := by
  ext i μ
  fin_cases μ <;> simp [osUnitTimeDir, euclidTimeVec, tubeImDir, unit_time_vector]

lemma smul_osUnitTimeDir_mem_osTimeOrderedR (n : ℕ) {t : ℝ} (ht : 0 < t) :
    t • osUnitTimeDir n ∈ osTimeOrderedR n := by
  intro k
  dsimp [osUnitTimeDir]
  have hlt : (k.val : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k.val
  exact mul_lt_mul_of_pos_left hlt ht

noncomputable def osMultiTimeBoundaryH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (t : ℝ) : ℂ :=
  osMultiTimeTubeH hOS D_mt n α
    (fun i => spatialPart (x i)) (osTimeZIm n x (t • osUnitTimeDir n))

noncomputable def osBoundaryRayCoeff (n M_n : ℕ) (C_n : ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (j : ℕ) : ℝ :=
  C_n * (4 * ((n : ℝ) + 1)) ^ ((n - 1) * M_n) *
    schwartzPolyIntegralBound n ((n - 1) * M_n)
      (((schwartzDirDerivCLM n (-tubeImDir n unit_time_vector))^[j]) f)

lemma osBoundaryRayCoeff_nonneg {n M_n : ℕ} {C_n : ℝ} (hCn : 0 ≤ C_n)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (j : ℕ) :
    0 ≤ osBoundaryRayCoeff n M_n C_n f j :=
  mul_nonneg (mul_nonneg hCn (by positivity))
    (schwartzPolyIntegralBound_nonneg n ((n - 1) * M_n) _)


end

end QFT
