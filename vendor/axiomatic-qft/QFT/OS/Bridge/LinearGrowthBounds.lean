import QFT.OS.Vacuum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import QFT.OS.Bridge.WavepacketIsometry

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace Convolution
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma tubeBoundaryLine_eq_zImPoint (n : ℕ) (x : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t : ℝ) :
    tubeBoundaryLine n x v t = zImPoint n x (t • tubeImDir n v) := by
  ext i μ
  dsimp [tubeBoundaryLine, zImPoint, tubeImDir]
  push_cast
  ring

lemma diff_im_zImPoint (n : ℕ) (x y : Fin n → Fin 4 → ℝ) (i : Fin n) (hi : i.val + 1 < n) :
    diff_im n (zImPoint n x y) i hi = fun μ => y ⟨i.val + 1, hi⟩ μ - y i μ := by
  ext μ
  simp [diff_im, diff_z, zImPoint]

lemma zImPoint_mem_forward_tube_iff (n : ℕ) (x y : Fin n → Fin 4 → ℝ) :
    zImPoint n x y ∈ forward_tube_n n ↔ zImPoint n 0 y ∈ forward_tube_n n := by
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have hi' : diff_im n (zImPoint n x y) i hi ∈ forward_light_cone := h i hi
    change diff_im n (zImPoint n 0 y) i hi ∈ forward_light_cone
    rwa [diff_im_zImPoint, ← diff_im_zImPoint n 0 y i hi] at hi'
  · have hi' : diff_im n (zImPoint n 0 y) i hi ∈ forward_light_cone := h i hi
    change diff_im n (zImPoint n x y) i hi ∈ forward_light_cone
    rwa [diff_im_zImPoint, ← diff_im_zImPoint n x y i hi] at hi'

lemma tubeGapFactor_zImPoint_eq (n : ℕ) (x y : Fin n → Fin 4 → ℝ) :
    tubeGapFactor n (zImPoint n x y) = tubeGapFactor n (zImPoint n 0 y) := by
  unfold tubeGapFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [diff_im_zImPoint, diff_im_zImPoint]

lemma norm_zImPoint_le (n : ℕ) (x y : Fin n → Fin 4 → ℝ) :
    ‖zImPoint n x y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))).mpr fun i => ?_
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))).mpr fun μ => ?_
  dsimp [zImPoint]
  calc ‖(x i μ : ℂ) + Complex.I * (y i μ : ℂ)‖
      ≤ ‖(x i μ : ℂ)‖ + ‖Complex.I * (y i μ : ℂ)‖ := norm_add_le _ _
    _ = ‖x i μ‖ + ‖y i μ‖ := by simp [Complex.norm_real]
    _ ≤ ‖x‖ + ‖y‖ :=
      add_le_add ((norm_le_pi_norm (x i) μ).trans (norm_le_pi_norm x i))
        ((norm_le_pi_norm (y i) μ).trans (norm_le_pi_norm y i))

lemma norm_tubeImDir_le (n : ℕ) (v : Fin 4 → ℝ) :
    ‖tubeImDir n v‖ ≤ (n : ℝ) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_
  dsimp [tubeImDir]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i.val), ← Real.norm_eq_abs (v μ)]
  exact mul_le_mul (Nat.cast_le.mpr i.isLt.le) (norm_le_pi_norm v μ)
    (norm_nonneg _) (Nat.cast_nonneg n)

lemma tubeGapFactor_tubeBoundaryLine_pow_le (n N : ℕ) (x : Fin n → Fin 4 → ℝ)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (tubeGapFactor n (tubeBoundaryLine n x v t)) ^ N ≤
      (1 + (coneGap v)⁻¹) ^ ((n - 1) * N) / t ^ ((n - 1) * N) := by
  have hg_pos : 0 < coneGap v := coneGap_pos v hv
  have ht_pos : 0 < t := ht.1
  have h_term : ∀ j : Fin (n - 1),
      1 + (coneGap (diff_im n (tubeBoundaryLine n x v t)
          ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j)))⁻¹ ≤
        (1 + (coneGap v)⁻¹) / t := by
    intro j
    have h_diff : diff_im n (tubeBoundaryLine n x v t)
        ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j) = t • v := by
      rw [tubeBoundaryLine_eq_zImPoint, diff_im_zImPoint]
      ext μ
      dsimp [tubeImDir]
      push_cast
      ring
    rw [h_diff, coneGap_smul_of_nonneg ht_pos.le v, mul_inv]
    calc 1 + t⁻¹ * (coneGap v)⁻¹
        = (t + (coneGap v)⁻¹) / t := by field_simp [ht_pos.ne']
      _ ≤ (1 + (coneGap v)⁻¹) / t :=
        div_le_div_of_nonneg_right (by linarith [ht.2]) ht_pos.le
  have h_prod : tubeGapFactor n (tubeBoundaryLine n x v t) ≤
      ((1 + (coneGap v)⁻¹) / t) ^ (n - 1) := by
    unfold tubeGapFactor
    calc ∏ j : Fin (n - 1),
          (1 + (coneGap (diff_im n (tubeBoundaryLine n x v t)
            ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j)))⁻¹)
        ≤ ∏ _j : Fin (n - 1), ((1 + (coneGap v)⁻¹) / t) := by
          refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => h_term j)
          have hgj := coneGap_pos _
            (tubeBoundaryLine_mem_forward_tube n x v hv ht_pos
              ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j))
          exact add_nonneg zero_le_one (inv_nonneg.mpr hgj.le)
      _ = ((1 + (coneGap v)⁻¹) / t) ^ (n - 1) := by rw [Finset.prod_const, Finset.card_fin]
  have h_pow := pow_le_pow_left₀
    (tubeGapFactor_nonneg (tubeBoundaryLine_mem_forward_tube n x v hv ht_pos)) h_prod N
  rwa [← pow_mul, div_pow] at h_pow

lemma exists_uniform_ball_in_forward_tube {n : ℕ} {y : Fin n → Fin 4 → ℝ}
    (hy : zImPoint n 0 y ∈ forward_tube_n n) :
    ∃ (ρ B_gap : ℝ), 0 < ρ ∧ 0 ≤ B_gap ∧
      ∀ (x : Fin n → Fin 4 → ℝ) {w : Fin n → Fin 4 → ℂ},
        w ∈ Metric.ball (zImPoint n x y) ρ →
        w ∈ forward_tube_n n ∧ tubeGapFactor n w ≤ B_gap := by
  by_cases hn : n ≤ 1
  · refine ⟨1, 1, zero_lt_one, zero_le_one, fun x w _ => ⟨fun i hi => by omega, ?_⟩⟩
    have h0 : n - 1 = 0 := by omega
    unfold tubeGapFactor
    have h_card : (Finset.univ : Finset (Fin (n - 1))) = ∅ := by
      ext j
      exact False.elim (Nat.not_lt_zero j.val (h0 ▸ j.isLt))
    rw [h_card, Finset.prod_empty]
  · have hn_pos : 0 < n - 1 := by omega
    have : Nonempty (Fin (n - 1)) := ⟨⟨0, hn_pos⟩⟩
    let g_fn : Fin (n - 1) → ℝ := fun j =>
      coneGap (diff_im n (zImPoint n 0 y) ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j))
    obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ g_fn Finset.univ_nonempty
    have hg_min_pos : 0 < g_fn j_min :=
      coneGap_pos _ (hy ⟨j_min.val, fin_sub_one_lt j_min⟩ (fin_sub_one_succ_lt j_min))
    let ρ : ℝ := g_fn j_min / 16
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    let B_gap : ℝ := (1 + (g_fn j_min / 2)⁻¹) ^ (n - 1)
    refine ⟨ρ, B_gap, hρ_pos, by positivity, fun x w hw => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_gap : ∀ (i : Fin n) (hi : i.val + 1 < n),
        g_fn j_min / 2 ≤ coneGap (diff_im n w i hi) := by
      intro i hi
      let j : Fin (n - 1) := ⟨i.val, by omega⟩
      have hj_le : g_fn j_min ≤ g_fn j := hj_min j (Finset.mem_univ j)
      have hg_x : coneGap (diff_im n (zImPoint n x y) i hi) = g_fn j := by
        dsimp [g_fn, j]
        rw [diff_im_zImPoint, diff_im_zImPoint]
      have h_diff_norm : ‖diff_im n w i hi - diff_im n (zImPoint n x y) i hi‖ ≤
          2 * ‖w - zImPoint n x y‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_
        dsimp [diff_im, diff_z]
        have h_im1 : |(w i μ - zImPoint n x y i μ).im| ≤ ‖w - zImPoint n x y‖ :=
          (Complex.abs_im_le_norm _).trans
            ((norm_le_pi_norm ((w - zImPoint n x y) i) μ).trans
              (norm_le_pi_norm (w - zImPoint n x y) i))
        have h_im2 : |(w ⟨i.val + 1, hi⟩ μ - zImPoint n x y ⟨i.val + 1, hi⟩ μ).im| ≤
            ‖w - zImPoint n x y‖ :=
          (Complex.abs_im_le_norm _).trans
            ((norm_le_pi_norm ((w - zImPoint n x y) ⟨i.val + 1, hi⟩) μ).trans
              (norm_le_pi_norm (w - zImPoint n x y) ⟨i.val + 1, hi⟩))
        have h_eq : -((w i μ).im - (w ⟨i.val + 1, hi⟩ μ).im) -
            -((zImPoint n x y i μ).im - (zImPoint n x y ⟨i.val + 1, hi⟩ μ).im) =
            (w ⟨i.val + 1, hi⟩ μ - zImPoint n x y ⟨i.val + 1, hi⟩ μ).im -
              (w i μ - zImPoint n x y i μ).im := by
          simp only [Complex.sub_im]
          ring
        rw [h_eq]
        exact (abs_sub _ _).trans (by linarith)
      have h_abs := (abs_coneGap_sub_le (diff_im n w i hi) (diff_im n (zImPoint n x y) i hi))
      have h_sub_le := (le_abs_self _).trans
        (abs_sub_comm (coneGap (diff_im n w i hi)) _ ▸ h_abs)
      rw [hg_x] at h_sub_le
      have h8 : 4 * ‖diff_im n w i hi - diff_im n (zImPoint n x y) i hi‖ ≤ g_fn j_min / 2 := by
        dsimp [ρ] at hw
        linarith
      linarith
    refine ⟨fun i hi => ?_, ?_⟩
    · change diff_im n w i hi ∈ forward_light_cone
      exact (mem_forward_light_cone_iff_coneGap_pos _).mpr (by linarith [hw_gap i hi])
    · unfold tubeGapFactor
      calc ∏ j : Fin (n - 1),
            (1 + (coneGap (diff_im n w ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j)))⁻¹)
          ≤ ∏ _j : Fin (n - 1), (1 + (g_fn j_min / 2)⁻¹) := by
            refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
            · have hgj := hw_gap ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j)
              have hpos : 0 < coneGap (diff_im n w ⟨j.val, fin_sub_one_lt j⟩
                  (fin_sub_one_succ_lt j)) := by linarith
              exact add_nonneg zero_le_one (inv_nonneg.mpr hpos.le)
            · linarith [inv_anti₀ (half_pos hg_min_pos)
                (hw_gap ⟨j.val, fin_sub_one_lt j⟩ (fin_sub_one_succ_lt j))]
        _ = B_gap := by rw [Finset.prod_const, Finset.card_fin]

lemma one_add_norm_pow_le_two_pow_mul {E : Type*} [SeminormedAddCommGroup E]
    (M : ℕ) (x : E) :
    (1 + ‖x‖) ^ M ≤ (2 : ℝ) ^ M * (‖x‖ ^ 0 + ‖x‖ ^ M) := by
  rcases le_total ‖x‖ 1 with hx | hx
  · have h1 : 1 + ‖x‖ ≤ 2 := by linarith
    calc (1 + ‖x‖) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) h1 M
      _ = (2 : ℝ) ^ M * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ M * (‖x‖ ^ 0 + ‖x‖ ^ M) := by
        gcongr
        rw [pow_zero]
        linarith [pow_nonneg (norm_nonneg x) M]
  · have h1 : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
    calc (1 + ‖x‖) ^ M ≤ (2 * ‖x‖) ^ M := pow_le_pow_left₀ (by positivity) h1 M
      _ = (2 : ℝ) ^ M * ‖x‖ ^ M := mul_pow 2 ‖x‖ M
      _ ≤ (2 : ℝ) ^ M * (‖x‖ ^ 0 + ‖x‖ ^ M) := by
        gcongr
        linarith [pow_zero ‖x‖]

noncomputable def schwartzPolyWeightConst (n M : ℕ) : ℝ :=
  (2 : ℝ) ^ M *
    ((2 : ℝ) ^ (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower *
      ∫ x : Fin n → Fin 4 → ℝ,
        (1 + ‖x‖) ^ (-((volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower : ℝ)))

lemma schwartzPolyWeightConst_nonneg (n M : ℕ) :
    0 ≤ schwartzPolyWeightConst n M := by
  unfold schwartzPolyWeightConst
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
  exact integral_nonneg fun x => Real.rpow_nonneg (by positivity) _

noncomputable def schwartzPolyIntegralBound (n M : ℕ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) : ℝ :=
  let P := (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower
  schwartzPolyWeightConst n M *
    (2 * SchwartzMap.seminorm ℝ 0 0 g +
      SchwartzMap.seminorm ℝ P 0 g +
      SchwartzMap.seminorm ℝ (M + P) 0 g)

lemma schwartzPolyIntegralBound_nonneg (n M : ℕ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    0 ≤ schwartzPolyIntegralBound n M g := by
  unfold schwartzPolyIntegralBound
  refine mul_nonneg (schwartzPolyWeightConst_nonneg n M) ?_
  have h1 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 g := apply_nonneg _ _
  have h2 : 0 ≤ SchwartzMap.seminorm ℝ
      (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower 0 g := apply_nonneg _ _
  have h3 : 0 ≤ SchwartzMap.seminorm ℝ
      (M + (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower) 0 g := apply_nonneg _ _
  linarith

@[simp]
lemma schwartzPolyIntegralBound_zero (n M : ℕ) :
    schwartzPolyIntegralBound n M 0 = 0 := by
  simp [schwartzPolyIntegralBound]

lemma continuous_schwartzPolyIntegralBound (n M : ℕ) :
    Continuous (schwartzPolyIntegralBound n M) := by
  have hw := schwartz_withSeminorms ℝ (Fin n → Fin 4 → ℝ) ℂ
  unfold schwartzPolyIntegralBound
  refine continuous_const.mul ?_
  exact (((continuous_const.mul (hw.continuous_seminorm (0, 0))).add
    (hw.continuous_seminorm (_, 0))).add (hw.continuous_seminorm (_, 0)))

lemma integrable_one_add_norm_pow_mul_schwartz (n M : ℕ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    Integrable (fun x : Fin n → Fin 4 → ℝ => (1 + ‖x‖) ^ M * ‖g x‖) volume := by
  have h0 := g.integrable_pow_mul (volume : Measure (Fin n → Fin 4 → ℝ)) 0
  have hM := g.integrable_pow_mul (volume : Measure (Fin n → Fin 4 → ℝ)) M
  refine (((h0.add hM).const_mul ((2 : ℝ) ^ M))).mono' ?_ ?_
  · exact ((continuous_const.add continuous_norm).pow M).mul
      g.continuous.norm |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + ‖x‖) ^ M * ‖g x‖
        ≤ ((2 : ℝ) ^ M * (‖x‖ ^ 0 + ‖x‖ ^ M)) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right (one_add_norm_pow_le_two_pow_mul M x) (norm_nonneg _)
      _ = (2 : ℝ) ^ M * (‖x‖ ^ 0 * ‖g x‖ + ‖x‖ ^ M * ‖g x‖) := by ring

lemma integral_one_add_norm_pow_mul_schwartz_le (n M : ℕ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    (∫ x : Fin n → Fin 4 → ℝ, (1 + ‖x‖) ^ M * ‖g x‖) ≤
      schwartzPolyIntegralBound n M g := by
  have h0 := g.integrable_pow_mul (volume : Measure (Fin n → Fin 4 → ℝ)) 0
  have hM := g.integrable_pow_mul (volume : Measure (Fin n → Fin 4 → ℝ)) M
  have h_mono : (∫ x : Fin n → Fin 4 → ℝ, (1 + ‖x‖) ^ M * ‖g x‖) ≤
      (2 : ℝ) ^ M * ((∫ x, ‖x‖ ^ 0 * ‖g x‖) + (∫ x, ‖x‖ ^ M * ‖g x‖)) := by
    rw [← MeasureTheory.integral_add h0 hM, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono
      (integrable_one_add_norm_pow_mul_schwartz n M g) ((h0.add hM).const_mul _) fun x => ?_
    dsimp only
    calc (1 + ‖x‖) ^ M * ‖g x‖
        ≤ ((2 : ℝ) ^ M * (‖x‖ ^ 0 + ‖x‖ ^ M)) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right (one_add_norm_pow_le_two_pow_mul M x) (norm_nonneg _)
      _ = (2 : ℝ) ^ M * (‖x‖ ^ 0 * ‖g x‖ + ‖x‖ ^ M * ‖g x‖) := by ring
  have hb0 : (∫ x : Fin n → Fin 4 → ℝ, ‖x‖ ^ 0 * ‖g x‖) ≤
      ((2 : ℝ) ^ (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower *
        ∫ x : Fin n → Fin 4 → ℝ,
          (1 + ‖x‖) ^ (-((volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower : ℝ))) *
      (SchwartzMap.seminorm ℝ 0 0 g +
        SchwartzMap.seminorm ℝ
          (0 + (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower) 0 g) := by
    simpa [norm_iteratedFDeriv_zero] using
      SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ
        (volume : Measure (Fin n → Fin 4 → ℝ)) g 0 0
  have hbM : (∫ x : Fin n → Fin 4 → ℝ, ‖x‖ ^ M * ‖g x‖) ≤
      ((2 : ℝ) ^ (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower *
        ∫ x : Fin n → Fin 4 → ℝ,
          (1 + ‖x‖) ^ (-((volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower : ℝ))) *
      (SchwartzMap.seminorm ℝ 0 0 g +
        SchwartzMap.seminorm ℝ
          (M + (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower) 0 g) := by
    simpa [norm_iteratedFDeriv_zero] using
      SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ
        (volume : Measure (Fin n → Fin 4 → ℝ)) g M 0
  rw [zero_add] at hb0
  refine h_mono.trans ?_
  unfold schwartzPolyIntegralBound schwartzPolyWeightConst
  have h2M : 0 ≤ (2 : ℝ) ^ M := by positivity
  have hI : 0 ≤ (2 : ℝ) ^ (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower *
      ∫ x : Fin n → Fin 4 → ℝ,
        (1 + ‖x‖) ^ (-((volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower : ℝ)) := by
    refine mul_nonneg (by positivity) (integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _)
  nlinarith

noncomputable def schwartzDirDerivCLM (n : ℕ) (d : Fin n → Fin 4 → ℝ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  LineDeriv.lineDerivOpCLM ℂ (SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) d

@[simp]
lemma schwartzDirDerivCLM_apply (n : ℕ) (d : Fin n → Fin 4 → ℝ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (x : Fin n → Fin 4 → ℝ) :
    schwartzDirDerivCLM n d g x = fderiv ℝ g x d := rfl

lemma schwartzDirDerivCLM_dir_add (n : ℕ) (d₁ d₂ : Fin n → Fin 4 → ℝ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    schwartzDirDerivCLM n (d₁ + d₂) g =
      schwartzDirDerivCLM n d₁ g + schwartzDirDerivCLM n d₂ g := by
  ext x
  simp [schwartzDirDerivCLM_apply, map_add]

lemma schwartzDirDerivCLM_dir_smul (n : ℕ) (r : ℝ) (d : Fin n → Fin 4 → ℝ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    schwartzDirDerivCLM n (r • d) g = (r : ℂ) • schwartzDirDerivCLM n d g := by
  ext x
  change fderiv ℝ g x (r • d) = (r : ℂ) * fderiv ℝ g x d
  rw [map_smul, Complex.real_smul]

lemma norm_fderiv_tube_dir_le_of_ball_bound {n M : ℕ}
    {H : (Fin n → Fin 4 → ℂ) → ℂ} (h_ana : AnalyticOn ℂ H (forward_tube_n n))
    {z₀ : Fin n → Fin 4 → ℂ} {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (h_sub : Metric.ball z₀ (2 * R) ⊆ forward_tube_n n)
    (h_bd : ∀ w ∈ Metric.ball z₀ (2 * R), ‖H w‖ ≤ B * (1 + ‖w‖) ^ M)
    (d : Fin n → Fin 4 → ℂ) :
    ‖fderiv ℂ H z₀ d‖ ≤
      ((‖d‖ + 1) / R) * B * (1 + ‖z₀‖ + R) ^ M := by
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
  have hH_diff : DifferentiableOn ℂ H (forward_tube_n n) := h_ana.differentiableOn
  have hφ_diff2 : DifferentiableOn ℂ φ (Metric.ball 0 (2 * r)) :=
    (hH_diff.mono h_sub).comp (differentiableOn_const z₀ |>.add
      (differentiableOn_id.smul_const d)) h_maps
  have h_cl_sub : closure (Metric.ball (0 : ℂ) r) ⊆ Metric.ball (0 : ℂ) (2 * r) :=
    Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by linarith))
  have hφ_dc : DiffContOnCl ℂ φ (Metric.ball 0 r) :=
    ⟨hφ_diff2.mono (Metric.ball_subset_ball (by linarith)),
      hφ_diff2.continuousOn.mono h_cl_sub⟩
  have hz0_mem : z₀ ∈ forward_tube_n n := h_sub (Metric.mem_ball_self (by linarith))
  have hdf_z0 : HasFDerivAt H (fderiv ℂ H z₀) z₀ :=
    (hH_diff.differentiableAt ((forward_tube_n_isOpen n).mem_nhds hz0_mem)).hasFDerivAt
  have hd_aff : HasDerivAt (fun ζ : ℂ => z₀ + ζ • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const d).const_add z₀
  have hφ_deriv0 : deriv φ 0 = fderiv ℂ H z₀ d := by
    have hz0_eq : z₀ + (0 : ℂ) • d = z₀ := by simp
    have hdf_z0' : HasFDerivAt H (fderiv ℂ H z₀) (z₀ + (0 : ℂ) • d) := hz0_eq.symm ▸ hdf_z0
    exact (hdf_z0'.comp_hasDerivAt 0 hd_aff).deriv
  rw [← hφ_deriv0]
  have h_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖φ ζ‖ ≤ B * (1 + ‖z₀‖ + R) ^ M := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hw_ball : z₀ + ζ • d ∈ Metric.ball z₀ (2 * R) := by
      apply h_maps
      rw [Metric.mem_ball, dist_zero_right, hζ_norm]
      linarith
    have hw_norm : ‖z₀ + ζ • d‖ ≤ ‖z₀‖ + R := by
      calc ‖z₀ + ζ • d‖ ≤ ‖z₀‖ + ‖ζ • d‖ := norm_add_le _ _
        _ = ‖z₀‖ + r * ‖d‖ := by rw [norm_smul, hζ_norm]
        _ ≤ ‖z₀‖ + r * (‖d‖ + 1) := by gcongr; linarith
        _ = ‖z₀‖ + R := by dsimp [r]; field_simp [hd1_pos.ne']
    exact (h_bd _ hw_ball).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) M) hB)
  have h_cauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hφ_dc h_sph
  refine h_cauchy.trans (le_of_eq ?_)
  dsimp [r]
  field_simp [hR.ne', hd1_pos.ne']

lemma integrable_zImPoint_mul_schwartz {n M N_H : ℕ}
    {H : (Fin n → Fin 4 → ℂ) → ℂ} (h_ana : AnalyticOn ℂ H (forward_tube_n n))
    {C_H : ℝ} (hCH : 0 ≤ C_H)
    (h_bd : ∀ z ∈ forward_tube_n n,
      ‖H z‖ ≤ C_H * (1 + ‖z‖) ^ M * (tubeGapFactor n z) ^ N_H)
    {y : Fin n → Fin 4 → ℝ} (hy : zImPoint n 0 y ∈ forward_tube_n n)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    Integrable (fun x : Fin n → Fin 4 → ℝ => H (zImPoint n x y) * g x) volume := by
  have h_cont_x : Continuous (fun x : Fin n → Fin 4 → ℝ => zImPoint n x y) := by
    refine continuous_pi fun i => continuous_pi fun μ => ?_
    exact (Complex.continuous_ofReal.comp ((continuous_apply μ).comp (continuous_apply i))).add
      continuous_const
  have h_H_cont : Continuous (fun x : Fin n → Fin 4 → ℝ => H (zImPoint n x y)) :=
    h_ana.continuousOn.comp_continuous h_cont_x fun x =>
      (zImPoint_mem_forward_tube_iff n x y).mpr hy
  let K : ℝ := C_H * (1 + ‖y‖) ^ M * (tubeGapFactor n (zImPoint n 0 y)) ^ N_H
  refine ((integrable_one_add_norm_pow_mul_schwartz n M g).const_mul K).mono'
    (h_H_cont.mul g.continuous).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  have hx_mem : zImPoint n x y ∈ forward_tube_n n :=
    (zImPoint_mem_forward_tube_iff n x y).mpr hy
  have h_Hz := h_bd (zImPoint n x y) hx_mem
  rw [tubeGapFactor_zImPoint_eq n x y] at h_Hz
  have h_z_le : 1 + ‖zImPoint n x y‖ ≤ (1 + ‖y‖) * (1 + ‖x‖) := by
    have h1 := norm_zImPoint_le n x y
    nlinarith [norm_nonneg x, norm_nonneg y]
  have h_pow : (1 + ‖zImPoint n x y‖) ^ M ≤ (1 + ‖y‖) ^ M * (1 + ‖x‖) ^ M :=
    (pow_le_pow_left₀ (by positivity) h_z_le M).trans_eq (mul_pow _ _ M)
  have h_gap_nn : 0 ≤ (tubeGapFactor n (zImPoint n 0 y)) ^ N_H :=
    pow_nonneg (tubeGapFactor_nonneg hy) N_H
  calc ‖H (zImPoint n x y)‖ * ‖g x‖
      ≤ (C_H * ((1 + ‖y‖) ^ M * (1 + ‖x‖) ^ M) *
          (tubeGapFactor n (zImPoint n 0 y)) ^ N_H) * ‖g x‖ := by
        refine mul_le_mul_of_nonneg_right (h_Hz.trans ?_) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_pow hCH) h_gap_nn
    _ = K * ((1 + ‖x‖) ^ M * ‖g x‖) := by dsimp [K]; ring

lemma hasDerivAt_zImPoint_schwartz {n M N_H : ℕ}
    {H : (Fin n → Fin 4 → ℂ) → ℂ} (h_ana : AnalyticOn ℂ H (forward_tube_n n))
    {C_H : ℝ} (hCH : 0 ≤ C_H)
    (h_bd : ∀ z ∈ forward_tube_n n,
      ‖H z‖ ≤ C_H * (1 + ‖z‖) ^ M * (tubeGapFactor n z) ^ N_H)
    (y₀ d : Fin n → Fin 4 → ℝ) (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    {s : ℝ} (hs : zImPoint n 0 (y₀ + s • d) ∈ forward_tube_n n) :
    HasDerivAt
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x (y₀ + t • d)) * g x)
      (Complex.I * ∫ x : Fin n → Fin 4 → ℝ,
        H (zImPoint n x (y₀ + s • d)) * (schwartzDirDerivCLM n (-d) g) x) s := by
  obtain ⟨ρ, B_gap, hρ_pos, hB_nn, h_ball⟩ := exists_uniform_ball_in_forward_tube hs
  let d_c : Fin n → Fin 4 → ℂ := fun i μ => (d i μ : ℂ)
  have hd_c_norm : ‖d_c‖ ≤ ‖d‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg d)).mpr fun i => ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg d)).mpr fun μ => ?_
    simpa [d_c, Complex.norm_real] using
      (norm_le_pi_norm (d i) μ).trans (norm_le_pi_norm d i)
  let R₀ : ℝ := ρ / 4
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  let δ : ℝ := min 1 (R₀ / (‖d‖ + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hR₀_pos (by positivity))
  let ys : Fin n → Fin 4 → ℝ := y₀ + s • d
  have hH_diff : DifferentiableOn ℂ H (forward_tube_n n) := h_ana.differentiableOn
  let B_H : ℝ := C_H * B_gap ^ N_H
  have hBH_nn : 0 ≤ B_H := mul_nonneg hCH (pow_nonneg hB_nn N_H)
  have h_c_bd : ∀ (x : Fin n → Fin 4 → ℝ) {z : Fin n → Fin 4 → ℂ},
      ‖z - zImPoint n x ys‖ < R₀ →
      ‖fderiv ℂ H z d_c‖ ≤
        ((‖d_c‖ + 1) / R₀) * B_H * (1 + ‖ys‖ + 2 * R₀) ^ M * (1 + ‖x‖) ^ M := by
    intro x z hz_lt
    have h_sub2 : Metric.ball z (2 * R₀) ⊆ forward_tube_n n := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_ρ : w ∈ Metric.ball (zImPoint n x ys) ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h_tri : ‖w - zImPoint n x ys‖ ≤ ‖w - z‖ + ‖z - zImPoint n x ys‖ := by
          simpa using norm_add_le (w - z) (z - zImPoint n x ys)
        dsimp [R₀] at hw hz_lt
        linarith
      exact (h_ball x hw_ρ).1
    have h_bd2 : ∀ w ∈ Metric.ball z (2 * R₀), ‖H w‖ ≤ B_H * (1 + ‖w‖) ^ M := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_ρ : w ∈ Metric.ball (zImPoint n x ys) ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h_tri : ‖w - zImPoint n x ys‖ ≤ ‖w - z‖ + ‖z - zImPoint n x ys‖ := by
          simpa using norm_add_le (w - z) (z - zImPoint n x ys)
        dsimp [R₀] at hw hz_lt
        linarith
      obtain ⟨hw_mem, hw_gap⟩ := h_ball x hw_ρ
      calc ‖H w‖ ≤ C_H * (1 + ‖w‖) ^ M * (tubeGapFactor n w) ^ N_H := h_bd w hw_mem
        _ ≤ C_H * (1 + ‖w‖) ^ M * B_gap ^ N_H := by
          gcongr
          exact tubeGapFactor_nonneg hw_mem
        _ = B_H * (1 + ‖w‖) ^ M := by dsimp [B_H]; ring
    have h_est := norm_fderiv_tube_dir_le_of_ball_bound h_ana hR₀_pos hBH_nn h_sub2 h_bd2 d_c
    refine h_est.trans ?_
    have hz_norm : ‖z‖ ≤ ‖x‖ + ‖ys‖ + R₀ := by
      have h1 : ‖z‖ ≤ ‖z - zImPoint n x ys‖ + ‖zImPoint n x ys‖ := by
        simpa using norm_add_le (z - zImPoint n x ys) (zImPoint n x ys)
      have h2 := norm_zImPoint_le n x ys
      linarith
    have h_prod : 1 + ‖z‖ + R₀ ≤ (1 + ‖ys‖ + 2 * R₀) * (1 + ‖x‖) := by
      nlinarith [norm_nonneg x, norm_nonneg ys]
    have h_pow : (1 + ‖z‖ + R₀) ^ M ≤ (1 + ‖ys‖ + 2 * R₀) ^ M * (1 + ‖x‖) ^ M :=
      (pow_le_pow_left₀ (by positivity) h_prod M).trans_eq (mul_pow _ _ M)
    calc ((‖d_c‖ + 1) / R₀) * B_H * (1 + ‖z‖ + R₀) ^ M
        ≤ ((‖d_c‖ + 1) / R₀) * B_H * ((1 + ‖ys‖ + 2 * R₀) ^ M * (1 + ‖x‖) ^ M) :=
          mul_le_mul_of_nonneg_left h_pow (by positivity)
      _ = ((‖d_c‖ + 1) / R₀) * B_H * (1 + ‖ys‖ + 2 * R₀) ^ M * (1 + ‖x‖) ^ M := by ring
  let K_der : ℝ := ((‖d_c‖ + 1) / R₀) * B_H * (1 + ‖ys‖ + 2 * R₀) ^ M
  have h_im_deriv : HasDerivAt
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x (y₀ + t • d)) * g x)
      (∫ x : Fin n → Fin 4 → ℝ,
        (Complex.I * fderiv ℂ H (zImPoint n x ys) d_c) * g x) s := by
    have h_nhds_s : Set.Ioo (s - δ) (s + δ) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun t x => H (zImPoint n x (y₀ + t • d)) * g x)
      (F' := fun t x => (Complex.I * fderiv ℂ H (zImPoint n x (y₀ + t • d)) d_c) * g x)
      (bound := fun x => K_der * ((1 + ‖x‖) ^ M * ‖g x‖))
      h_nhds_s ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [h_nhds_s] with t ht
      have ht_lt : |t - s| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have ht_mem : zImPoint n 0 (y₀ + t • d) ∈ forward_tube_n n := by
        refine (h_ball 0 ?_).1
        rw [Metric.mem_ball, dist_eq_norm]
        have h_sub_z : ‖zImPoint n 0 (y₀ + t • d) - zImPoint n 0 ys‖ ≤ |t - s| * ‖d‖ := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_
          simp only [Pi.sub_apply]
          have h_eq : zImPoint n 0 (y₀ + t • d) i μ - zImPoint n 0 ys i μ =
              Complex.I * (((t - s) * d i μ : ℝ) : ℂ) := by
            dsimp [zImPoint, ys]
            push_cast
            ring
          rw [h_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (d i μ)]
          exact mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm (d i) μ).trans (norm_le_pi_norm d i)) (abs_nonneg _)
        have hδ_le : δ ≤ R₀ / (‖d‖ + 1) := min_le_right _ _
        have h1 : |t - s| * ‖d‖ < R₀ := by
          calc |t - s| * ‖d‖ ≤ |t - s| * (‖d‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            _ < (R₀ / (‖d‖ + 1)) * (‖d‖ + 1) :=
                mul_lt_mul_of_pos_right (ht_lt.trans_le hδ_le) (by positivity)
            _ = R₀ := div_mul_cancel₀ R₀ (by positivity)
        dsimp [R₀] at h1
        linarith
      exact (integrable_zImPoint_mul_schwartz h_ana hCH h_bd ht_mem g).aestronglyMeasurable
    · exact integrable_zImPoint_mul_schwartz h_ana hCH h_bd hs g
    · have h_cont_fderiv : Continuous
          (fun x : Fin n → Fin 4 → ℝ =>
            (Complex.I * fderiv ℂ H (zImPoint n x ys) d_c) * g x) := by
        have h_zx : Continuous (fun x : Fin n → Fin 4 → ℝ => zImPoint n x ys) :=
          continuous_pi fun i => continuous_pi fun μ =>
            (Complex.continuous_ofReal.comp
              ((continuous_apply μ).comp (continuous_apply i))).add continuous_const
        have h_fd : ContinuousOn (fun z => fderiv ℂ H z d_c) (forward_tube_n n) := by
          have hc := h_ana.contDiffOn (n := (1 : ℕ∞)) (forward_tube_n_isOpen n).uniqueDiffOn
          exact (ContinuousLinearMap.apply ℂ ℂ d_c).continuous.comp_continuousOn
            (hc.continuousOn_fderiv_of_isOpen (forward_tube_n_isOpen n) le_rfl)
        exact (continuous_const.mul (h_fd.comp_continuous h_zx fun x =>
          (zImPoint_mem_forward_tube_iff n x ys).mpr hs)).mul g.continuous
      exact h_cont_fderiv.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x t ht => ?_
      have ht_lt : |t - s| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hz_lt : ‖zImPoint n x (y₀ + t • d) - zImPoint n x ys‖ < R₀ := by
        have h_sub_z : ‖zImPoint n x (y₀ + t • d) - zImPoint n x ys‖ ≤ |t - s| * ‖d‖ := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_
          simp only [Pi.sub_apply]
          have h_eq : zImPoint n x (y₀ + t • d) i μ - zImPoint n x ys i μ =
              Complex.I * (((t - s) * d i μ : ℝ) : ℂ) := by
            dsimp [zImPoint, ys]
            push_cast
            ring
          rw [h_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (d i μ)]
          exact mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm (d i) μ).trans (norm_le_pi_norm d i)) (abs_nonneg _)
        have hδ_le : δ ≤ R₀ / (‖d‖ + 1) := min_le_right _ _
        calc ‖zImPoint n x (y₀ + t • d) - zImPoint n x ys‖
            ≤ |t - s| * (‖d‖ + 1) :=
              h_sub_z.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
          _ < (R₀ / (‖d‖ + 1)) * (‖d‖ + 1) :=
              mul_lt_mul_of_pos_right (ht_lt.trans_le hδ_le) (by positivity)
          _ = R₀ := div_mul_cancel₀ R₀ (by positivity)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      calc ‖fderiv ℂ H (zImPoint n x (y₀ + t • d)) d_c‖ * ‖g x‖
          ≤ (K_der * (1 + ‖x‖) ^ M) * ‖g x‖ :=
            mul_le_mul_of_nonneg_right (h_c_bd x hz_lt) (norm_nonneg _)
        _ = K_der * ((1 + ‖x‖) ^ M * ‖g x‖) := mul_assoc _ _ _
    · exact (integrable_one_add_norm_pow_mul_schwartz n M g).const_mul K_der
    · refine Filter.Eventually.of_forall fun x t ht => ?_
      have ht_lt : |t - s| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hz_mem : zImPoint n x (y₀ + t • d) ∈ forward_tube_n n := by
        refine (h_ball x ?_).1
        rw [Metric.mem_ball, dist_eq_norm]
        have h_sub_z : ‖zImPoint n x (y₀ + t • d) - zImPoint n x ys‖ ≤ |t - s| * ‖d‖ := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_
          simp only [Pi.sub_apply]
          have h_eq : zImPoint n x (y₀ + t • d) i μ - zImPoint n x ys i μ =
              Complex.I * (((t - s) * d i μ : ℝ) : ℂ) := by
            dsimp [zImPoint, ys]
            push_cast
            ring
          rw [h_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (d i μ)]
          exact mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm (d i) μ).trans (norm_le_pi_norm d i)) (abs_nonneg _)
        have hδ_le : δ ≤ R₀ / (‖d‖ + 1) := min_le_right _ _
        have h1 : |t - s| * ‖d‖ < R₀ := by
          calc |t - s| * ‖d‖ ≤ |t - s| * (‖d‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            _ < (R₀ / (‖d‖ + 1)) * (‖d‖ + 1) :=
                mul_lt_mul_of_pos_right (ht_lt.trans_le hδ_le) (by positivity)
            _ = R₀ := div_mul_cancel₀ R₀ (by positivity)
        dsimp [R₀] at h1
        linarith
      have hdf_zt : HasFDerivAt H (fderiv ℂ H (zImPoint n x (y₀ + t • d)))
          (zImPoint n x (y₀ + t • d)) :=
        (hH_diff.differentiableAt ((forward_tube_n_isOpen n).mem_nhds hz_mem)).hasFDerivAt
      have hd_line : HasDerivAt (fun τ : ℝ => zImPoint n x (y₀ + τ • d))
          (Complex.I • d_c) t := by
        rw [hasDerivAt_pi]
        intro i
        rw [hasDerivAt_pi]
        intro μ
        have hr : HasDerivAt (fun τ : ℝ => y₀ i μ + τ * d i μ) (d i μ) t := by
          simpa using ((hasDerivAt_id t).mul_const (d i μ)).const_add (y₀ i μ)
        have hc := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr).const_mul
          Complex.I).const_add (x i μ : ℂ)
        simpa [zImPoint, d_c] using hc
      have hd_H : HasDerivAt (fun τ : ℝ => H (zImPoint n x (y₀ + τ • d)))
          (Complex.I * fderiv ℂ H (zImPoint n x (y₀ + t • d)) d_c) t := by
        have hc := (hdf_zt.restrictScalars ℝ).comp_hasDerivAt t hd_line
        rwa [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul] at hc
      exact hd_H.mul_const (g x)
  let G_re : ℝ → ℂ := fun r => ∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n (x + r • d) ys) * g x
  have h_re1 : HasDerivAt G_re
      (∫ x : Fin n → Fin 4 → ℝ, fderiv ℂ H (zImPoint n x ys) d_c * g x) 0 := by
    have h_nhds0 : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
    have h_val0 : (∫ x : Fin n → Fin 4 → ℝ, fderiv ℂ H (zImPoint n x ys) d_c * g x) =
        ∫ x : Fin n → Fin 4 → ℝ,
          fderiv ℂ H (zImPoint n (x + (0 : ℝ) • d) ys) d_c * g x := by
      simp only [zero_smul, add_zero]
    rw [h_val0]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun r x => H (zImPoint n (x + r • d) ys) * g x)
      (F' := fun r x => fderiv ℂ H (zImPoint n (x + r • d) ys) d_c * g x)
      (bound := fun x => K_der * ((1 + ‖x‖) ^ M * ‖g x‖))
      h_nhds0 ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [h_nhds0] with r _
      have h_shift : Continuous (fun x : Fin n → Fin 4 → ℝ => x + r • d) :=
        continuous_id.add continuous_const
      have h_cont_xr : Continuous (fun x : Fin n → Fin 4 → ℝ => H (zImPoint n (x + r • d) ys)) :=
        h_ana.continuousOn.comp_continuous
          (continuous_pi fun i => continuous_pi fun μ =>
            (Complex.continuous_ofReal.comp
              ((continuous_apply μ).comp ((continuous_apply i).comp h_shift))).add
              continuous_const)
          fun x => (zImPoint_mem_forward_tube_iff n (x + r • d) ys).mpr hs
      exact (h_cont_xr.mul g.continuous).aestronglyMeasurable
    · simpa [G_re] using integrable_zImPoint_mul_schwartz h_ana hCH h_bd hs g
    · simp only [zero_smul, add_zero]
      have h_zx : Continuous (fun x : Fin n → Fin 4 → ℝ => zImPoint n x ys) :=
        continuous_pi fun i => continuous_pi fun μ =>
          (Complex.continuous_ofReal.comp
            ((continuous_apply μ).comp (continuous_apply i))).add continuous_const
      have h_fd : ContinuousOn (fun z => fderiv ℂ H z d_c) (forward_tube_n n) :=
        (ContinuousLinearMap.apply ℂ ℂ d_c).continuous.comp_continuousOn
          ((h_ana.contDiffOn (n := (1 : ℕ∞))
            (forward_tube_n_isOpen n).uniqueDiffOn).continuousOn_fderiv_of_isOpen
            (forward_tube_n_isOpen n) le_rfl)
      exact ((h_fd.comp_continuous h_zx fun x =>
        (zImPoint_mem_forward_tube_iff n x ys).mpr hs).mul g.continuous).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x r hr => ?_
      have hr_lt : |r| < δ := abs_lt.mpr hr
      have hz_lt : ‖zImPoint n (x + r • d) ys - zImPoint n x ys‖ < R₀ := by
        have h_sub_z : ‖zImPoint n (x + r • d) ys - zImPoint n x ys‖ ≤ |r| * ‖d‖ := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_
          simp only [Pi.sub_apply]
          have h_eq : zImPoint n (x + r • d) ys i μ - zImPoint n x ys i μ =
              ((r * d i μ : ℝ) : ℂ) := by
            dsimp [zImPoint]
            push_cast
            ring
          rw [h_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (d i μ)]
          exact mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm (d i) μ).trans (norm_le_pi_norm d i)) (abs_nonneg _)
        have hδ_le : δ ≤ R₀ / (‖d‖ + 1) := min_le_right _ _
        calc ‖zImPoint n (x + r • d) ys - zImPoint n x ys‖
            ≤ |r| * (‖d‖ + 1) :=
              h_sub_z.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
          _ < (R₀ / (‖d‖ + 1)) * (‖d‖ + 1) :=
              mul_lt_mul_of_pos_right (hr_lt.trans_le hδ_le) (by positivity)
          _ = R₀ := div_mul_cancel₀ R₀ (by positivity)
      rw [norm_mul]
      calc ‖fderiv ℂ H (zImPoint n (x + r • d) ys) d_c‖ * ‖g x‖
          ≤ (K_der * (1 + ‖x‖) ^ M) * ‖g x‖ :=
            mul_le_mul_of_nonneg_right (h_c_bd x hz_lt) (norm_nonneg _)
        _ = K_der * ((1 + ‖x‖) ^ M * ‖g x‖) := mul_assoc _ _ _
    · exact (integrable_one_add_norm_pow_mul_schwartz n M g).const_mul K_der
    · refine Filter.Eventually.of_forall fun x r _ => ?_
      have hz_mem : zImPoint n (x + r • d) ys ∈ forward_tube_n n :=
        (zImPoint_mem_forward_tube_iff n (x + r • d) ys).mpr hs
      have hdf_zr : HasFDerivAt H (fderiv ℂ H (zImPoint n (x + r • d) ys))
          (zImPoint n (x + r • d) ys) :=
        (hH_diff.differentiableAt ((forward_tube_n_isOpen n).mem_nhds hz_mem)).hasFDerivAt
      have hd_line : HasDerivAt (fun τ : ℝ => zImPoint n (x + τ • d) ys) d_c r := by
        rw [hasDerivAt_pi]
        intro i
        rw [hasDerivAt_pi]
        intro μ
        have hr' : HasDerivAt (fun τ : ℝ => x i μ + τ * d i μ) (d i μ) r := by
          simpa using ((hasDerivAt_id r).mul_const (d i μ)).const_add (x i μ)
        have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hr').add_const
          (Complex.I * (ys i μ : ℂ))
        simpa [zImPoint, d_c] using hc
      exact ((hdf_zr.restrictScalars ℝ).comp_hasDerivAt r hd_line).mul_const (g x)
  have hG_shift : ∀ r : ℝ, G_re r =
      ∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x ys) * g (x - r • d) := by
    intro r
    dsimp [G_re]
    have h_eq : (fun x : Fin n → Fin 4 → ℝ => H (zImPoint n (x + r • d) ys) * g x) =
        fun x => H (zImPoint n ((x + r • d)) ys) * g ((x + r • d) - r • d) := by
      ext x
      rw [add_sub_cancel_right]
    rw [h_eq]
    exact MeasureTheory.integral_add_right_eq_self
      (fun u => H (zImPoint n u ys) * g (u - r • d)) (r • d)
  let dg := schwartzDirDerivCLM n (-d) g
  let P_int : ℕ := (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower
  let L_pow : ℕ := M + P_int
  let S_dg : ℝ := (2 : ℝ) ^ L_pow *
    (SchwartzMap.seminorm ℝ 0 0 dg + SchwartzMap.seminorm ℝ L_pow 0 dg)
  let K_H0 : ℝ := C_H * (1 + ‖ys‖) ^ M * (tubeGapFactor n (zImPoint n 0 ys)) ^ N_H
  let K_g : ℝ := K_H0 * (S_dg * (1 + ‖d‖) ^ L_pow)
  have hKH0_nn : 0 ≤ K_H0 :=
    mul_nonneg (mul_nonneg hCH (by positivity)) (pow_nonneg (tubeGapFactor_nonneg hs) N_H)
  have h_re2 : HasDerivAt G_re
      (∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x ys) * dg x) 0 := by
    rw [funext hG_shift]
    have h_nhds1 : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have h_val1 : (∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x ys) * dg x) =
        ∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x ys) * dg (x - (0 : ℝ) • d) := by
      simp only [zero_smul, sub_zero]
    rw [h_val1]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun r x => H (zImPoint n x ys) * g (x - r • d))
      (F' := fun r x => H (zImPoint n x ys) * dg (x - r • d))
      (bound := fun x => K_g * (1 + ‖x‖) ^ (-(P_int : ℝ)))
      h_nhds1 ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [h_nhds1] with r _
      have h_H_cont : Continuous (fun x : Fin n → Fin 4 → ℝ => H (zImPoint n x ys)) :=
        h_ana.continuousOn.comp_continuous
          (continuous_pi fun i => continuous_pi fun μ =>
            (Complex.continuous_ofReal.comp
              ((continuous_apply μ).comp (continuous_apply i))).add continuous_const)
          fun x => (zImPoint_mem_forward_tube_iff n x ys).mpr hs
      exact (h_H_cont.mul (g.continuous.comp
        (continuous_id.sub continuous_const))).aestronglyMeasurable
    · simpa using integrable_zImPoint_mul_schwartz h_ana hCH h_bd hs g
    · simp only [zero_smul, sub_zero]
      exact (integrable_zImPoint_mul_schwartz h_ana hCH h_bd hs dg).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x r hr => ?_
      have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨hr.1.le, hr.2.le⟩
      have hx_mem : zImPoint n x ys ∈ forward_tube_n n :=
        (zImPoint_mem_forward_tube_iff n x ys).mpr hs
      have h_Hz : ‖H (zImPoint n x ys)‖ ≤ K_H0 * (1 + ‖x‖) ^ M := by
        have h1 := h_bd (zImPoint n x ys) hx_mem
        rw [tubeGapFactor_zImPoint_eq n x ys] at h1
        have h_z_le : 1 + ‖zImPoint n x ys‖ ≤ (1 + ‖ys‖) * (1 + ‖x‖) := by
          have hn_z := norm_zImPoint_le n x ys
          nlinarith [norm_nonneg x, norm_nonneg ys]
        have h_pow : (1 + ‖zImPoint n x ys‖) ^ M ≤ (1 + ‖ys‖) ^ M * (1 + ‖x‖) ^ M :=
          (pow_le_pow_left₀ (by positivity) h_z_le M).trans_eq (mul_pow _ _ M)
        calc ‖H (zImPoint n x ys)‖
            ≤ C_H * ((1 + ‖ys‖) ^ M * (1 + ‖x‖) ^ M) *
                (tubeGapFactor n (zImPoint n 0 ys)) ^ N_H :=
              h1.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h_pow hCH)
                (pow_nonneg (tubeGapFactor_nonneg hs) N_H))
          _ = K_H0 * (1 + ‖x‖) ^ M := by dsimp [K_H0]; ring
      let u := x - r • d
      have hu_dg : (1 + ‖u‖) ^ L_pow * ‖dg u‖ ≤ S_dg := by
        have h00 : ‖u‖ ^ 0 * ‖dg u‖ ≤ SchwartzMap.seminorm ℝ 0 0 dg := by
          simpa [norm_iteratedFDeriv_zero] using dg.norm_iteratedFDeriv_le_seminorm ℝ 0 u
        have hL0 : ‖u‖ ^ L_pow * ‖dg u‖ ≤ SchwartzMap.seminorm ℝ L_pow 0 dg := by
          simpa [norm_iteratedFDeriv_zero] using dg.le_seminorm ℝ L_pow 0 u
        calc (1 + ‖u‖) ^ L_pow * ‖dg u‖
            ≤ ((2 : ℝ) ^ L_pow * (‖u‖ ^ 0 + ‖u‖ ^ L_pow)) * ‖dg u‖ :=
              mul_le_mul_of_nonneg_right (one_add_norm_pow_le_two_pow_mul L_pow u) (norm_nonneg _)
          _ = (2 : ℝ) ^ L_pow * (‖u‖ ^ 0 * ‖dg u‖ + ‖u‖ ^ L_pow * ‖dg u‖) := by ring
          _ ≤ S_dg := by
            dsimp [S_dg]
            exact mul_le_mul_of_nonneg_left (add_le_add h00 hL0) (by positivity)
      have hx_le : 1 + ‖x‖ ≤ (1 + ‖d‖) * (1 + ‖u‖) := by
        have hx_eq : x = u + r • d := by simp [u]
        have hx_norm : ‖x‖ ≤ ‖u‖ + ‖d‖ := by
          rw [hx_eq]
          calc ‖u + r • d‖ ≤ ‖u‖ + ‖r • d‖ := norm_add_le _ _
            _ = ‖u‖ + |r| * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖u‖ + 1 * ‖d‖ := add_le_add le_rfl
              (mul_le_mul_of_nonneg_right hr_abs (norm_nonneg d))
            _ = ‖u‖ + ‖d‖ := by ring
        nlinarith [norm_nonneg u, norm_nonneg d]
      have hx_pow : (1 + ‖x‖) ^ M * (1 + ‖x‖) ^ P_int ≤
          (1 + ‖d‖) ^ L_pow * (1 + ‖u‖) ^ L_pow := by
        rw [← pow_add]
        exact (pow_le_pow_left₀ (by positivity) hx_le L_pow).trans_eq (mul_pow _ _ L_pow)
      have hx_dg_mul : ((1 + ‖x‖) ^ M * ‖dg u‖) * (1 + ‖x‖) ^ P_int ≤
          S_dg * (1 + ‖d‖) ^ L_pow := by
        calc ((1 + ‖x‖) ^ M * ‖dg u‖) * (1 + ‖x‖) ^ P_int
            = ((1 + ‖x‖) ^ M * (1 + ‖x‖) ^ P_int) * ‖dg u‖ := by ring
          _ ≤ ((1 + ‖d‖) ^ L_pow * (1 + ‖u‖) ^ L_pow) * ‖dg u‖ :=
            mul_le_mul_of_nonneg_right hx_pow (norm_nonneg _)
          _ = (1 + ‖d‖) ^ L_pow * ((1 + ‖u‖) ^ L_pow * ‖dg u‖) := by ring
          _ ≤ (1 + ‖d‖) ^ L_pow * S_dg :=
            mul_le_mul_of_nonneg_left hu_dg (by positivity)
          _ = S_dg * (1 + ‖d‖) ^ L_pow := mul_comm _ _
      have hx_dg : (1 + ‖x‖) ^ M * ‖dg u‖ ≤
          (S_dg * (1 + ‖d‖) ^ L_pow) * (1 + ‖x‖) ^ (-(P_int : ℝ)) := by
        have hx_pos_pow : 0 < (1 + ‖x‖) ^ P_int := by positivity
        have hrpow_eq : (1 + ‖x‖) ^ (-(P_int : ℝ)) = ((1 + ‖x‖) ^ P_int)⁻¹ := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
        rw [hrpow_eq, ← div_eq_mul_inv, le_div_iff₀ hx_pos_pow]
        exact hx_dg_mul
      rw [norm_mul]
      calc ‖H (zImPoint n x ys)‖ * ‖dg (x - r • d)‖
          ≤ (K_H0 * (1 + ‖x‖) ^ M) * ‖dg u‖ :=
            mul_le_mul_of_nonneg_right h_Hz (norm_nonneg _)
        _ = K_H0 * ((1 + ‖x‖) ^ M * ‖dg u‖) := mul_assoc _ _ _
        _ ≤ K_H0 * ((S_dg * (1 + ‖d‖) ^ L_pow) * (1 + ‖x‖) ^ (-(P_int : ℝ))) :=
          mul_le_mul_of_nonneg_left hx_dg hKH0_nn
        _ = K_g * (1 + ‖x‖) ^ (-(P_int : ℝ)) := by dsimp [K_g]; ring
    · exact ((volume : Measure (Fin n → Fin 4 → ℝ)).integrable_pow_neg_integrablePower).const_mul
        K_g
    · refine Filter.Eventually.of_forall fun x r _ => ?_
      have h_dg_eq : dg (x - r • d) =
          (fderiv ℝ g (x - r • d)) ((0 : Fin n → Fin 4 → ℝ) - (1 : ℝ) • d) := by
        simp [dg]
      rw [h_dg_eq]
      exact ((g.differentiableAt.hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_const r x).sub ((hasDerivAt_id r).smul_const d))).const_mul
          (H (zImPoint n x ys)))
  have h_eq_re : (∫ x : Fin n → Fin 4 → ℝ, fderiv ℂ H (zImPoint n x ys) d_c * g x) =
      ∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x ys) * dg x :=
    h_re1.unique h_re2
  have h_pull : (∫ x : Fin n → Fin 4 → ℝ,
      (Complex.I * fderiv ℂ H (zImPoint n x ys) d_c) * g x) =
      Complex.I * ∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x ys) * dg x := by
    have h_assoc : (fun x : Fin n → Fin 4 → ℝ =>
        (Complex.I * fderiv ℂ H (zImPoint n x ys) d_c) * g x) =
        fun x => Complex.I * (fderiv ℂ H (zImPoint n x ys) d_c * g x) := by
      ext x
      exact mul_assoc _ _ _
    rw [h_assoc, MeasureTheory.integral_const_mul, h_eq_re]
  rwa [h_pull] at h_im_deriv

lemma odeReduceBound_mono (k : ℕ) {C₁ C₂ : ℕ → ℝ} (h : ∀ j, C₁ j ≤ C₂ j) (m : ℕ) :
    Distribution.odeReduceBound k C₁ m ≤ Distribution.odeReduceBound k C₂ m := by
  induction k generalizing C₁ C₂ m with
  | zero => exact h (m + 2)
  | succ k ih =>
    exact ih (fun j => add_le_add (mul_le_mul_of_nonneg_left (h j) (by positivity))
      (h (j + 1))) m

lemma odeReduceBound_zero (k m : ℕ) :
    Distribution.odeReduceBound k (fun _ => 0) m = 0 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simpa [Distribution.odeReduceBound] using ih m

lemma continuous_odeReduceBound {X : Type*} [TopologicalSpace X] (k m : ℕ)
    {C : X → ℕ → ℝ} (hC : ∀ j, Continuous (fun x => C x j)) :
    Continuous (fun x => Distribution.odeReduceBound k (C x) m) := by
  induction k generalizing C m with
  | zero => exact hC (m + 2)
  | succ k ih =>
    exact ih m (fun j => (continuous_const.mul (hC j)).add (hC (j + 1)))

lemma odeLipschitzBound_mono (N : ℕ) {C₁ C₂ : ℕ → ℝ} (h : ∀ j, C₁ j ≤ C₂ j) :
    Distribution.odeLipschitzBound N C₁ ≤ Distribution.odeLipschitzBound N C₂ := by
  cases N with
  | zero => exact h 1
  | succ k =>
    dsimp [Distribution.odeLipschitzBound]
    have hb := odeReduceBound_mono k h 1
    have h1 := h 1
    have h2 := h 2
    have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by positivity
    nlinarith

lemma odeLipschitzBound_zero (N : ℕ) :
    Distribution.odeLipschitzBound N (fun _ => 0) = 0 := by
  cases N with
  | zero => rfl
  | succ k =>
    simp [Distribution.odeLipschitzBound, odeReduceBound_zero]

lemma continuous_odeLipschitzBound {X : Type*} [TopologicalSpace X] (N : ℕ)
    {C : X → ℕ → ℝ} (hC : ∀ j, Continuous (fun x => C x j)) :
    Continuous (fun x => Distribution.odeLipschitzBound N (C x)) := by
  cases N with
  | zero => exact hC 1
  | succ k =>
    dsimp [Distribution.odeLipschitzBound]
    exact (continuous_const.mul (hC 1)).add
      (continuous_const.mul ((continuous_const.mul (hC 2)).add
        (continuous_const.mul (continuous_odeReduceBound k 1 hC))))

noncomputable def tubeRayCoeff (n M N_H : ℕ) (C_H : ℝ) (v : Fin 4 → ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (j : ℕ) : ℝ :=
  C_H * (1 + (n : ℝ) * ‖v‖) ^ M * (1 + (coneGap v)⁻¹) ^ ((n - 1) * N_H) *
    schwartzPolyIntegralBound n M (((schwartzDirDerivCLM n (-tubeImDir n v))^[j]) f)

lemma tubeRayCoeff_nonneg {n M N_H : ℕ} {C_H : ℝ} (hCH : 0 ≤ C_H)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (j : ℕ) :
    0 ≤ tubeRayCoeff n M N_H C_H v f j := by
  unfold tubeRayCoeff
  have hg : 0 < coneGap v := coneGap_pos v hv
  have h1 : 0 ≤ 1 + (coneGap v)⁻¹ := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg hCH (by positivity)) (pow_nonneg h1 _))
    (schwartzPolyIntegralBound_nonneg n M _)

lemma iter_zero_of_map_zero {E : Type*} [Zero E] {L : E → E}
    (hL : L 0 = 0) (j : ℕ) : (L^[j]) 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, hL]

lemma continuous_iter_clm {E : Type*} [TopologicalSpace E]
    {L : E → E} (hL : Continuous L) (j : ℕ) : Continuous (L^[j]) := by
  induction j with
  | zero => exact continuous_id
  | succ j ih =>
    rw [Function.iterate_succ]
    exact ih.comp hL

lemma tubeRayCoeff_zero_f (n M N_H : ℕ) (C_H : ℝ) (v : Fin 4 → ℝ) (j : ℕ) :
    tubeRayCoeff n M N_H C_H v 0 j = 0 := by
  unfold tubeRayCoeff
  have h0 : ((schwartzDirDerivCLM n (-tubeImDir n v))^[j]) 0 = 0 :=
    iter_zero_of_map_zero (map_zero (schwartzDirDerivCLM n (-tubeImDir n v))) j
  rw [h0, schwartzPolyIntegralBound_zero, mul_zero]

lemma continuous_tubeRayCoeff_f (n M N_H : ℕ) (C_H : ℝ) (v : Fin 4 → ℝ) (j : ℕ) :
    Continuous (fun f => tubeRayCoeff n M N_H C_H v f j) := by
  unfold tubeRayCoeff
  exact continuous_const.mul ((continuous_schwartzPolyIntegralBound n M).comp
    (continuous_iter_clm (schwartzDirDerivCLM n (-tubeImDir n v)).continuous j))

lemma continuous_iter_schwartzDirDerivCLM_seg (n : ℕ) (v₁ v₂ : Fin 4 → ℝ)
    (h : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (j : ℕ) :
    Continuous (fun s : ℝ =>
      ((schwartzDirDerivCLM n (-tubeImDir n ((1 - s) • v₁ + s • v₂)))^[j]) h) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    have h_step : (fun s : ℝ =>
        ((schwartzDirDerivCLM n (-tubeImDir n ((1 - s) • v₁ + s • v₂)))^[j + 1]) h) =
        fun s => ((1 - s : ℝ) : ℂ) • schwartzDirDerivCLM n (-tubeImDir n v₁)
            (((schwartzDirDerivCLM n (-tubeImDir n ((1 - s) • v₁ + s • v₂)))^[j]) h) +
          (s : ℝ) • schwartzDirDerivCLM n (-tubeImDir n v₂)
            (((schwartzDirDerivCLM n (-tubeImDir n ((1 - s) • v₁ + s • v₂)))^[j]) h) := by
      ext s x
      rw [Function.iterate_succ_apply']
      have h_dir : -tubeImDir n ((1 - s) • v₁ + s • v₂) =
          (1 - s) • (-tubeImDir n v₁) + s • (-tubeImDir n v₂) := by
        ext i μ
        dsimp [tubeImDir]
        ring
      rw [h_dir, schwartzDirDerivCLM_dir_add, schwartzDirDerivCLM_dir_smul,
        schwartzDirDerivCLM_dir_smul]
      rfl
    rw [h_step]
    have hc1 : Continuous (fun s : ℝ => ((1 - s : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)
    have hc2 : Continuous (fun s : ℝ => (s : ℝ)) := continuous_id
    exact (hc1.smul ((schwartzDirDerivCLM n (-tubeImDir n v₁)).continuous.comp ih)).add
      ((Complex.continuous_ofReal.comp hc2).smul
        ((schwartzDirDerivCLM n (-tubeImDir n v₂)).continuous.comp ih))

noncomputable def tubeRayIterIntegral (n : ℕ) (H : (Fin n → Fin 4 → ℂ) → ℂ)
    (v : Fin 4 → ℝ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  ∫ x : Fin n → Fin 4 → ℝ,
    H (tubeBoundaryLine n x v t) * (((schwartzDirDerivCLM n (-tubeImDir n v))^[j]) f) x

lemma hasDerivAt_tubeRayIterIntegral {n M N_H : ℕ}
    {H : (Fin n → Fin 4 → ℂ) → ℂ} (h_ana : AnalyticOn ℂ H (forward_tube_n n))
    {C_H : ℝ} (hCH : 0 ≤ C_H)
    (h_bd : ∀ z ∈ forward_tube_n n,
      ‖H z‖ ≤ C_H * (1 + ‖z‖) ^ M * (tubeGapFactor n z) ^ N_H)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (tubeRayIterIntegral n H v f j)
      (Complex.I * tubeRayIterIntegral n H v f (j + 1) t) t := by
  let g := ((schwartzDirDerivCLM n (-tubeImDir n v))^[j]) f
  have h_mem : zImPoint n 0 ((0 : Fin n → Fin 4 → ℝ) + t • tubeImDir n v) ∈
      forward_tube_n n := by
    rw [zero_add, ← tubeBoundaryLine_eq_zImPoint]
    exact tubeBoundaryLine_mem_forward_tube n 0 v hv ht
  have hd := hasDerivAt_zImPoint_schwartz h_ana hCH h_bd 0 (tubeImDir n v) g h_mem
  have h_fn : (fun τ : ℝ =>
      ∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x (0 + τ • tubeImDir n v)) * g x) =
      tubeRayIterIntegral n H v f j := by
    ext τ
    simp only [zero_add, ← tubeBoundaryLine_eq_zImPoint]
    rfl
  have h_val : Complex.I * (∫ x : Fin n → Fin 4 → ℝ,
      H (zImPoint n x (0 + t • tubeImDir n v)) *
        (schwartzDirDerivCLM n (-tubeImDir n v) g) x) =
      Complex.I * tubeRayIterIntegral n H v f (j + 1) t := by
    congr 1
    unfold tubeRayIterIntegral
    congr 1
    ext x
    rw [zero_add, ← tubeBoundaryLine_eq_zImPoint]
    dsimp only [g]
    rw [← Function.iterate_succ_apply' (schwartzDirDerivCLM n (-tubeImDir n v)) j f]
  rwa [h_fn, h_val] at hd

lemma norm_tubeRayIterIntegral_le {n M N_H : ℕ}
    {H : (Fin n → Fin 4 → ℂ) → ℂ} (h_ana : AnalyticOn ℂ H (forward_tube_n n))
    {C_H : ℝ} (hCH : 0 ≤ C_H)
    (h_bd : ∀ z ∈ forward_tube_n n,
      ‖H z‖ ≤ C_H * (1 + ‖z‖) ^ M * (tubeGapFactor n z) ^ N_H)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (j : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ‖tubeRayIterIntegral n H v f j t‖ ≤
      tubeRayCoeff n M N_H C_H v f j / t ^ ((n - 1) * N_H) := by
  let g := ((schwartzDirDerivCLM n (-tubeImDir n v))^[j]) f
  have ht_pos : 0 < t := ht.1
  have hg_pos : 0 < coneGap v := coneGap_pos v hv
  let K_t : ℝ := C_H * (1 + (n : ℝ) * ‖v‖) ^ M *
    ((1 + (coneGap v)⁻¹) ^ ((n - 1) * N_H) / t ^ ((n - 1) * N_H))
  have hKt_nn : 0 ≤ K_t := by
    dsimp [K_t]
    positivity
  have h_pt : ∀ x : Fin n → Fin 4 → ℝ,
      ‖H (tubeBoundaryLine n x v t) * g x‖ ≤ K_t * ((1 + ‖x‖) ^ M * ‖g x‖) := by
    intro x
    rw [norm_mul]
    have hz_mem : tubeBoundaryLine n x v t ∈ forward_tube_n n :=
      tubeBoundaryLine_mem_forward_tube n x v hv ht_pos
    have h1 := h_bd (tubeBoundaryLine n x v t) hz_mem
    have h_z_norm : ‖tubeBoundaryLine n x v t‖ ≤ ‖x‖ + (n : ℝ) * ‖v‖ := by
      rw [tubeBoundaryLine_eq_zImPoint]
      calc ‖zImPoint n x (t • tubeImDir n v)‖
          ≤ ‖x‖ + ‖t • tubeImDir n v‖ := norm_zImPoint_le n x _
        _ = ‖x‖ + t * ‖tubeImDir n v‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ ‖x‖ + 1 * ((n : ℝ) * ‖v‖) := add_le_add le_rfl
          (mul_le_mul ht.2 (norm_tubeImDir_le n v) (norm_nonneg _) zero_le_one)
        _ = ‖x‖ + (n : ℝ) * ‖v‖ := by ring
    have h_z_prod : 1 + ‖tubeBoundaryLine n x v t‖ ≤
        (1 + (n : ℝ) * ‖v‖) * (1 + ‖x‖) := by
      nlinarith [h_z_norm, norm_nonneg x,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg v)]
    have h_z_pow : (1 + ‖tubeBoundaryLine n x v t‖) ^ M ≤
        (1 + (n : ℝ) * ‖v‖) ^ M * (1 + ‖x‖) ^ M :=
      (pow_le_pow_left₀ (by positivity) h_z_prod M).trans_eq (mul_pow _ _ M)
    have h_gap := tubeGapFactor_tubeBoundaryLine_pow_le n N_H x hv ht
    have h_H_le : ‖H (tubeBoundaryLine n x v t)‖ ≤ K_t * (1 + ‖x‖) ^ M := by
      calc ‖H (tubeBoundaryLine n x v t)‖
          ≤ C_H * (1 + ‖tubeBoundaryLine n x v t‖) ^ M *
              (tubeGapFactor n (tubeBoundaryLine n x v t)) ^ N_H := h1
        _ ≤ C_H * ((1 + (n : ℝ) * ‖v‖) ^ M * (1 + ‖x‖) ^ M) *
              ((1 + (coneGap v)⁻¹) ^ ((n - 1) * N_H) / t ^ ((n - 1) * N_H)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h_z_pow hCH) h_gap
            (pow_nonneg (tubeGapFactor_nonneg hz_mem) N_H) (by positivity)
        _ = K_t * (1 + ‖x‖) ^ M := by dsimp [K_t]; ring
    calc ‖H (tubeBoundaryLine n x v t)‖ * ‖g x‖
        ≤ (K_t * (1 + ‖x‖) ^ M) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right h_H_le (norm_nonneg _)
      _ = K_t * ((1 + ‖x‖) ^ M * ‖g x‖) := mul_assoc _ _ _
  have hy_mem : zImPoint n 0 (t • tubeImDir n v) ∈ forward_tube_n n := by
    rw [← tubeBoundaryLine_eq_zImPoint]
    exact tubeBoundaryLine_mem_forward_tube n 0 v hv ht_pos
  have h_int_norm : Integrable
      (fun x : Fin n → Fin 4 → ℝ => ‖H (tubeBoundaryLine n x v t) * g x‖) volume := by
    have h_int := (integrable_zImPoint_mul_schwartz h_ana hCH h_bd hy_mem g).norm
    simpa only [← tubeBoundaryLine_eq_zImPoint] using h_int
  calc ‖tubeRayIterIntegral n H v f j t‖
      ≤ ∫ x : Fin n → Fin 4 → ℝ, ‖H (tubeBoundaryLine n x v t) * g x‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ x : Fin n → Fin 4 → ℝ, K_t * ((1 + ‖x‖) ^ M * ‖g x‖) :=
      MeasureTheory.integral_mono h_int_norm
        ((integrable_one_add_norm_pow_mul_schwartz n M g).const_mul K_t) h_pt
    _ = K_t * ∫ x : Fin n → Fin 4 → ℝ, (1 + ‖x‖) ^ M * ‖g x‖ :=
      MeasureTheory.integral_const_mul _ _
    _ ≤ K_t * schwartzPolyIntegralBound n M g :=
      mul_le_mul_of_nonneg_left (integral_one_add_norm_pow_mul_schwartz_le n M g) hKt_nn
    _ = tubeRayCoeff n M N_H C_H v f j / t ^ ((n - 1) * N_H) := by
      dsimp [K_t, tubeRayCoeff, g]
      ring

lemma lipschitz_tubeRayIterIntegral_zero {n M N_H : ℕ}
    {H : (Fin n → Fin 4 → ℂ) → ℂ} (h_ana : AnalyticOn ℂ H (forward_tube_n n))
    {C_H : ℝ} (hCH : 0 ≤ C_H)
    (h_bd : ∀ z ∈ forward_tube_n n,
      ‖H z‖ ≤ C_H * (1 + ‖z‖) ^ M * (tubeGapFactor n z) ^ N_H)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    ∀ t₁ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ t₂ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ‖tubeRayIterIntegral n H v f 0 t₁ - tubeRayIterIntegral n H v f 0 t₂‖ ≤
        Distribution.odeLipschitzBound ((n - 1) * N_H)
          (tubeRayCoeff n M N_H C_H v f) * |t₁ - t₂| := by
  refine Distribution.ode_poly_singularity_lipschitz
    (fun j => tubeRayCoeff_nonneg hCH hv f j)
    (fun j t ht => hasDerivAt_tubeRayIterIntegral h_ana hCH h_bd hv f j ht.1)
    (fun j s hs => norm_tubeRayIterIntegral_le h_ana hCH h_bd hv f j
      ⟨hs.1, by linarith [hs.2]⟩)

lemma exists_tendsto_tubeBoundary_ray {n M N_H : ℕ}
    {H : (Fin n → Fin 4 → ℂ) → ℂ} (h_ana : AnalyticOn ℂ H (forward_tube_n n))
    {C_H : ℝ} (hCH : 0 ≤ C_H)
    (h_bd : ∀ z ∈ forward_tube_n n,
      ‖H z‖ ≤ C_H * (1 + ‖z‖) ^ M * (tubeGapFactor n z) ^ N_H)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    ∃ w : ℂ,
      Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, H (tubeBoundaryLine n x v t) * f x)
        (𝓝[>] 0) (𝓝 w) ∧
      ‖w‖ ≤ (2 : ℝ) ^ ((n - 1) * N_H) * tubeRayCoeff n M N_H C_H v f 0 +
        Distribution.odeLipschitzBound ((n - 1) * N_H)
          (tubeRayCoeff n M N_H C_H v f) * (1 / 2) := by
  let L_lip : ℝ := Distribution.odeLipschitzBound ((n - 1) * N_H)
    (tubeRayCoeff n M N_H C_H v f)
  have hL_nn : 0 ≤ L_lip :=
    Distribution.odeLipschitzBound_nonneg _ (fun j => tubeRayCoeff_nonneg hCH hv f j)
  have h_lip := lipschitz_tubeRayIterIntegral_zero h_ana hCH h_bd hv f
  let t_seq : ℕ → ℝ := fun k => (1 / 4 : ℝ) / ((k : ℝ) + 1)
  have ht_seq_mem : ∀ k : ℕ, t_seq k ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨by dsimp [t_seq]; positivity, ?_⟩
    dsimp [t_seq]
    rw [div_le_iff₀ hk_pos]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let a_seq : ℕ → ℂ := fun k => tubeRayIterIntegral n H v f 0 (t_seq k)
  have h_cauchy : CauchySeq a_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((L_lip + 1) / ε)
    refine ⟨K, fun m hm l hl => ?_⟩
    rw [dist_eq_norm]
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hm_le : t_seq m ≤ (1 / 4 : ℝ) / ((K : ℝ) + 1) := by
      dsimp [t_seq]
      exact div_le_div_of_nonneg_left (by norm_num) hK_pos
        (by exact_mod_cast Nat.succ_le_succ hm)
    have hl_le : t_seq l ≤ (1 / 4 : ℝ) / ((K : ℝ) + 1) := by
      dsimp [t_seq]
      exact div_le_div_of_nonneg_left (by norm_num) hK_pos
        (by exact_mod_cast Nat.succ_le_succ hl)
    have h_diff_le : |t_seq m - t_seq l| ≤ 1 / (2 * ((K : ℝ) + 1)) := by
      rw [abs_le]
      have hm0 := (ht_seq_mem m).1
      have hl0 := (ht_seq_mem l).1
      have h_quarter_le : (1 / 4 : ℝ) / ((K : ℝ) + 1) ≤ 1 / (2 * ((K : ℝ) + 1)) := by
        rw [div_le_div_iff₀ hK_pos (by positivity)]
        linarith
      constructor <;> linarith
    have h1 := h_lip (t_seq m) (ht_seq_mem m) (t_seq l) (ht_seq_mem l)
    have h2 : L_lip * |t_seq m - t_seq l| < ε := by
      calc L_lip * |t_seq m - t_seq l|
          ≤ L_lip * (1 / (2 * ((K : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left h_diff_le hL_nn
        _ ≤ (L_lip + 1) * (1 / ((K : ℝ) + 1)) := by
          have h_inv_le : 1 / (2 * ((K : ℝ) + 1)) ≤ 1 / ((K : ℝ) + 1) :=
            one_div_le_one_div_of_le hK_pos (by linarith)
          exact mul_le_mul (by linarith) h_inv_le (by positivity) (by positivity)
        _ < (L_lip + 1) * (ε / (L_lip + 1)) := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          rw [div_lt_div_iff₀ hK_pos (by positivity)]
          linarith [(div_lt_iff₀ hε).mp hK, hε]
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact h1.trans_lt h2
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have ht_seq_zero : Tendsto t_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [t_seq, div_eq_mul_inv] using h1.const_mul (1 / 4 : ℝ)
  have h_rate : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ‖tubeRayIterIntegral n H v f 0 t - w‖ ≤ L_lip * t := by
    intro t ht
    have h_lhs : Tendsto (fun k : ℕ => ‖tubeRayIterIntegral n H v f 0 t - a_seq k‖)
        atTop (𝓝 ‖tubeRayIterIntegral n H v f 0 t - w‖) :=
      (tendsto_const_nhds.sub hw).norm
    have h_rhs : Tendsto (fun k : ℕ => L_lip * |t - t_seq k|)
        atTop (𝓝 (L_lip * t)) := by
      have habs : |t - 0| = t := by rw [sub_zero, abs_of_pos ht.1]
      have h_lim_abs : Tendsto (fun k : ℕ => L_lip * |t - t_seq k|)
          atTop (𝓝 (L_lip * |t - 0|)) :=
        (tendsto_const_nhds (x := L_lip)).mul
          (((tendsto_const_nhds (x := t)).sub ht_seq_zero).abs)
      rwa [habs] at h_lim_abs
    exact le_of_tendsto_of_tendsto h_lhs h_rhs
      (Filter.Eventually.of_forall fun k => h_lip t ht (t_seq k) (ht_seq_mem k))
  refine ⟨w, ?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (L_lip + 1))
    refine ⟨δ, lt_min (by norm_num) (div_pos hε (by positivity)), fun t ht_pos ht_dist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
    have ht_ioc : t ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
      ⟨ht_pos, ht_dist.le.trans (min_le_left _ _)⟩
    rw [dist_eq_norm]
    have h_eq0 : (∫ x : Fin n → Fin 4 → ℝ, H (tubeBoundaryLine n x v t) * f x) =
        tubeRayIterIntegral n H v f 0 t := rfl
    rw [h_eq0]
    calc ‖tubeRayIterIntegral n H v f 0 t - w‖
        ≤ L_lip * t := h_rate t ht_ioc
      _ ≤ (L_lip + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
      _ < (L_lip + 1) * (ε / (L_lip + 1)) :=
        mul_lt_mul_of_pos_left (ht_dist.trans_le (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · have h_half_mem : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
    have h_half_bd := norm_tubeRayIterIntegral_le h_ana hCH h_bd hv f 0
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h_div_eq : tubeRayCoeff n M N_H C_H v f 0 / (1 / 2 : ℝ) ^ ((n - 1) * N_H) =
        (2 : ℝ) ^ ((n - 1) * N_H) * tubeRayCoeff n M N_H C_H v f 0 := by
      rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
    rw [h_div_eq] at h_half_bd
    have h_tri : ‖w‖ ≤ ‖tubeRayIterIntegral n H v f 0 (1 / 2)‖ +
        ‖tubeRayIterIntegral n H v f 0 (1 / 2) - w‖ := by
      simpa [norm_sub_rev] using norm_add_le (tubeRayIterIntegral n H v f 0 (1 / 2))
        (w - tubeRayIterIntegral n H v f 0 (1 / 2))
    linarith [h_rate (1 / 2) h_half_mem]

lemma tendsto_tubeBoundary_ray_unique {n M N_H : ℕ}
    {H : (Fin n → Fin 4 → ℂ) → ℂ} (h_ana : AnalyticOn ℂ H (forward_tube_n n))
    {C_H : ℝ} (hCH : 0 ≤ C_H)
    (h_bd : ∀ z ∈ forward_tube_n n,
      ‖H z‖ ≤ C_H * (1 + ‖z‖) ^ M * (tubeGapFactor n z) ^ N_H)
    {v₁ v₂ : Fin 4 → ℝ} (hv₁ : v₁ ∈ forward_light_cone) (hv₂ : v₂ ∈ forward_light_cone)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) {w₁ w₂ : ℂ}
    (hw₁ : Tendsto (fun t : ℝ => ∫ x, H (tubeBoundaryLine n x v₁ t) * f x) (𝓝[>] 0) (𝓝 w₁))
    (hw₂ : Tendsto (fun t : ℝ => ∫ x, H (tubeBoundaryLine n x v₂ t) * f x) (𝓝[>] 0) (𝓝 w₂)) :
    w₁ = w₂ := by
  let h := schwartzDirDerivCLM n (-tubeImDir n (v₂ - v₁)) f
  let v_seg : ℝ → Fin 4 → ℝ := fun s => (1 - s) • v₁ + s • v₂
  let g_min : ℝ := min (coneGap v₁) (coneGap v₂)
  have hg_min_pos : 0 < g_min := lt_min (coneGap_pos v₁ hv₁) (coneGap_pos v₂ hv₂)
  have hv_seg_gap : ∀ s ∈ Set.Icc (0 : ℝ) 1, g_min ≤ coneGap (v_seg s) := by
    intro s hs
    have h1 := coneGap_add_ge ((1 - s) • v₁) (s • v₂)
    rw [coneGap_smul_of_nonneg (by linarith [hs.2]), coneGap_smul_of_nonneg hs.1] at h1
    have hg1 : g_min ≤ coneGap v₁ := min_le_left _ _
    have hg2 : g_min ≤ coneGap v₂ := min_le_right _ _
    have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
    nlinarith [hs.1]
  have hv_seg_cone : ∀ s ∈ Set.Icc (0 : ℝ) 1, v_seg s ∈ forward_light_cone := fun s hs =>
    (mem_forward_light_cone_iff_coneGap_pos _).mpr (hg_min_pos.trans_le (hv_seg_gap s hs))
  have hv_seg_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖v_seg s‖ ≤ ‖v₁‖ + ‖v₂‖ := by
    intro s hs
    calc ‖(1 - s) • v₁ + s • v₂‖
        ≤ ‖(1 - s) • v₁‖ + ‖s • v₂‖ := norm_add_le _ _
      _ = (1 - s) * ‖v₁‖ + s * ‖v₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
          Real.norm_of_nonneg hs.1]
      _ ≤ 1 * ‖v₁‖ + 1 * ‖v₂‖ := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith [hs.1]) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _))
      _ = ‖v₁‖ + ‖v₂‖ := by ring
  have h_poly_ub : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      schwartzPolyIntegralBound n M
        (((schwartzDirDerivCLM n (-tubeImDir n (v_seg s)))^[j]) h) ≤ B := by
    intro j
    have hc : Continuous (fun s : ℝ => schwartzPolyIntegralBound n M
        (((schwartzDirDerivCLM n (-tubeImDir n (v_seg s)))^[j]) h)) :=
      (continuous_schwartzPolyIntegralBound n M).comp
        (continuous_iter_schwartzDirDerivCLM_seg n v₁ v₂ h j)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun s hs => ?_⟩
    have hs_le := hB s hs
    rw [Real.norm_of_nonneg (schwartzPolyIntegralBound_nonneg n M _)] at hs_le
    exact hs_le.trans (le_max_left _ _)
  let B_poly : ℕ → ℝ := fun j => (h_poly_ub j).choose
  let C_seg : ℕ → ℝ := fun j =>
    C_H * (1 + (n : ℝ) * (‖v₁‖ + ‖v₂‖)) ^ M * (1 + g_min⁻¹) ^ ((n - 1) * N_H) * B_poly j
  have h_coeff_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ,
      tubeRayCoeff n M N_H C_H (v_seg s) h j ≤ C_seg j := by
    intro s hs j
    unfold tubeRayCoeff
    dsimp [C_seg]
    have h_v : (1 + (n : ℝ) * ‖v_seg s‖) ^ M ≤ (1 + (n : ℝ) * (‖v₁‖ + ‖v₂‖)) ^ M := by
      refine pow_le_pow_left₀ (by positivity) ?_ M
      nlinarith [hv_seg_norm s hs, Nat.cast_nonneg (α := ℝ) n]
    have h_g : (1 + (coneGap (v_seg s))⁻¹) ^ ((n - 1) * N_H) ≤
        (1 + g_min⁻¹) ^ ((n - 1) * N_H) := by
      refine pow_le_pow_left₀ ?_ ?_ _
      · have hg_s := hv_seg_gap s hs
        have : 0 < coneGap (v_seg s) := hg_min_pos.trans_le hg_s
        positivity
      · gcongr
        exact hv_seg_gap s hs
    have h_p : schwartzPolyIntegralBound n M
        (((schwartzDirDerivCLM n (-tubeImDir n (v_seg s)))^[j]) h) ≤ B_poly j :=
      (h_poly_ub j).choose_spec.2 s hs
    refine mul_le_mul ?_ h_p (schwartzPolyIntegralBound_nonneg n M _) (by positivity)
    refine mul_le_mul (mul_le_mul_of_nonneg_left h_v hCH) h_g ?_ (by positivity)
    have hg_s := hv_seg_gap s hs
    have : 0 < coneGap (v_seg s) := hg_min_pos.trans_le hg_s
    positivity
  let M_seg : ℝ := (2 : ℝ) ^ ((n - 1) * N_H) * C_seg 0 +
    Distribution.odeLipschitzBound ((n - 1) * N_H) C_seg
  have h_Ih_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ‖tubeRayIterIntegral n H (v_seg s) h 0 t‖ ≤ M_seg := by
    intro s hs t ht
    have hv_s := hv_seg_cone s hs
    have h_half := norm_tubeRayIterIntegral_le h_ana hCH h_bd hv_s h 0
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h_div_eq : tubeRayCoeff n M N_H C_H (v_seg s) h 0 / (1 / 2 : ℝ) ^ ((n - 1) * N_H) =
        (2 : ℝ) ^ ((n - 1) * N_H) * tubeRayCoeff n M N_H C_H (v_seg s) h 0 := by
      rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
    rw [h_div_eq] at h_half
    have h_lip := lipschitz_tubeRayIterIntegral_zero h_ana hCH h_bd hv_s h
      t ht (1 / 2) ⟨by norm_num, le_rfl⟩
    have ht_diff : |t - 1 / 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hL_mono := odeLipschitzBound_mono ((n - 1) * N_H) (h_coeff_le s hs)
    have hL_nn := Distribution.odeLipschitzBound_nonneg ((n - 1) * N_H)
      (fun j => tubeRayCoeff_nonneg (M := M) (N_H := N_H) hCH hv_s h j)
    have h_tri : ‖tubeRayIterIntegral n H (v_seg s) h 0 t‖ ≤
        ‖tubeRayIterIntegral n H (v_seg s) h 0 (1 / 2)‖ +
          ‖tubeRayIterIntegral n H (v_seg s) h 0 t -
            tubeRayIterIntegral n H (v_seg s) h 0 (1 / 2)‖ := by
      simpa [add_comm] using norm_add_le
        (tubeRayIterIntegral n H (v_seg s) h 0 t -
          tubeRayIterIntegral n H (v_seg s) h 0 (1 / 2))
        (tubeRayIterIntegral n H (v_seg s) h 0 (1 / 2))
    have hc0 := h_coeff_le s hs 0
    have h_lip1 : ‖tubeRayIterIntegral n H (v_seg s) h 0 t -
        tubeRayIterIntegral n H (v_seg s) h 0 (1 / 2)‖ ≤
        Distribution.odeLipschitzBound ((n - 1) * N_H) C_seg := by
      calc ‖tubeRayIterIntegral n H (v_seg s) h 0 t -
            tubeRayIterIntegral n H (v_seg s) h 0 (1 / 2)‖
          ≤ Distribution.odeLipschitzBound ((n - 1) * N_H)
              (tubeRayCoeff n M N_H C_H (v_seg s) h) * |t - 1 / 2| := h_lip
        _ ≤ Distribution.odeLipschitzBound ((n - 1) * N_H)
              (tubeRayCoeff n M N_H C_H (v_seg s) h) * 1 :=
          mul_le_mul_of_nonneg_left ht_diff hL_nn
        _ ≤ Distribution.odeLipschitzBound ((n - 1) * N_H) C_seg := by linarith
    have h_c0_pow : (2 : ℝ) ^ ((n - 1) * N_H) * tubeRayCoeff n M N_H C_H (v_seg s) h 0 ≤
        (2 : ℝ) ^ ((n - 1) * N_H) * C_seg 0 :=
      mul_le_mul_of_nonneg_left hc0 (by positivity)
    dsimp [M_seg]
    linarith
  have h_diff_ray : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ‖(∫ x, H (tubeBoundaryLine n x v₂ t) * f x) -
        (∫ x, H (tubeBoundaryLine n x v₁ t) * f x)‖ ≤ M_seg * t := by
    intro t ht
    let y₀ := t • tubeImDir n v₁
    let d := t • tubeImDir n (v₂ - v₁)
    have h_line_eq : ∀ s (x : Fin n → Fin 4 → ℝ),
        tubeBoundaryLine n x (v_seg s) t = zImPoint n x (y₀ + s • d) := by
      intro s x
      ext i μ
      dsimp [tubeBoundaryLine, zImPoint, y₀, d, tubeImDir, v_seg]
      push_cast
      ring
    have h_dw : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ : ℝ => ∫ x, H (tubeBoundaryLine n x (v_seg τ) t) * f x)
          (Complex.I * ((t : ℂ) * tubeRayIterIntegral n H (v_seg s) h 0 t))
          (Set.Icc 0 1) s := by
      intro s hs
      have hs_mem : zImPoint n 0 (y₀ + s • d) ∈ forward_tube_n n := by
        rw [← h_line_eq s 0]
        exact tubeBoundaryLine_mem_forward_tube n 0 (v_seg s) (hv_seg_cone s hs) ht.1
      have hd := hasDerivAt_zImPoint_schwartz h_ana hCH h_bd y₀ d f hs_mem
      have h_fn : (fun τ : ℝ => ∫ x, H (zImPoint n x (y₀ + τ • d)) * f x) =
          fun τ => ∫ x, H (tubeBoundaryLine n x (v_seg τ) t) * f x := by
        ext τ
        simp only [h_line_eq]
      have h_val : (∫ x, H (zImPoint n x (y₀ + s • d)) * (schwartzDirDerivCLM n (-d) f) x) =
          (t : ℂ) * tubeRayIterIntegral n H (v_seg s) h 0 t := by
        have h_neg_d : -d = t • (-tubeImDir n (v₂ - v₁)) := by
          ext i μ
          dsimp [d]
          simp [mul_neg]
        have h_ig : (fun x => H (zImPoint n x (y₀ + s • d)) *
            (schwartzDirDerivCLM n (-d) f) x) =
            fun x => (t : ℂ) * (H (tubeBoundaryLine n x (v_seg s) t) * h x) := by
          ext x
          rw [← h_line_eq s x, h_neg_d, schwartzDirDerivCLM_dir_smul]
          change H (tubeBoundaryLine n x (v_seg s) t) * ((t : ℂ) * h x) = _
          ring
        rw [h_ig, MeasureTheory.integral_const_mul]
        rfl
      rw [h_fn, h_val] at hd
      exact hd.hasDerivWithinAt
    have h_nb : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖Complex.I * ((t : ℂ) * tubeRayIterIntegral n H (v_seg s) h 0 t)‖ ≤ M_seg * t := by
      intro s hs
      rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (h_Ih_bd s hs t ht) ht.1.le
    have h_mvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      h_dw h_nb ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hv0 : v_seg 0 = v₁ := by ext μ; simp [v_seg]
    have hv1 : v_seg 1 = v₂ := by ext μ; simp [v_seg]
    simpa [hv0, hv1] using h_mvt
  have h_lim_lhs : Tendsto
      (fun t : ℝ => ‖(∫ x, H (tubeBoundaryLine n x v₂ t) * f x) -
        (∫ x, H (tubeBoundaryLine n x v₁ t) * f x)‖)
      (𝓝[>] 0) (𝓝 ‖w₂ - w₁‖) := (hw₂.sub hw₁).norm
  have h_lim_rhs : Tendsto (fun t : ℝ => M_seg * t) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => M_seg * t) (𝓝[>] (0 : ℝ)) (𝓝 (M_seg * 0)) :=
      (tendsto_const_nhds (x := M_seg)).mul
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ))))
    simpa using h0
  have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(∫ x, H (tubeBoundaryLine n x v₂ t) * f x) -
        (∫ x, H (tubeBoundaryLine n x v₁ t) * f x)‖ ≤ M_seg * t := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact h_diff_ray t ⟨ht.1, ht.2.le⟩
  have h_norm_le : ‖w₂ - w₁‖ ≤ 0 := le_of_tendsto_of_tendsto h_lim_lhs h_lim_rhs h_ev
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h_norm_le)).symm

noncomputable def vladimirovFromTubeVal {κ : Type*}
    {H : ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H) (n : ℕ) (α : Fin n → κ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) : ℂ :=
  (exists_tendsto_tubeBoundary_ray (h_ana n α) (h_growth n α).choose_spec.choose_spec.choose_spec.1
    (h_growth n α).choose_spec.choose_spec.choose_spec.2
    unit_time_vector_mem_forward_light_cone f).choose

lemma tendsto_vladimirovFromTubeVal_unit {κ : Type*}
    {H : ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H) (n : ℕ) (α : Fin n → κ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        H n α (tubeBoundaryLine n x unit_time_vector t) * f x)
      (𝓝[>] 0) (𝓝 (vladimirovFromTubeVal h_ana h_growth n α f)) :=
  (exists_tendsto_tubeBoundary_ray (h_ana n α)
    (h_growth n α).choose_spec.choose_spec.choose_spec.1
    (h_growth n α).choose_spec.choose_spec.choose_spec.2
    unit_time_vector_mem_forward_light_cone f).choose_spec.1

lemma tendsto_vladimirovFromTubeVal {κ : Type*}
    {H : ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H) (n : ℕ) (α : Fin n → κ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, H n α (tubeBoundaryLine n x v t) * f x)
      (𝓝[>] 0) (𝓝 (vladimirovFromTubeVal h_ana h_growth n α f)) := by
  obtain ⟨C_H, M, N_H, hCH, h_bd⟩ := h_growth n α
  obtain ⟨w_v, hw_v, _⟩ := exists_tendsto_tubeBoundary_ray (h_ana n α) hCH h_bd hv f
  have h_eq := tendsto_tubeBoundary_ray_unique (h_ana n α) hCH h_bd
    hv unit_time_vector_mem_forward_light_cone f hw_v
    (tendsto_vladimirovFromTubeVal_unit h_ana h_growth n α f)
  rwa [h_eq] at hw_v

noncomputable def vladimirovFromTubeCLM {κ : Type*}
    {H : ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H) (n : ℕ) (α : Fin n → κ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ := by
  let L_lin : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →ₗ[ℂ] ℂ :=
    { toFun := vladimirovFromTubeVal h_ana h_growth n α
      map_add' := fun f g => by
        obtain ⟨C_H, M, N_H, hCH, h_bd⟩ := h_growth n α
        have hf := tendsto_vladimirovFromTubeVal_unit h_ana h_growth n α f
        have hg := tendsto_vladimirovFromTubeVal_unit h_ana h_growth n α g
        have hfg := tendsto_vladimirovFromTubeVal_unit h_ana h_growth n α (f + g)
        have h_ev : (fun t : ℝ => ∫ x,
            H n α (tubeBoundaryLine n x unit_time_vector t) * (f + g) x) =ᶠ[𝓝[>] 0]
            fun t => (∫ x, H n α (tubeBoundaryLine n x unit_time_vector t) * f x) +
              (∫ x, H n α (tubeBoundaryLine n x unit_time_vector t) * g x) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hy : zImPoint n 0 (t • tubeImDir n unit_time_vector) ∈ forward_tube_n n := by
            rw [← tubeBoundaryLine_eq_zImPoint]
            exact tubeBoundaryLine_mem_forward_tube n 0 unit_time_vector
              unit_time_vector_mem_forward_light_cone ht
          have h_if : Integrable (fun x =>
              H n α (tubeBoundaryLine n x unit_time_vector t) * f x) volume := by
            simpa only [← tubeBoundaryLine_eq_zImPoint] using
              integrable_zImPoint_mul_schwartz (h_ana n α) hCH h_bd hy f
          have h_ig : Integrable (fun x =>
              H n α (tubeBoundaryLine n x unit_time_vector t) * g x) volume := by
            simpa only [← tubeBoundaryLine_eq_zImPoint] using
              integrable_zImPoint_mul_schwartz (h_ana n α) hCH h_bd hy g
          have h_add_pt : (fun x =>
              H n α (tubeBoundaryLine n x unit_time_vector t) * (f + g) x) =
              fun x => H n α (tubeBoundaryLine n x unit_time_vector t) * f x +
                H n α (tubeBoundaryLine n x unit_time_vector t) * g x := by
            ext x
            exact mul_add _ _ _
          rw [h_add_pt, MeasureTheory.integral_add h_if h_ig]
        exact tendsto_nhds_unique hfg ((hf.add hg).congr' h_ev.symm)
      map_smul' := fun c f => by
        have hf := tendsto_vladimirovFromTubeVal_unit h_ana h_growth n α f
        have hcf := tendsto_vladimirovFromTubeVal_unit h_ana h_growth n α (c • f)
        have h_ev : (fun t : ℝ => ∫ x,
            H n α (tubeBoundaryLine n x unit_time_vector t) * (c • f) x) =ᶠ[𝓝[>] 0]
            fun t => c * ∫ x, H n α (tubeBoundaryLine n x unit_time_vector t) * f x := by
          filter_upwards [self_mem_nhdsWithin] with t _
          have h_pt : (fun x => H n α (tubeBoundaryLine n x unit_time_vector t) * (c • f) x) =
              fun x => c * (H n α (tubeBoundaryLine n x unit_time_vector t) * f x) := by
            ext x
            change H n α (tubeBoundaryLine n x unit_time_vector t) * (c * f x) = _
            ring
          rw [h_pt, MeasureTheory.integral_const_mul]
        simpa using tendsto_nhds_unique hcf ((hf.const_mul c).congr' h_ev.symm) }
  refine { toLinearMap := L_lin, cont := ?_ }
  refine continuous_of_tendsto_nhds_zero L_lin ?_
  let C_H := (h_growth n α).choose
  let M := (h_growth n α).choose_spec.choose
  let N_H := (h_growth n α).choose_spec.choose_spec.choose
  let U_bd : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ → ℝ := fun f =>
    (2 : ℝ) ^ ((n - 1) * N_H) * tubeRayCoeff n M N_H C_H unit_time_vector f 0 +
      Distribution.odeLipschitzBound ((n - 1) * N_H)
        (tubeRayCoeff n M N_H C_H unit_time_vector f) * (1 / 2)
  have hU_cont : Continuous U_bd :=
    (continuous_const.mul (continuous_tubeRayCoeff_f n M N_H C_H unit_time_vector 0)).add
      ((continuous_odeLipschitzBound ((n - 1) * N_H)
        (fun j => continuous_tubeRayCoeff_f n M N_H C_H unit_time_vector j)).mul continuous_const)
  have hU_zero : U_bd 0 = 0 := by
    dsimp [U_bd]
    have h_fn : tubeRayCoeff n M N_H C_H unit_time_vector 0 = fun _ => 0 := by
      ext j
      exact tubeRayCoeff_zero_f n M N_H C_H unit_time_vector j
    rw [h_fn, odeLipschitzBound_zero]
    ring
  have hU_lim : Tendsto U_bd (𝓝 0) (𝓝 0) := hU_zero ▸ hU_cont.continuousAt
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun f => ?_) hU_lim)
  exact (exists_tendsto_tubeBoundary_ray (h_ana n α)
    (h_growth n α).choose_spec.choose_spec.choose_spec.1
    (h_growth n α).choose_spec.choose_spec.choose_spec.2
    unit_time_vector_mem_forward_light_cone f).choose_spec.2

@[simp]
lemma vladimirovFromTubeCLM_apply {κ : Type*}
    {H : ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H) (n : ℕ) (α : Fin n → κ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    vladimirovFromTubeCLM h_ana h_growth n α f =
      vladimirovFromTubeVal h_ana h_growth n α f := rfl

noncomputable def vladimirovFromTubeWightmanFamily {κ : Type*}
    {H : ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H) : WightmanFamily κ :=
  fun n α => _root_.ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) ℂ (vladimirovFromTubeCLM h_ana h_growth n α)

@[simp]
lemma vladimirovFromTubeWightmanFamily_apply {κ : Type*}
    {H : ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H) (n : ℕ) (α : Fin n → κ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    vladimirovFromTubeWightmanFamily h_ana h_growth n α f =
      vladimirovFromTubeVal h_ana h_growth n α f := rfl

noncomputable def vladimirovFromTubeExtension {κ : Type*}
    {H : ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H) :
    TubeExtension (vladimirovFromTubeWightmanFamily h_ana h_growth) where
  H := H
  analytic := h_ana
  boundary := fun n α f _v hv => tendsto_vladimirovFromTubeVal h_ana h_growth n α f hv

lemma minkowskiFourier_schwartzDirDerivCLM (n : ℕ) (d : Fin n → Fin 4 → ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (schwartzDirDerivCLM n d f) p =
      (Complex.I * ((∑ k : Fin n, minkowskiInner (p k) (d k) : ℝ) : ℂ)) *
        minkowskiFourier f p := by
  rw [← minkowskiFourierCLM_apply, ← minkowskiFourierCLM_apply]
  let e : (EuclideanSpace ℝ (Fin n × Fin 4)) ≃L[ℝ] (Fin n → Fin 4 → ℝ) :=
    (piSpaceEquiv n).symm.trans (minkowskiFlipEquiv n)
  let m : EuclideanSpace ℝ (Fin n × Fin 4) := piSpaceEquiv n (minkowskiFlipFun n d)
  have hem : e m = d := by
    change minkowskiFlipEquiv n ((piSpaceEquiv n).symm
      (piSpaceEquiv n (minkowskiFlipFun n d))) = d
    rw [(piSpaceEquiv n).symm_apply_apply]
    exact minkowskiFlipFun_involutive n d
  let g_euclid : SchwartzMap (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  let ξ : EuclideanSpace ℝ (Fin n × Fin 4) := piSpaceEquiv n (posScaledMomentumN n p)
  have h_comp : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (schwartzDirDerivCLM n d f) =
      LineDeriv.lineDerivOp m g_euclid := by
    dsimp [g_euclid, schwartzDirDerivCLM]
    rw [← hem]
    exact (SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℂ) m e f).symm
  have h_eval1 : (minkowskiFourierCLM n (schwartzDirDerivCLM n d f)) p =
      (FourierTransform.fourier (LineDeriv.lineDerivOp m g_euclid)) ξ := by
    change ((schwartzCompCLE ((posScaledMomentumEquivN n).trans (piSpaceEquiv n)))
      ((schwartzFourierCLE (EuclideanSpace ℝ (Fin n × Fin 4)))
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (schwartzDirDerivCLM n d f)))) p = _
    rw [h_comp]
    rfl
  have h_eval2 : (minkowskiFourierCLM n f) p = (FourierTransform.fourier g_euclid) ξ := rfl
  rw [h_eval1, h_eval2, SchwartzMap.fourier_lineDerivOp_eq]
  have h_temp : (fun u : EuclideanSpace ℝ (Fin n × Fin 4) => inner ℝ u m).HasTemperateGrowth :=
    ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [_root_.smul_apply, SchwartzMap.smulLeftCLM_apply_apply h_temp]
  simp only [Complex.real_smul, smul_eq_mul, real_inner_comm m ξ]
  have h_ph := fourier_phase_eq_n n p d
  have h_in : 2 * Real.pi * inner ℝ m ξ = ∑ k : Fin n, minkowskiInner (p k) (d k) := by
    dsimp [m, ξ]
    linarith
  have h_cast : (2 * (Real.pi : ℂ) * Complex.I) *
      (((inner ℝ m ξ : ℝ) : ℂ) * (FourierTransform.fourier g_euclid) ξ) =
      (Complex.I * (((2 * Real.pi * inner ℝ m ξ : ℝ) : ℂ))) *
        (FourierTransform.fourier g_euclid) ξ := by
    push_cast
    ring
  rw [h_cast, h_in]

noncomputable def zImPointIntegralCLM {n M N_H : ℕ}
    {H : (Fin n → Fin 4 → ℂ) → ℂ} (h_ana : AnalyticOn ℂ H (forward_tube_n n))
    {C_H : ℝ} (hCH : 0 ≤ C_H)
    (h_bd : ∀ z ∈ forward_tube_n n,
      ‖H z‖ ≤ C_H * (1 + ‖z‖) ^ M * (tubeGapFactor n z) ^ N_H)
    {y : Fin n → Fin 4 → ℝ} (hy : zImPoint n 0 y ∈ forward_tube_n n) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ := by
  let L_lin : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x y) * f x
      map_add' := fun f g => by
        have hf := integrable_zImPoint_mul_schwartz h_ana hCH h_bd hy f
        have hg := integrable_zImPoint_mul_schwartz h_ana hCH h_bd hy g
        have h_pt : (fun x => H (zImPoint n x y) * (f + g) x) =
            fun x => H (zImPoint n x y) * f x + H (zImPoint n x y) * g x := by
          ext x
          exact mul_add _ _ _
        rw [h_pt, MeasureTheory.integral_add hf hg]
      map_smul' := fun c f => by
        have h_pt : (fun x => H (zImPoint n x y) * (c • f) x) =
            fun x => c * (H (zImPoint n x y) * f x) := by
          ext x
          change H (zImPoint n x y) * (c * f x) = _
          ring
        rw [h_pt, MeasureTheory.integral_const_mul]
        rfl }
  refine { toLinearMap := L_lin, cont := ?_ }
  refine continuous_of_tendsto_nhds_zero L_lin ?_
  let K : ℝ := C_H * (1 + ‖y‖) ^ M * (tubeGapFactor n (zImPoint n 0 y)) ^ N_H
  have hK_cont : Continuous (fun f => K * schwartzPolyIntegralBound n M f) :=
    continuous_const.mul (continuous_schwartzPolyIntegralBound n M)
  have hK_lim : Tendsto (fun f => K * schwartzPolyIntegralBound n M f) (𝓝 0) (𝓝 0) := by
    have h0 : K * schwartzPolyIntegralBound n M 0 = 0 := by
      rw [schwartzPolyIntegralBound_zero, mul_zero]
    exact h0 ▸ hK_cont.continuousAt
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun f => ?_) hK_lim)
  have h_pt_le : ∀ x : Fin n → Fin 4 → ℝ,
      ‖H (zImPoint n x y) * f x‖ ≤ K * ((1 + ‖x‖) ^ M * ‖f x‖) := by
    intro x
    rw [norm_mul]
    have hz : zImPoint n x y ∈ forward_tube_n n := (zImPoint_mem_forward_tube_iff n x y).mpr hy
    have h_Hz := h_bd _ hz
    rw [tubeGapFactor_zImPoint_eq n x y] at h_Hz
    have h_z_le : 1 + ‖zImPoint n x y‖ ≤ (1 + ‖y‖) * (1 + ‖x‖) := by
      have hn1 := norm_zImPoint_le n x y
      nlinarith [norm_nonneg x, norm_nonneg y]
    have h_pow : (1 + ‖zImPoint n x y‖) ^ M ≤ (1 + ‖y‖) ^ M * (1 + ‖x‖) ^ M :=
      (pow_le_pow_left₀ (by positivity) h_z_le M).trans_eq (mul_pow _ _ M)
    have h_gap_nn : 0 ≤ (tubeGapFactor n (zImPoint n 0 y)) ^ N_H :=
      pow_nonneg (tubeGapFactor_nonneg hy) N_H
    calc ‖H (zImPoint n x y)‖ * ‖f x‖
        ≤ (C_H * ((1 + ‖y‖) ^ M * (1 + ‖x‖) ^ M) *
            (tubeGapFactor n (zImPoint n 0 y)) ^ N_H) * ‖f x‖ := by
          refine mul_le_mul_of_nonneg_right (h_Hz.trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_pow hCH) h_gap_nn
      _ = K * ((1 + ‖x‖) ^ M * ‖f x‖) := by dsimp [K]; ring
  calc ‖L_lin f‖ ≤ ∫ x : Fin n → Fin 4 → ℝ, ‖H (zImPoint n x y) * f x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : Fin n → Fin 4 → ℝ, K * ((1 + ‖x‖) ^ M * ‖f x‖) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_one_add_norm_pow_mul_schwartz n M f).const_mul K)
          (Filter.Eventually.of_forall h_pt_le)
    _ = K * ∫ x : Fin n → Fin 4 → ℝ, (1 + ‖x‖) ^ M * ‖f x‖ :=
        MeasureTheory.integral_const_mul K _
    _ ≤ K * schwartzPolyIntegralBound n M f :=
        mul_le_mul_of_nonneg_left (integral_one_add_norm_pow_mul_schwartz_le n M f)
          (mul_nonneg (mul_nonneg hCH (by positivity))
            (pow_nonneg (tubeGapFactor_nonneg hy) N_H))

@[simp]
lemma zImPointIntegralCLM_apply {n M N_H : ℕ}
    {H : (Fin n → Fin 4 → ℂ) → ℂ} (h_ana : AnalyticOn ℂ H (forward_tube_n n))
    {C_H : ℝ} (hCH : 0 ≤ C_H)
    (h_bd : ∀ z ∈ forward_tube_n n,
      ‖H z‖ ≤ C_H * (1 + ‖z‖) ^ M * (tubeGapFactor n z) ^ N_H)
    {y : Fin n → Fin 4 → ℝ} (hy : zImPoint n 0 y ∈ forward_tube_n n)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    zImPointIntegralCLM h_ana hCH h_bd hy f =
      ∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x y) * f x := rfl

lemma exists_cone_sep_of_notMem_closure {Q : Fin 4 → ℝ}
    (hQ : Q ∉ closure forward_light_cone) :
    ∃ w ∈ forward_light_cone, minkowskiInner Q w < 0 := by
  rw [closure_forward_light_cone_eq] at hQ
  let sq_sp : ℝ := (Q 1) ^ 2 + (Q 2) ^ 2 + (Q 3) ^ 2
  let s_Q : ℝ := Real.sqrt sq_sp
  have hsq_nn : 0 ≤ sq_sp := by positivity
  have hs_nn : 0 ≤ s_Q := Real.sqrt_nonneg _
  have hs_sq : s_Q ^ 2 = sq_sp := Real.sq_sqrt hsq_nn
  have hQ0_lt : Q 0 < s_Q := by
    by_contra h_ge
    push Not at h_ge
    apply hQ
    refine ⟨by linarith, ?_⟩
    rw [minkowskiInner_explicit]
    have h1 : s_Q ^ 2 ≤ (Q 0) ^ 2 := by nlinarith
    dsimp [sq_sp] at hs_sq
    linarith
  by_cases hs0 : s_Q = 0
  · refine ⟨unit_time_vector, unit_time_vector_mem_forward_light_cone, ?_⟩
    rw [minkowskiInner_explicit]
    simp only [unit_time_vector, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_one, mul_zero]
    linarith
  · have hs_pos : 0 < s_Q := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    let θ : ℝ := max 0 ((Q 0 + s_Q) / (2 * s_Q))
    have hθ_nn : 0 ≤ θ := le_max_left _ _
    have hθ_lt : θ < 1 := by
      refine max_lt zero_lt_one ?_
      rw [div_lt_one (by positivity)]
      linarith
    let c : ℝ := θ / s_Q
    let w : Fin 4 → ℝ := fun μ => if μ = 0 then 1 else c * Q μ
    have hw_cone : w ∈ forward_light_cone := by
      refine ⟨by simp [w], ?_⟩
      rw [minkowskiInner_explicit]
      simp only [w, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      have h_sp : (c * Q 1) * (c * Q 1) + (c * Q 2) * (c * Q 2) + (c * Q 3) * (c * Q 3) =
          θ ^ 2 := by
        calc (c * Q 1) * (c * Q 1) + (c * Q 2) * (c * Q 2) + (c * Q 3) * (c * Q 3)
            = c ^ 2 * sq_sp := by dsimp [sq_sp]; ring
          _ = (θ / s_Q) ^ 2 * s_Q ^ 2 := by rw [← hs_sq]
          _ = θ ^ 2 := by
              rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs_pos.ne')]
      have hθ_sq : θ ^ 2 < 1 := by nlinarith
      linarith
    refine ⟨w, hw_cone, ?_⟩
    rw [minkowskiInner_explicit]
    simp only [w, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_one]
    have h_dot : Q 1 * (c * Q 1) + Q 2 * (c * Q 2) + Q 3 * (c * Q 3) = θ * s_Q := by
      calc Q 1 * (c * Q 1) + Q 2 * (c * Q 2) + Q 3 * (c * Q 3)
          = c * sq_sp := by dsimp [sq_sp]; ring
        _ = (θ / s_Q) * s_Q ^ 2 := by rw [← hs_sq]
        _ = θ * s_Q := by field_simp [hs_pos.ne']
    have h_goal_eq : Q 0 - Q 1 * (c * Q 1) - Q 2 * (c * Q 2) - Q 3 * (c * Q 3) =
        Q 0 - θ * s_Q := by linarith
    rw [h_goal_eq]
    by_cases h_neg : (Q 0 + s_Q) / (2 * s_Q) ≤ 0
    · have hθ0 : θ = 0 := max_eq_left h_neg
      have hQ0_neg : Q 0 ≤ -s_Q := by
        have h_num : Q 0 + s_Q ≤ 0 := by
          by_contra hp
          push Not at hp
          have h_div : 0 < (Q 0 + s_Q) / (2 * s_Q) := div_pos hp (by positivity)
          linarith
        linarith
      rw [hθ0, zero_mul]
      linarith
    · push Not at h_neg
      have hθ_val : θ = (Q 0 + s_Q) / (2 * s_Q) := max_eq_right h_neg.le
      have h_prod : θ * s_Q = (Q 0 + s_Q) / 2 := by
        rw [hθ_val]
        field_simp [hs_pos.ne']
      linarith

lemma exists_div_exp_sub_one_schwartz (n : ℕ) {q : Fin n → Fin 4 → ℝ}
    (hq : ∑ i : Fin n, q i ≠ 0) :
    ∃ r_q : ℝ, 0 < r_q ∧ ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Metric.ball q r_q →
      ∃ (a : Fin 4 → ℝ) (h : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
        invMinkowskiFourierCLM n g =
          schwartzDiagTranslateN n a (invMinkowskiFourierCLM n h) -
            invMinkowskiFourierCLM n h := by
  let P_tot : Fin 4 → ℝ := ∑ i : Fin n, q i
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : Fin 4, P_tot μ₀ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hq (funext h_all)
  let sgn : ℝ := if μ₀.val = 0 then 1 else -1
  let a : Fin 4 → ℝ := fun μ => if μ.val = μ₀.val then sgn * Real.pi / P_tot μ₀ else 0
  have ha_inner : minkowskiInner P_tot a = Real.pi := by
    rw [minkowskiInner_explicit]
    fin_cases μ₀ <;>
      (dsimp [a, sgn] at hμ₀ ⊢; field_simp [hμ₀]; ring)
  let L_tot : (Fin n → Fin 4 → ℝ) →L[ℝ] ℝ :=
    ((LinearMap.mkContinuous
      { toFun := fun u : Fin 4 → ℝ => minkowskiInner u a
        map_add' := fun u v => by simp [minkowskiInner_explicit]; ring
        map_smul' := fun r u => by simp [minkowskiInner_explicit]; ring }
      (∑ μ : Fin 4, |a μ|)
      (fun u => by
        change ‖minkowskiInner u a‖ ≤ (∑ μ : Fin 4, |a μ|) * ‖u‖
        rw [minkowskiInner_explicit, Real.norm_eq_abs]
        have h0 := norm_le_pi_norm u 0
        have h1 := norm_le_pi_norm u 1
        have h2 := norm_le_pi_norm u 2
        have h3 := norm_le_pi_norm u 3
        rw [Fin.sum_univ_four]
        have ha0 : |u 0 * a 0| ≤ ‖u‖ * |a 0| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
        have ha1 : |u 1 * a 1| ≤ ‖u‖ * |a 1| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        have ha2 : |u 2 * a 2| ≤ ‖u‖ * |a 2| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        have ha3 : |u 3 * a 3| ≤ ‖u‖ * |a 3| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        calc |u 0 * a 0 - u 1 * a 1 - u 2 * a 2 - u 3 * a 3|
            ≤ |u 0 * a 0| + |u 1 * a 1| + |u 2 * a 2| + |u 3 * a 3| := by
              have t1 := abs_sub (u 0 * a 0 - u 1 * a 1 - u 2 * a 2) (u 3 * a 3)
              have t2 := abs_sub (u 0 * a 0 - u 1 * a 1) (u 2 * a 2)
              have t3 := abs_sub (u 0 * a 0) (u 1 * a 1)
              linarith
          _ ≤ |a 0| * ‖u‖ + |a 1| * ‖u‖ + |a 2| * ‖u‖ + |a 3| * ‖u‖ := by linarith
          _ = (|a 0| + |a 1| + |a 2| + |a 3|) * ‖u‖ := by ring))).comp
      (total_momentum_CLM n)
  let ψ : (Fin n → Fin 4 → ℝ) → ℂ :=
    fun p => Complex.exp (-(Complex.I * ((L_tot p : ℝ) : ℂ))) - 1
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (Complex.contDiff_exp.comp
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp L_tot.contDiff)).neg)).sub
      contDiff_const
  have hψ_q : ψ q = -2 := by
    dsimp [ψ, L_tot, total_momentum_CLM, total_momentum_LM]
    change Complex.exp (-(Complex.I * ((minkowskiInner P_tot a : ℝ) : ℂ))) - 1 = -2
    rw [ha_inner]
    have h_neg : -(Complex.I * (Real.pi : ℂ)) = (Real.pi : ℂ) * Complex.I -
        (2 : ℂ) * ↑Real.pi * Complex.I := by ring
    rw [h_neg, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]
    norm_num
  have hψ_q_norm : ‖ψ q‖ = 2 := by rw [hψ_q]; norm_num
  have h_cont_at : ContinuousAt ψ q := hψ_smooth.continuous.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h_cont_at 1 zero_lt_one
  let r_q : ℝ := δ / 2
  have hrq_pos : 0 < r_q := half_pos hδ_pos
  refine ⟨r_q, hrq_pos, fun g hg_supp => ?_⟩
  have hψ_ne : ∀ p ∈ Metric.ball q δ, ψ p ≠ 0 := by
    intro p hp hz
    have h_dist := hδ hp
    rw [hz, dist_zero_left, hψ_q_norm] at h_dist
    linarith
  let h_fn : (Fin n → Fin 4 → ℝ) → ℂ := fun p => (ψ p)⁻¹ * g p
  have hh_supp : HasCompactSupport h_fn := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall q r_q) fun p hp => ?_
    rw [Function.mem_support] at hp
    have hgp : p ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) := by
      refine subset_tsupport _ (Function.mem_support.mpr fun hg0 => hp ?_)
      dsimp [h_fn]
      rw [hg0, mul_zero]
    exact Metric.ball_subset_closedBall (hg_supp hgp)
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h_fn := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp_ts : p ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ)
    · have hp_δ : p ∈ Metric.ball q δ :=
        Metric.ball_subset_ball (by dsimp [r_q]; linarith) (hg_supp hp_ts)
      exact ((hψ_smooth.contDiffAt).inv (hψ_ne p hp_δ)).mul (g.smooth ⊤).contDiffAt
    · have h_compl : (tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ))ᶜ ∈ 𝓝 p :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hp_ts
      have h_ev : h_fn =ᶠ[𝓝 p] fun _ => (0 : ℂ) := by
        filter_upwards [h_compl] with u hu
        have hg0 : g u = 0 := by
          by_contra hne
          exact hu (subset_tsupport _ (Function.mem_support.mpr hne))
        dsimp [h_fn]
        rw [hg0, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq h_ev
  let h : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := hh_supp.toSchwartzMap hh_smooth
  refine ⟨a, h, ?_⟩
  apply minkowskiFourier_injective
  intro p
  have h_sub_f : minkowskiFourier
      (schwartzDiagTranslateN n a (invMinkowskiFourierCLM n h) - invMinkowskiFourierCLM n h) p =
      minkowskiFourier (schwartzDiagTranslateN n a (invMinkowskiFourierCLM n h)) p -
        minkowskiFourier (invMinkowskiFourierCLM n h) p := by
    rw [← minkowskiFourierCLM_apply, map_sub, _root_.sub_apply,
      minkowskiFourierCLM_apply, minkowskiFourierCLM_apply]
  rw [minkowskiFourier_invMinkowskiFourierCLM_all, h_sub_f,
    minkowskiFourier_schwartzDiagTranslateN, minkowskiFourier_invMinkowskiFourierCLM_all]
  change g p = Complex.exp (-(Complex.I * ((L_tot p : ℝ) : ℂ))) * h_fn p - h_fn p
  have h_mul : ψ p * h_fn p = g p := by
    by_cases hp_ts : p ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ)
    · have hp_δ : p ∈ Metric.ball q δ :=
        Metric.ball_subset_ball (by dsimp [r_q]; linarith) (hg_supp hp_ts)
      dsimp [h_fn]
      rw [← mul_assoc, mul_inv_cancel₀ (hψ_ne p hp_δ), one_mul]
    · have hg0 : g p = 0 := by
        by_contra hne
        exact hp_ts (subset_tsupport _ (Function.mem_support.mpr hne))
      dsimp [h_fn]
      rw [hg0, mul_zero, mul_zero]
  calc g p = ψ p * h_fn p := h_mul.symm
    _ = Complex.exp (-(Complex.I * ((L_tot p : ℝ) : ℂ))) * h_fn p - h_fn p := by
        dsimp [ψ]; ring

lemma norm_iteratedFDeriv_exp_scaled_linear_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) {δ Λ : ℝ} (hΛ : 0 ≤ Λ) (p : V) (hp : L p ≤ -δ) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun u : V => Complex.exp ((Λ : ℂ) * ((L u : ℝ) : ℂ))) p‖ ≤
      Real.exp (-δ * Λ) * ((1 + Λ) ^ m *
        ‖iteratedFDeriv ℝ m (fun v : V => Complex.exp ((L v : ℝ) : ℂ)) 0‖) := by
  let E_1 : V → ℂ := fun v => Complex.exp ((L v : ℝ) : ℂ)
  let E_Λ : V → ℂ := fun u => Complex.exp ((Λ : ℂ) * ((L u : ℝ) : ℂ))
  have hE1_sm : ContDiff ℝ (m : ℕ∞) E_1 :=
    (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.comp L.contDiff)).of_le le_top
  have h_shift : (fun v : V => E_Λ (p + v)) =
      fun v : V => (ContinuousLinearMap.mul ℝ ℂ (E_Λ p)) (E_1 (Λ • v)) := by
    ext v
    change Complex.exp ((Λ : ℂ) * ((L (p + v) : ℝ) : ℂ)) =
      E_Λ p * Complex.exp ((L (Λ • v) : ℝ) : ℂ)
    rw [map_add, map_smul, smul_eq_mul]
    have h_add : (Λ : ℂ) * (((L p + L v : ℝ) : ℂ)) =
        (Λ : ℂ) * ((L p : ℝ) : ℂ) + ((Λ * L v : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h_add, Complex.exp_add]
  have h_smul_sm : ContDiff ℝ (m : ℕ∞) (fun v : V => E_1 (Λ • v)) :=
    hE1_sm.comp ((contDiff_const (c := Λ)).smul contDiff_id)
  have h_at0 : iteratedFDeriv ℝ m E_Λ p = iteratedFDeriv ℝ m (fun v => E_Λ (p + v)) 0 := by
    rw [iteratedFDeriv_comp_add_left, add_zero]
  change ‖iteratedFDeriv ℝ m E_Λ p‖ ≤ _
  rw [h_at0, h_shift]
  have h_left := (ContinuousLinearMap.mul ℝ ℂ (E_Λ p)).norm_iteratedFDeriv_comp_left
    (f := fun v : V => E_1 (Λ • v)) (x := (0 : V)) h_smul_sm.contDiffAt le_rfl
  have h_op : ‖ContinuousLinearMap.mul ℝ ℂ (E_Λ p)‖ ≤ ‖E_Λ p‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => (norm_mul (E_Λ p) y).le
  have h_ep : ‖E_Λ p‖ ≤ Real.exp (-δ * Λ) := by
    dsimp [E_Λ]
    have h_re : ((Λ : ℂ) * ((L p : ℝ) : ℂ)).re = Λ * L p := by
      simp [Complex.mul_re]
    rw [Complex.norm_exp, h_re]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h_sc := congrFun (iteratedFDeriv_comp_const_smul Λ hE1_sm) 0
  simp only [smul_zero] at h_sc
  rw [h_sc, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hΛ] at h_left
  have h_pow : Λ ^ m ≤ (1 + Λ) ^ m := pow_le_pow_left₀ hΛ (by linarith) m
  have h_op_ep : ‖ContinuousLinearMap.mul ℝ ℂ (E_Λ p)‖ ≤ Real.exp (-δ * Λ) := h_op.trans h_ep
  calc ‖iteratedFDeriv ℝ m (fun v => (ContinuousLinearMap.mul ℝ ℂ (E_Λ p)) (E_1 (Λ • v))) 0‖
      ≤ ‖ContinuousLinearMap.mul ℝ ℂ (E_Λ p)‖ *
          (Λ ^ m * ‖iteratedFDeriv ℝ m E_1 0‖) := h_left
    _ ≤ Real.exp (-δ * Λ) * ((1 + Λ) ^ m * ‖iteratedFDeriv ℝ m E_1 0‖) :=
        mul_le_mul h_op_ep
          (mul_le_mul_of_nonneg_right h_pow (norm_nonneg _))
          (by positivity) (Real.exp_nonneg _)

private lemma forward_light_cone_add_mem {u v : Fin 4 → ℝ}
    (hu : u ∈ forward_light_cone) (hv : v ∈ forward_light_cone) :
    u + v ∈ forward_light_cone := by
  have h2u := forward_light_cone_smul 2 two_pos u hu
  have h2v := forward_light_cone_smul 2 two_pos v hv
  have h_mid := forward_light_cone_convex h2u h2v
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have h_eq : (1 / 2 : ℝ) • (2 : ℝ) • u + (1 / 2 : ℝ) • (2 : ℝ) • v = u + v := by
    ext μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rwa [h_eq] at h_mid

noncomputable def schwartzPolySeminorm (n M : ℕ) :
    Seminorm ℝ (SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :=
  let P := (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower
  Real.toNNReal (schwartzPolyWeightConst n M) • ((2 : NNReal) • SchwartzMap.seminorm ℝ 0 0 +
    SchwartzMap.seminorm ℝ P 0 +
    SchwartzMap.seminorm ℝ (M + P) 0)

lemma schwartzPolySeminorm_apply (n M : ℕ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    schwartzPolySeminorm n M g = schwartzPolyIntegralBound n M g := by
  simp only [schwartzPolySeminorm, schwartzPolyIntegralBound, _root_.smul_apply,
    _root_.add_apply, NNReal.smul_def, Real.coe_toNNReal _ (schwartzPolyWeightConst_nonneg n M),
    NNReal.coe_ofNat, smul_eq_mul]

private lemma hasDerivAt_vladimirov_cone_ray_eq_zero {n M N_H : ℕ}
    {H : (Fin n → Fin 4 → ℂ) → ℂ} (h_ana : AnalyticOn ℂ H (forward_tube_n n))
    {C_H : ℝ} (hCH : 0 ≤ C_H)
    (h_bd : ∀ z ∈ forward_tube_n n,
      ‖H z‖ ≤ C_H * (1 + ‖z‖) ^ M * (tubeGapFactor n z) ^ N_H)
    {R : ℝ} (hR_pos : 0 < R) (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (y₀ d : Fin n → Fin 4 → ℝ) (s : ℝ)
    (hys : zImPoint n 0 (y₀ + s • d) ∈ forward_tube_n n) :
    HasDerivAt
      (fun τ : ℝ => ∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x (y₀ + τ • d)) *
        (((invMinkowskiFourierCLM n).comp (SchwartzMap.smulLeftCLM ℂ g))
          (vladimirov_psi_schwartz n R hR_pos (zImPoint n 0 (τ • (-d))))) x)
      0 s := by
  let neg_d_c : Fin n → Fin 4 → ℂ := fun k μ => ((-d k μ : ℝ) : ℂ)
  let z_ray : ℝ → Fin n → Fin 4 → ℂ := fun τ => zImPoint n 0 (τ • (-d))
  let ψ_ray : ℝ → SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
    fun τ => vladimirov_psi_schwartz n R hR_pos (z_ray τ)
  let Φ_mul : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
    (invMinkowskiFourierCLM n).comp (SchwartzMap.smulLeftCLM ℂ g)
  let F_ode : ℝ → ℂ := fun τ =>
    ∫ x : Fin n → Fin 4 → ℝ, H (zImPoint n x (y₀ + τ • d)) * (Φ_mul (ψ_ray τ)) x
  change HasDerivAt F_ode 0 s
  obtain ⟨ρ, B_gap, hρ_pos, hB_nn, h_ball⟩ := exists_uniform_ball_in_forward_tube hys
  let d_c : Fin n → Fin 4 → ℂ := fun i μ => (d i μ : ℂ)
  let R₀ : ℝ := ρ / 4
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  let δ_s : ℝ := min 1 (R₀ / (‖d‖ + 1))
  have hδs_pos : 0 < δ_s := lt_min zero_lt_one (div_pos hR₀_pos (by positivity))
  let ys : Fin n → Fin 4 → ℝ := y₀ + s • d
  let S_ys : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
    zImPointIntegralCLM h_ana hCH h_bd hys
  let T_ys : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ := S_ys.comp Φ_mul
  have h1_deriv := hasDerivAt_zImPoint_schwartz h_ana hCH h_bd y₀ d
    (Φ_mul (ψ_ray s)) hys
  have hz_ray_deriv : HasDerivAt z_ray (Complex.I • neg_d_c) s := by
    rw [hasDerivAt_pi]
    intro i
    rw [hasDerivAt_pi]
    intro μ
    have hr : HasDerivAt (fun τ : ℝ => τ * (-d i μ)) (-d i μ) s := by
      simpa using (hasDerivAt_id s).mul_const (-d i μ)
    have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr).const_mul Complex.I
    simpa [z_ray, zImPoint, neg_d_c] using hc
  have h2_fderiv := (vladimirov_hasFDerivAt_schwartz_family n R hR_pos (z_ray s)
    T_ys).restrictScalars ℝ
  have h2_deriv : HasDerivAt (fun τ : ℝ => T_ys (ψ_ray τ))
      (T_ys (vladimirov_deriv_psi_schwartz n R hR_pos (z_ray s) (Complex.I • neg_d_c))) s :=
    h2_fderiv.comp_hasDerivAt s hz_ray_deriv
  have h_cancel : Complex.I * S_ys (schwartzDirDerivCLM n (-d) (Φ_mul (ψ_ray s))) +
      T_ys (vladimirov_deriv_psi_schwartz n R hR_pos (z_ray s) (Complex.I • neg_d_c)) = 0 := by
    have h_arg_eq : Complex.I • schwartzDirDerivCLM n (-d) (Φ_mul (ψ_ray s)) +
        Φ_mul (vladimirov_deriv_psi_schwartz n R hR_pos (z_ray s) (Complex.I • neg_d_c)) =
        0 := by
      apply minkowskiFourier_injective
      intro p
      have h0_f : minkowskiFourier (0 : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) p = 0 := by
        rw [← minkowskiFourierCLM_apply, map_zero, _root_.zero_apply]
      rw [h0_f, ← minkowskiFourierCLM_apply, map_add, map_smul,
        _root_.add_apply, _root_.smul_apply,
        minkowskiFourierCLM_apply, minkowskiFourierCLM_apply,
        minkowskiFourier_schwartzDirDerivCLM]
      dsimp [Φ_mul]
      rw [minkowskiFourier_invMinkowskiFourierCLM_all,
        minkowskiFourier_invMinkowskiFourierCLM_all,
        SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth]
      simp only [smul_eq_mul]
      change Complex.I * ((Complex.I * ((∑ k : Fin n, minkowskiInner (p k) (-d k) : ℝ) : ℂ)) *
          (g p * vladimirov_psi n R hR_pos (z_ray s) p)) +
        g p * ((vladimirov_phase_CLM n (Complex.I • neg_d_c) p) *
          vladimirov_psi n R hR_pos (z_ray s) p) = 0
      have h_neg_sum : (∑ k : Fin n, minkowskiInner (p k) (-d k)) =
          -(∑ k : Fin n, minkowskiInner (p k) (d k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [minkowskiInner_explicit]
        ring
      have h_ph : vladimirov_phase_CLM n (Complex.I • neg_d_c) p =
          -((∑ k : Fin n, minkowskiInner (p k) (d k) : ℝ) : ℂ) := by
        change -Complex.I * (∑ k : Fin n,
            minkowskiInnerC (fun μ => (p k μ : ℂ)) ((Complex.I • neg_d_c) k)) =
          -((∑ k : Fin n, minkowskiInner (p k) (d k) : ℝ) : ℂ)
        have h_in : ∀ k : Fin n,
            minkowskiInnerC (fun μ => (p k μ : ℂ)) ((Complex.I • neg_d_c) k) =
            -(Complex.I * ((minkowskiInner (p k) (d k) : ℝ) : ℂ)) := by
          intro k
          dsimp [minkowskiInnerC, neg_d_c]
          rw [minkowskiInner_explicit]
          push_cast
          ring
        simp_rw [h_in]
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        have hI : -Complex.I * -(Complex.I *
            ∑ x : Fin n, ((minkowskiInner (p x) (d x) : ℝ) : ℂ)) =
            (Complex.I * Complex.I) *
              ∑ x : Fin n, ((minkowskiInner (p x) (d x) : ℝ) : ℂ) := by ring
        rw [hI, Complex.I_mul_I]
        push_cast
        ring
      rw [h_neg_sum, h_ph]
      have hI2 : Complex.I * (Complex.I *
          ((-((∑ k : Fin n, minkowskiInner (p k) (d k) : ℝ)) : ℝ) : ℂ)) =
          ((∑ k : Fin n, minkowskiInner (p k) (d k) : ℝ) : ℂ) := by
        push_cast
        calc Complex.I * (Complex.I * -∑ k : Fin n, (minkowskiInner (p k) (d k) : ℂ))
            = -(Complex.I * Complex.I) * ∑ k : Fin n, (minkowskiInner (p k) (d k) : ℂ) := by
              ring
          _ = ∑ k : Fin n, (minkowskiInner (p k) (d k) : ℂ) := by
              rw [Complex.I_mul_I]; ring
      have h_reassoc : Complex.I * ((Complex.I *
          ((-((∑ k : Fin n, minkowskiInner (p k) (d k) : ℝ)) : ℝ) : ℂ)) *
          (g p * vladimirov_psi n R hR_pos (z_ray s) p)) =
          (Complex.I * (Complex.I *
            ((-((∑ k : Fin n, minkowskiInner (p k) (d k) : ℝ)) : ℝ) : ℂ))) *
            (g p * vladimirov_psi n R hR_pos (z_ray s) p) := by ring
      rw [h_reassoc, hI2]
      ring
    have hS := congrArg S_ys h_arg_eq
    rw [map_add, map_smul, map_zero, smul_eq_mul] at hS
    exact hS
  have h_sum_deriv : HasDerivAt
      (fun τ : ℝ => (∫ x, H (zImPoint n x (y₀ + τ • d)) * (Φ_mul (ψ_ray s)) x) +
        (T_ys (ψ_ray τ) - T_ys (ψ_ray s))) 0 s := by
    have h_add := h1_deriv.add (h2_deriv.sub_const (T_ys (ψ_ray s)))
    change HasDerivAt _
      (Complex.I * S_ys (schwartzDirDerivCLM n (-d) (Φ_mul (ψ_ray s))) +
        T_ys (vladimirov_deriv_psi_schwartz n R hR_pos (z_ray s) (Complex.I • neg_d_c))) s
      at h_add
    rwa [h_cancel] at h_add
  rw [hasDerivAt_iff_isLittleO] at h_sum_deriv ⊢
  simp only [smul_zero, sub_zero] at h_sum_deriv ⊢
  let cross : ℝ → ℂ := fun τ =>
    ∫ x : Fin n → Fin 4 → ℝ,
      (H (zImPoint n x (y₀ + τ • d)) - H (zImPoint n x ys)) *
        (Φ_mul (ψ_ray τ - ψ_ray s)) x
  have h_decomp : (fun τ : ℝ => F_ode τ - F_ode s) =ᶠ[𝓝 s]
      fun τ : ℝ =>
        ((∫ x, H (zImPoint n x (y₀ + τ • d)) * (Φ_mul (ψ_ray s)) x) +
          (T_ys (ψ_ray τ) - T_ys (ψ_ray s)) -
          ((∫ x, H (zImPoint n x ys) * (Φ_mul (ψ_ray s)) x) +
            (T_ys (ψ_ray s) - T_ys (ψ_ray s)))) + cross τ := by
    have h_nhds : Set.Ioo (s - δ_s) (s + δ_s) ∈ 𝓝 s :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [h_nhds] with τ hτ
    have hτ_lt : |τ - s| < δ_s := abs_sub_lt_iff.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hτ_mem : zImPoint n 0 (y₀ + τ • d) ∈ forward_tube_n n := by
      refine (h_ball 0 ?_).1
      rw [Metric.mem_ball, dist_eq_norm]
      have h_sub_z : ‖zImPoint n 0 (y₀ + τ • d) - zImPoint n 0 ys‖ ≤ |τ - s| * ‖d‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_
        simp only [Pi.sub_apply]
        have h_eq : zImPoint n 0 (y₀ + τ • d) i μ - zImPoint n 0 ys i μ =
            Complex.I * (((τ - s) * d i μ : ℝ) : ℂ) := by
          dsimp [zImPoint, ys]
          push_cast
          ring
        rw [h_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (d i μ)]
        exact mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm (d i) μ).trans (norm_le_pi_norm d i)) (abs_nonneg _)
      have hδ_le : δ_s ≤ R₀ / (‖d‖ + 1) := min_le_right _ _
      have h1 : |τ - s| * ‖d‖ < R₀ := by
        calc |τ - s| * ‖d‖ ≤ |τ - s| * (‖d‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < (R₀ / (‖d‖ + 1)) * (‖d‖ + 1) :=
              mul_lt_mul_of_pos_right (hτ_lt.trans_le hδ_le) (by positivity)
          _ = R₀ := div_mul_cancel₀ R₀ (by positivity)
      dsimp [R₀] at h1
      linarith
    let S_τ := zImPointIntegralCLM h_ana hCH h_bd hτ_mem
    have hFτ : F_ode τ = S_τ (Φ_mul (ψ_ray τ)) := rfl
    have hFs : F_ode s = S_ys (Φ_mul (ψ_ray s)) := rfl
    have h1_τ : (∫ x, H (zImPoint n x (y₀ + τ • d)) * (Φ_mul (ψ_ray s)) x) =
        S_τ (Φ_mul (ψ_ray s)) := rfl
    have h1_s : (∫ x, H (zImPoint n x ys) * (Φ_mul (ψ_ray s)) x) =
        S_ys (Φ_mul (ψ_ray s)) := rfl
    have h_cross_eq : cross τ =
        S_τ (Φ_mul (ψ_ray τ - ψ_ray s)) - S_ys (Φ_mul (ψ_ray τ - ψ_ray s)) := by
      dsimp [cross, S_τ, S_ys]
      have hi1 := integrable_zImPoint_mul_schwartz h_ana hCH h_bd hτ_mem
        (Φ_mul (ψ_ray τ - ψ_ray s))
      have hi2 := integrable_zImPoint_mul_schwartz h_ana hCH h_bd hys
        (Φ_mul (ψ_ray τ - ψ_ray s))
      have h_sub_pt : (fun x =>
          (H (zImPoint n x (y₀ + τ • d)) - H (zImPoint n x ys)) *
            (Φ_mul (ψ_ray τ - ψ_ray s)) x) =
          fun x => H (zImPoint n x (y₀ + τ • d)) * (Φ_mul (ψ_ray τ - ψ_ray s)) x -
            H (zImPoint n x ys) * (Φ_mul (ψ_ray τ - ψ_ray s)) x := by
        ext x
        exact sub_mul _ _ _
      rw [h_sub_pt, MeasureTheory.integral_sub hi1 hi2]
    rw [hFτ, hFs, h1_τ, h1_s, h_cross_eq]
    dsimp [T_ys]
    rw [map_sub, map_sub, map_sub]
    ring
  suffices h_cross_o : cross =o[𝓝 s] fun τ : ℝ => τ - s by
    exact (h_sum_deriv.add h_cross_o).congr' h_decomp.symm EventuallyEq.rfl
  let B_H : ℝ := C_H * B_gap ^ N_H
  have hBH_nn : 0 ≤ B_H := mul_nonneg hCH (pow_nonneg hB_nn N_H)
  let K_der : ℝ := ((‖d_c‖ + 1) / R₀) * B_H * (1 + ‖ys‖ + 2 * R₀) ^ M
  let p_poly : Seminorm ℝ (SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :=
    (schwartzPolySeminorm n M).comp (Φ_mul.restrictScalars ℝ).toLinearMap
  have hp_poly_fn : (p_poly : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ → ℝ) =
      fun u => schwartzPolyIntegralBound n M (Φ_mul u) :=
    funext fun u => schwartzPolySeminorm_apply n M (Φ_mul u)
  have hp_cont : Continuous p_poly := by
    rw [hp_poly_fn]
    exact (continuous_schwartzPolyIntegralBound n M).comp Φ_mul.continuous
  obtain ⟨s_sem, C_sem, hC_sem_ne, hp_le⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (Fin n → Fin 4 → ℝ) ℂ) p_poly hp_cont
  obtain ⟨C_q, hCq_nn, hCq_ev⟩ :=
    schwartz_finset_seminorm_quadratic n R hR_pos (z_ray s) s_sem
  let C_d : ℝ := (s_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
    (vladimirov_deriv_psi_schwartz n R hR_pos (z_ray s) (Complex.I • neg_d_c))
  have hz_ray_cont : Continuous z_ray :=
    continuous_pi fun i => continuous_pi fun μ =>
      continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  have h_ev_q := hz_ray_cont.tendsto s |>.eventually hCq_ev
  have h_nhds : Set.Ioo (s - δ_s) (s + δ_s) ∈ 𝓝 s :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have h_tend_coef : Tendsto
      (fun τ : ℝ => K_der * (C_sem : ℝ) * (C_q * ‖neg_d_c‖ ^ 2 + C_d) * |τ - s|)
      (𝓝 s) (𝓝 0) := by
    have h_tend_abs : Tendsto (fun τ : ℝ => |τ - s|) (𝓝 s) (𝓝 0) := by
      have h_cont : Continuous (fun τ : ℝ => |τ - s|) :=
        continuous_abs.comp (continuous_id.sub continuous_const)
      simpa [sub_self] using h_cont.tendsto s
    simpa using h_tend_abs.const_mul (K_der * (C_sem : ℝ) * (C_q * ‖neg_d_c‖ ^ 2 + C_d))
  refine Asymptotics.isLittleO_iff.mpr fun c_eps hc_eps => ?_
  filter_upwards [h_nhds, h_ev_q, h_tend_coef.eventually (Iio_mem_nhds hc_eps)]
    with τ hτ hq_τ h_coef_lt
  have hτ_lt : |τ - s| < δ_s := abs_sub_lt_iff.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hτ_le1 : |τ - s| ≤ 1 := (hτ_lt.trans_le (min_le_left _ _)).le
  have h_zray_diff : z_ray τ - z_ray s = ((τ - s : ℝ) : ℂ) • (Complex.I • neg_d_c) := by
    ext i μ
    dsimp [z_ray, zImPoint, neg_d_c]
    push_cast
    ring
  have h_zray_norm : ‖z_ray τ - z_ray s‖ ≤ |τ - s| * ‖neg_d_c‖ := by
    rw [h_zray_diff, norm_smul, norm_smul, Complex.norm_real, Complex.norm_I, one_mul,
      Real.norm_eq_abs]
  have h_psi_lin : (s_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
      (ψ_ray τ - ψ_ray s) ≤ (C_q * ‖neg_d_c‖ ^ 2 + C_d) * |τ - s| := by
    let rem := ψ_ray τ - ψ_ray s -
      vladimirov_deriv_psi_schwartz n R hR_pos (z_ray s) (z_ray τ - z_ray s)
    have h_split : ψ_ray τ - ψ_ray s = rem +
        (τ - s) •
          vladimirov_deriv_psi_schwartz n R hR_pos (z_ray s) (Complex.I • neg_d_c) := by
      dsimp [rem]
      rw [h_zray_diff, vladimirov_deriv_psi_smul]
      exact (sub_add_cancel _ _).symm
    rw [h_split]
    refine (map_add_le_add _ _ _).trans ?_
    have h_rem_le : (s_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) rem ≤
        C_q * ‖neg_d_c‖ ^ 2 * |τ - s| := by
      have h_sq_le : |τ - s| ^ 2 ≤ |τ - s| := by nlinarith [abs_nonneg (τ - s), hτ_le1]
      calc (s_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)) rem
          ≤ C_q * ‖z_ray τ - z_ray s‖ ^ 2 := hq_τ
        _ ≤ C_q * (|τ - s| * ‖neg_d_c‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) h_zray_norm 2) hCq_nn
        _ = C_q * ‖neg_d_c‖ ^ 2 * |τ - s| ^ 2 := by ring
        _ ≤ C_q * ‖neg_d_c‖ ^ 2 * |τ - s| :=
            mul_le_mul_of_nonneg_left h_sq_le (by positivity)
    have h_der_le : (s_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
        ((τ - s) •
          vladimirov_deriv_psi_schwartz n R hR_pos (z_ray s) (Complex.I • neg_d_c)) =
        |τ - s| * C_d := by
      rw [map_smul_eq_mul, Real.norm_eq_abs]
    linarith
  have h_mvt_H : ∀ x : Fin n → Fin 4 → ℝ,
      ‖H (zImPoint n x (y₀ + τ • d)) - H (zImPoint n x ys)‖ ≤
        K_der * |τ - s| * (1 + ‖x‖) ^ M := by
    intro x
    let a_l : ℝ := min s τ
    let b_r : ℝ := max s τ
    have h_diff_seg : ∀ r ∈ Set.Icc a_l b_r,
        HasDerivWithinAt (fun u : ℝ => H (zImPoint n x (y₀ + u • d)))
          (Complex.I * fderiv ℂ H (zImPoint n x (y₀ + r • d)) d_c)
          (Set.Icc a_l b_r) r ∧
        ‖Complex.I * fderiv ℂ H (zImPoint n x (y₀ + r • d)) d_c‖ ≤
          K_der * (1 + ‖x‖) ^ M := by
      intro r hr
      have hr_lt : |r - s| < δ_s := by
        have h1 : a_l ≤ r := hr.1
        have h2 : r ≤ b_r := hr.2
        rcases le_total s τ with hst | hts
        · simp [a_l, b_r, hst] at h1 h2
          rw [abs_of_nonneg (by linarith)]
          rw [abs_of_nonneg (by linarith)] at hτ_lt
          linarith
        · simp [a_l, b_r, hts] at h1 h2
          rw [abs_of_nonpos (by linarith)]
          rw [abs_of_nonpos (by linarith)] at hτ_lt
          linarith
      have hz_lt : ‖zImPoint n x (y₀ + r • d) - zImPoint n x ys‖ < R₀ := by
        have h_sub_z : ‖zImPoint n x (y₀ + r • d) - zImPoint n x ys‖ ≤ |r - s| * ‖d‖ := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_
          simp only [Pi.sub_apply]
          have h_eq : zImPoint n x (y₀ + r • d) i μ - zImPoint n x ys i μ =
              Complex.I * (((r - s) * d i μ : ℝ) : ℂ) := by
            dsimp [zImPoint, ys]
            push_cast
            ring
          rw [h_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (d i μ)]
          exact mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm (d i) μ).trans (norm_le_pi_norm d i)) (abs_nonneg _)
        have hδ_le : δ_s ≤ R₀ / (‖d‖ + 1) := min_le_right _ _
        calc ‖zImPoint n x (y₀ + r • d) - zImPoint n x ys‖
            ≤ |r - s| * (‖d‖ + 1) :=
              h_sub_z.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
          _ < (R₀ / (‖d‖ + 1)) * (‖d‖ + 1) :=
              mul_lt_mul_of_pos_right (hr_lt.trans_le hδ_le) (by positivity)
          _ = R₀ := div_mul_cancel₀ R₀ (by positivity)
      have h_sub2 : Metric.ball (zImPoint n x (y₀ + r • d)) (2 * R₀) ⊆ forward_tube_n n := by
        intro u hu
        rw [Metric.mem_ball, dist_eq_norm] at hu
        refine (h_ball x ?_).1
        rw [Metric.mem_ball, dist_eq_norm]
        have h_tri : ‖u - zImPoint n x ys‖ ≤
            ‖u - zImPoint n x (y₀ + r • d)‖ +
              ‖zImPoint n x (y₀ + r • d) - zImPoint n x ys‖ := by
          simpa using norm_add_le (u - zImPoint n x (y₀ + r • d))
            (zImPoint n x (y₀ + r • d) - zImPoint n x ys)
        dsimp [R₀] at hu hz_lt
        linarith
      have h_bd2 : ∀ u ∈ Metric.ball (zImPoint n x (y₀ + r • d)) (2 * R₀),
          ‖H u‖ ≤ B_H * (1 + ‖u‖) ^ M := by
        intro u hu
        rw [Metric.mem_ball, dist_eq_norm] at hu
        have hu_ρ : u ∈ Metric.ball (zImPoint n x ys) ρ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have h_tri : ‖u - zImPoint n x ys‖ ≤
              ‖u - zImPoint n x (y₀ + r • d)‖ +
                ‖zImPoint n x (y₀ + r • d) - zImPoint n x ys‖ := by
            simpa using norm_add_le (u - zImPoint n x (y₀ + r • d))
              (zImPoint n x (y₀ + r • d) - zImPoint n x ys)
          dsimp [R₀] at hu hz_lt
          linarith
        obtain ⟨hu_mem, hu_gap⟩ := h_ball x hu_ρ
        calc ‖H u‖ ≤ C_H * (1 + ‖u‖) ^ M * (tubeGapFactor n u) ^ N_H := h_bd u hu_mem
          _ ≤ C_H * (1 + ‖u‖) ^ M * B_gap ^ N_H := by
              gcongr
              exact tubeGapFactor_nonneg hu_mem
          _ = B_H * (1 + ‖u‖) ^ M := by dsimp [B_H]; ring
      have hz_mem : zImPoint n x (y₀ + r • d) ∈ forward_tube_n n :=
        h_sub2 (Metric.mem_ball_self (by positivity))
      have hdf : HasFDerivAt H (fderiv ℂ H (zImPoint n x (y₀ + r • d)))
          (zImPoint n x (y₀ + r • d)) :=
        (h_ana.differentiableOn.differentiableAt
          ((forward_tube_n_isOpen n).mem_nhds hz_mem)).hasFDerivAt
      have hd_line : HasDerivAt (fun u : ℝ => zImPoint n x (y₀ + u • d))
          (Complex.I • d_c) r := by
        rw [hasDerivAt_pi]
        intro i
        rw [hasDerivAt_pi]
        intro μ
        have h_r : HasDerivAt (fun u : ℝ => y₀ i μ + u * d i μ) (d i μ) r := by
          simpa using ((hasDerivAt_id r).mul_const (d i μ)).const_add (y₀ i μ)
        have h_c := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r h_r).const_mul
          Complex.I).const_add (x i μ : ℂ)
        simpa [zImPoint, d_c] using h_c
      have hd_H : HasDerivAt (fun u : ℝ => H (zImPoint n x (y₀ + u • d)))
          (Complex.I * fderiv ℂ H (zImPoint n x (y₀ + r • d)) d_c) r := by
        have hc := (hdf.restrictScalars ℝ).comp_hasDerivAt r hd_line
        rwa [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul] at hc
      refine ⟨hd_H.hasDerivWithinAt, ?_⟩
      rw [norm_mul, Complex.norm_I, one_mul]
      have h_est := norm_fderiv_tube_dir_le_of_ball_bound h_ana hR₀_pos hBH_nn
        h_sub2 h_bd2 d_c
      have hz_norm : ‖zImPoint n x (y₀ + r • d)‖ ≤ ‖x‖ + ‖ys‖ + R₀ := by
        have h1 : ‖zImPoint n x (y₀ + r • d)‖ ≤
            ‖zImPoint n x (y₀ + r • d) - zImPoint n x ys‖ + ‖zImPoint n x ys‖ := by
          simpa using norm_add_le (zImPoint n x (y₀ + r • d) - zImPoint n x ys)
            (zImPoint n x ys)
        linarith [norm_zImPoint_le n x ys]
      have h_prod : 1 + ‖zImPoint n x (y₀ + r • d)‖ + R₀ ≤
          (1 + ‖ys‖ + 2 * R₀) * (1 + ‖x‖) := by
        have hx0 : 0 ≤ (‖ys‖ + 2 * R₀) * ‖x‖ := by positivity
        linarith
      have h_pow : (1 + ‖zImPoint n x (y₀ + r • d)‖ + R₀) ^ M ≤
          (1 + ‖ys‖ + 2 * R₀) ^ M * (1 + ‖x‖) ^ M :=
        (pow_le_pow_left₀ (by positivity) h_prod M).trans_eq (mul_pow _ _ M)
      calc ‖fderiv ℂ H (zImPoint n x (y₀ + r • d)) d_c‖
          ≤ ((‖d_c‖ + 1) / R₀) * B_H *
              (1 + ‖zImPoint n x (y₀ + r • d)‖ + R₀) ^ M := h_est
        _ ≤ ((‖d_c‖ + 1) / R₀) * B_H *
              ((1 + ‖ys‖ + 2 * R₀) ^ M * (1 + ‖x‖) ^ M) :=
            mul_le_mul_of_nonneg_left h_pow (by positivity)
        _ = K_der * (1 + ‖x‖) ^ M := by dsimp [K_der]; ring
    have h_mvt := (convex_Icc a_l b_r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (h_diff_seg r hr).1)
      (fun r hr => (h_diff_seg r hr).2)
      ⟨min_le_left s τ, le_max_left s τ⟩
      ⟨min_le_right s τ, le_max_right s τ⟩
    have hb_sub : ‖τ - s‖ = |τ - s| := Real.norm_eq_abs _
    rw [hb_sub] at h_mvt
    calc ‖H (zImPoint n x (y₀ + τ • d)) - H (zImPoint n x ys)‖
        ≤ K_der * (1 + ‖x‖) ^ M * |τ - s| := h_mvt
      _ = K_der * |τ - s| * (1 + ‖x‖) ^ M := by ring
  have h_poly_le : schwartzPolyIntegralBound n M (Φ_mul (ψ_ray τ - ψ_ray s)) ≤
      (C_sem : ℝ) * (C_q * ‖neg_d_c‖ ^ 2 + C_d) * |τ - s| := by
    have h1 : schwartzPolyIntegralBound n M (Φ_mul (ψ_ray τ - ψ_ray s)) =
        p_poly (ψ_ray τ - ψ_ray s) :=
      (schwartzPolySeminorm_apply n M (Φ_mul (ψ_ray τ - ψ_ray s))).symm
    rw [h1]
    calc p_poly (ψ_ray τ - ψ_ray s)
        ≤ (C_sem • (s_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ)))
            (ψ_ray τ - ψ_ray s) := hp_le (ψ_ray τ - ψ_ray s)
      _ = (C_sem : ℝ) *
            (s_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
              (ψ_ray τ - ψ_ray s) := rfl
      _ ≤ (C_sem : ℝ) * ((C_q * ‖neg_d_c‖ ^ 2 + C_d) * |τ - s|) :=
          mul_le_mul_of_nonneg_left h_psi_lin C_sem.coe_nonneg
      _ = (C_sem : ℝ) * (C_q * ‖neg_d_c‖ ^ 2 + C_d) * |τ - s| := by ring
  have hK_nn : 0 ≤ K_der := by dsimp [K_der]; positivity
  calc ‖cross τ‖
      ≤ ∫ x : Fin n → Fin 4 → ℝ,
          ‖(H (zImPoint n x (y₀ + τ • d)) - H (zImPoint n x ys)) *
            (Φ_mul (ψ_ray τ - ψ_ray s)) x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : Fin n → Fin 4 → ℝ,
          (K_der * |τ - s|) * ((1 + ‖x‖) ^ M * ‖(Φ_mul (ψ_ray τ - ψ_ray s)) x‖) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_one_add_norm_pow_mul_schwartz n M
            (Φ_mul (ψ_ray τ - ψ_ray s))).const_mul (K_der * |τ - s|))
          (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [norm_mul]
        calc ‖H (zImPoint n x (y₀ + τ • d)) - H (zImPoint n x ys)‖ *
              ‖(Φ_mul (ψ_ray τ - ψ_ray s)) x‖
            ≤ (K_der * |τ - s| * (1 + ‖x‖) ^ M) * ‖(Φ_mul (ψ_ray τ - ψ_ray s)) x‖ :=
              mul_le_mul_of_nonneg_right (h_mvt_H x) (norm_nonneg _)
          _ = (K_der * |τ - s|) * ((1 + ‖x‖) ^ M * ‖(Φ_mul (ψ_ray τ - ψ_ray s)) x‖) := by
              ring
    _ = (K_der * |τ - s|) *
          ∫ x : Fin n → Fin 4 → ℝ, (1 + ‖x‖) ^ M * ‖(Φ_mul (ψ_ray τ - ψ_ray s)) x‖ :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (K_der * |τ - s|) * schwartzPolyIntegralBound n M (Φ_mul (ψ_ray τ - ψ_ray s)) :=
        mul_le_mul_of_nonneg_left
          (integral_one_add_norm_pow_mul_schwartz_le n M (Φ_mul (ψ_ray τ - ψ_ray s)))
          (mul_nonneg hK_nn (abs_nonneg _))
    _ ≤ (K_der * |τ - s|) * ((C_sem : ℝ) * (C_q * ‖neg_d_c‖ ^ 2 + C_d) * |τ - s|) :=
        mul_le_mul_of_nonneg_left h_poly_le (mul_nonneg hK_nn (abs_nonneg _))
    _ = (K_der * (C_sem : ℝ) * (C_q * ‖neg_d_c‖ ^ 2 + C_d) * |τ - s|) * ‖τ - s‖ := by
        rw [Real.norm_eq_abs]; ring
    _ ≤ c_eps * ‖τ - s‖ :=
        mul_le_mul_of_nonneg_right h_coef_lt.le (norm_nonneg _)

lemma vladimirovFromTubeVal_invFourier_eq_zero_of_ball_cone {κ : Type*}
    {H : ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H)
    (n : ℕ) (α : Fin n → κ) {q : Fin n → Fin 4 → ℝ} (hq_sum : ∑ i : Fin n, q i = 0)
    (m : Fin n) (hq_cone : partial_sum_p n q m ∉ closure forward_light_cone) :
    ∃ r_q : ℝ, 0 < r_q ∧ ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Metric.ball q r_q →
      vladimirovFromTubeVal h_ana h_growth n α (invMinkowskiFourierCLM n g) = 0 := by
  have hm_lt : m.val + 1 < n := by
    by_contra h_ge
    push Not at h_ge
    have h_all : Finset.univ.filter (fun i : Fin n => i ≤ m) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hi_lt := i.isLt
      exact Fin.le_iff_val_le_val.mpr (by omega)
    have h_eq0 : partial_sum_p n q m = 0 := by
      dsimp [partial_sum_p]
      rw [h_all, hq_sum]
    apply hq_cone
    rw [h_eq0, closure_forward_light_cone_eq]
    exact ⟨le_rfl, by simp [minkowskiInner_explicit]⟩
  obtain ⟨w, hw_cone, hw_neg⟩ := exists_cone_sep_of_notMem_closure hq_cone
  let L_w : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun u : Fin 4 → ℝ => minkowskiInner u w
        map_add' := fun u v => by simp [minkowskiInner_explicit]; ring
        map_smul' := fun r u => by simp [minkowskiInner_explicit]; ring }
      (∑ μ : Fin 4, |w μ|)
      (fun u => by
        change ‖minkowskiInner u w‖ ≤ (∑ μ : Fin 4, |w μ|) * ‖u‖
        rw [minkowskiInner_explicit, Real.norm_eq_abs]
        have h0 := norm_le_pi_norm u 0
        have h1 := norm_le_pi_norm u 1
        have h2 := norm_le_pi_norm u 2
        have h3 := norm_le_pi_norm u 3
        rw [Fin.sum_univ_four]
        have hw0 : |u 0 * w 0| ≤ ‖u‖ * |w 0| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
        have hw1 : |u 1 * w 1| ≤ ‖u‖ * |w 1| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        have hw2 : |u 2 * w 2| ≤ ‖u‖ * |w 2| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        have hw3 : |u 3 * w 3| ≤ ‖u‖ * |w 3| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        calc |u 0 * w 0 - u 1 * w 1 - u 2 * w 2 - u 3 * w 3|
            ≤ |u 0 * w 0| + |u 1 * w 1| + |u 2 * w 2| + |u 3 * w 3| := by
              have t1' := abs_sub (u 0 * w 0 - u 1 * w 1 - u 2 * w 2) (u 3 * w 3)
              have t2 := abs_sub (u 0 * w 0 - u 1 * w 1) (u 2 * w 2)
              have t3 := abs_sub (u 0 * w 0) (u 1 * w 1)
              linarith
          _ ≤ |w 0| * ‖u‖ + |w 1| * ‖u‖ + |w 2| * ‖u‖ + |w 3| * ‖u‖ := by linarith
          _ = (|w 0| + |w 1| + |w 2| + |w 3|) * ‖u‖ := by ring)
  let L_clm : (Fin n → Fin 4 → ℝ) →L[ℝ] ℝ := L_w.comp (partial_sum_p_CLM n m)
  have hLq : L_clm q = minkowskiInner (partial_sum_p n q m) w := rfl
  let δ : ℝ := -(L_clm q) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨r_q, hrq_pos, hrq⟩ := Metric.continuousAt_iff.mp L_clm.continuous.continuousAt δ hδ_pos
  refine ⟨r_q, hrq_pos, fun g hg_supp => ?_⟩
  have hL_ball : ∀ p ∈ Metric.ball q r_q, L_clm p ≤ -δ := by
    intro p hp
    have hd := hrq hp
    rw [Real.dist_eq] at hd
    have h1 := (abs_lt.mp hd).2
    dsimp [δ] at h1 ⊢
    linarith
  obtain ⟨C_H, M, N_H, hCH, h_bd⟩ := h_growth n α
  have h_lim := tendsto_vladimirovFromTubeVal_unit h_ana h_growth n α (invMinkowskiFourierCLM n g)
  suffices h_zero_t : ∀ t : ℝ, 0 < t →
      (∫ x : Fin n → Fin 4 → ℝ,
        H n α (tubeBoundaryLine n x unit_time_vector t) * (invMinkowskiFourierCLM n g) x) = 0 by
    have h_ev : (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        H n α (tubeBoundaryLine n x unit_time_vector t) *
          (invMinkowskiFourierCLM n g) x) =ᶠ[𝓝[>] 0] fun _ => (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact h_zero_t t ht
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique h_lim (tendsto_const_nhds.congr' h_ev.symm)
  intro t ht
  let R : ℝ := ‖q‖ + r_q + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hg_in_R : ∀ p ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ), ‖p‖ ≤ R := by
    intro p hp
    have hb := hg_supp hp
    rw [Metric.mem_ball, dist_eq_norm] at hb
    have h1 : ‖p‖ ≤ ‖p - q‖ + ‖q‖ := by simpa using norm_add_le (p - q) q
    dsimp [R]
    linarith
  let y₀ : Fin n → Fin 4 → ℝ := t • tubeImDir n unit_time_vector
  let d : Fin n → Fin 4 → ℝ := fun k => if k ≤ m then -w else 0
  have hy_mem : ∀ τ : ℝ, 0 ≤ τ → zImPoint n 0 (y₀ + τ • d) ∈ forward_tube_n n := by
    intro τ hτ i hi
    change diff_im n (zImPoint n 0 (y₀ + τ • d)) i hi ∈ forward_light_cone
    rw [diff_im_zImPoint]
    let i1 : Fin n := ⟨i.val + 1, hi⟩
    have h_y0 : y₀ i1 - y₀ i = t • unit_time_vector := by
      ext μ
      dsimp [y₀, tubeImDir, i1]
      push_cast
      ring
    have h_diff : (y₀ + τ • d) i1 - (y₀ + τ • d) i =
        t • unit_time_vector + τ • (d i1 - d i) := by
      ext μ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hy0_μ := congrFun h_y0 μ
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hy0_μ
      linarith
    change (y₀ + τ • d) i1 - (y₀ + τ • d) i ∈ forward_light_cone
    rw [h_diff]
    have ht_ut : t • unit_time_vector ∈ forward_light_cone :=
      forward_light_cone_smul t ht unit_time_vector unit_time_vector_mem_forward_light_cone
    by_cases him : i ≤ m
    · by_cases hi1m : i1 ≤ m
      · have hd0 : d i1 - d i = 0 := by simp [d, him, hi1m]
        rw [hd0, smul_zero, add_zero]
        exact ht_ut
      · have hd_w : d i1 - d i = w := by simp [d, him, hi1m]
        rw [hd_w]
        rcases eq_or_lt_of_le hτ with rfl | hτ_pos
        · simp [ht_ut]
        · exact forward_light_cone_add_mem ht_ut (forward_light_cone_smul τ hτ_pos w hw_cone)
    · have hi1m : ¬ i1 ≤ m := by
        intro hc
        exact him (le_trans (Fin.le_iff_val_le_val.mpr (Nat.le_succ _)) hc)
      have hd0 : d i1 - d i = 0 := by simp [d, him, hi1m]
      rw [hd0, smul_zero, add_zero]
      exact ht_ut
  have h_gap_le : ∀ τ : ℝ, 0 ≤ τ →
      tubeGapFactor n (zImPoint n 0 (y₀ + τ • d)) ≤ tubeGapFactor n (zImPoint n 0 y₀) := by
    intro τ hτ
    dsimp [tubeGapFactor]
    refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
    · have hc := coneGap_pos _ (hy_mem τ hτ ⟨k.val, fin_sub_one_lt k⟩ (fin_sub_one_succ_lt k))
      exact add_nonneg zero_le_one (inv_nonneg.mpr hc.le)
    · refine add_le_add le_rfl ?_
      have hi := fin_sub_one_lt k
      have hk1 := fin_sub_one_succ_lt k
      let i0 : Fin n := ⟨k.val, hi⟩
      let i1 : Fin n := ⟨k.val + 1, hk1⟩
      have h_ut_pos : 0 < coneGap (diff_im n (zImPoint n 0 y₀) i0 hk1) := by
        have hy0_mem : zImPoint n 0 y₀ ∈ forward_tube_n n := by simpa using hy_mem 0 le_rfl
        exact coneGap_pos _ (hy0_mem i0 hk1)
      refine inv_anti₀ h_ut_pos ?_
      rw [diff_im_zImPoint, diff_im_zImPoint]
      have h_diff : (y₀ + τ • d) i1 - (y₀ + τ • d) i0 =
          (y₀ i1 - y₀ i0) + τ • (d i1 - d i0) := by
        ext μ
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      change coneGap (y₀ i1 - y₀ i0) ≤ coneGap ((y₀ + τ • d) i1 - (y₀ + τ • d) i0)
      rw [h_diff]
      by_cases him : i0 ≤ m
      · by_cases hi1m : i1 ≤ m
        · have hd0 : d i1 - d i0 = 0 := by simp [d, him, hi1m]
          rw [hd0, smul_zero, add_zero]
        · have hd_w : d i1 - d i0 = w := by simp [d, him, hi1m]
          rw [hd_w]
          have h1 := coneGap_add_ge (y₀ i1 - y₀ i0) (τ • w)
          have h2 : 0 ≤ coneGap (τ • w) := by
            rw [coneGap_smul_of_nonneg hτ w]
            exact mul_nonneg hτ (coneGap_pos w hw_cone).le
          linarith
      · have hi1m : ¬ i1 ≤ m := by
          intro hc
          exact him (le_trans (Fin.le_iff_val_le_val.mpr (Nat.le_succ _)) hc)
        have hd0 : d i1 - d i0 = 0 := by simp [d, him, hi1m]
        rw [hd0, smul_zero, add_zero]
  let z_ray : ℝ → Fin n → Fin 4 → ℂ := fun τ => zImPoint n 0 (τ • (-d))
  let ψ_ray : ℝ → SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
    fun τ => vladimirov_psi_schwartz n R hR_pos (z_ray τ)
  let Φ_mul : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
    (invMinkowskiFourierCLM n).comp (SchwartzMap.smulLeftCLM ℂ g)
  let F_ode : ℝ → ℂ := fun τ =>
    ∫ x : Fin n → Fin 4 → ℝ, H n α (zImPoint n x (y₀ + τ • d)) * (Φ_mul (ψ_ray τ)) x
  have hd_sum : ∀ p : Fin n → Fin 4 → ℝ,
      (∑ k : Fin n, minkowskiInner (p k) (d k)) = -(L_clm p) := by
    intro p
    have h_term : ∀ k : Fin n, minkowskiInner (p k) (d k) =
        if k ≤ m then -(minkowskiInner (p k) w) else 0 := by
      intro k
      by_cases hk : k ≤ m
      · simp only [d, hk, ↓reduceIte, minkowskiInner_explicit, Pi.neg_apply]
        ring
      · simp [d, hk, minkowskiInner_explicit]
    simp_rw [h_term]
    rw [← Finset.sum_filter, Finset.sum_neg_distrib]
    change -(∑ k ∈ Finset.univ.filter (· ≤ m), minkowskiInner (p k) w) =
      -(minkowskiInner (∑ k ∈ Finset.univ.filter (· ≤ m), p k) w)
    simp only [minkowskiInner_explicit, Finset.sum_apply, Finset.sum_mul, Finset.sum_sub_distrib]
  have hF_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt F_ode 0 s := fun s hs =>
    hasDerivAt_vladimirov_cone_ray_eq_zero (h_ana n α) hCH h_bd hR_pos g y₀ d s (hy_mem s hs)
  have hF_const : ∀ Λ : ℝ, 0 ≤ Λ → F_ode Λ = F_ode 0 := by
    intro Λ hΛ
    have h_mvt := (convex_Icc 0 Λ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r (hr : r ∈ Set.Icc 0 Λ) => (hF_deriv r hr.1).hasDerivWithinAt)
      (fun _ _ => norm_zero.le)
      ⟨le_rfl, hΛ⟩ ⟨hΛ, le_rfl⟩
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h_mvt
    exact h_mvt
  have hF0_eq : F_ode 0 = ∫ x : Fin n → Fin 4 → ℝ,
      H n α (tubeBoundaryLine n x unit_time_vector t) * (invMinkowskiFourierCLM n g) x := by
    have h_g0 : SchwartzMap.smulLeftCLM ℂ g (ψ_ray 0) = g := by
      ext p
      rw [SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth, smul_eq_mul]
      by_cases hp : p ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ)
      · have hp_R : p ∈ Metric.closedBall (0 : Fin n → Fin 4 → ℝ) R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hg_in_R p hp
        change g p * (((vladimirovCutoffBump n R hR_pos p : ℝ) : ℂ) *
          vladimirov_kernel n (z_ray 0) p) = g p
        have h_bump1 : vladimirovCutoffBump n R hR_pos p = 1 :=
          (vladimirovCutoffBump n R hR_pos).one_of_mem_closedBall hp_R
        have h_ker1 : vladimirov_kernel n (z_ray 0) p = 1 := by
          have hz0 : z_ray 0 = 0 := by
            ext i μ
            simp [z_ray, zImPoint]
          rw [hz0]
          dsimp [vladimirov_kernel, minkowskiInnerC]
          simp
        rw [h_bump1, h_ker1, Complex.ofReal_one, mul_one, mul_one]
      · have hg0 : g p = 0 := by
          by_contra hne
          exact hp (subset_tsupport _ (Function.mem_support.mpr hne))
        rw [hg0, zero_mul]
    dsimp [F_ode, Φ_mul]
    rw [h_g0]
    congr 1
    ext x
    rw [tubeBoundaryLine_eq_zImPoint, zero_smul, add_zero]
  suffices hF_tend : Tendsto F_ode Filter.atTop (𝓝 0) by
    have h_ev_c : F_ode =ᶠ[Filter.atTop] fun _ => F_ode 0 := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with Λ hΛ
      exact hF_const Λ hΛ
    exact hF0_eq ▸ tendsto_nhds_unique (tendsto_const_nhds.congr' h_ev_c.symm) hF_tend
  let p_inv : Seminorm ℝ (SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :=
    (schwartzPolySeminorm n M).comp ((invMinkowskiFourierCLM n).restrictScalars ℝ).toLinearMap
  have hp_inv_fn : (p_inv : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ → ℝ) =
      fun u => schwartzPolyIntegralBound n M (invMinkowskiFourierCLM n u) :=
    funext fun u => schwartzPolySeminorm_apply n M (invMinkowskiFourierCLM n u)
  have hp_inv_cont : Continuous p_inv := by
    rw [hp_inv_fn]
    exact (continuous_schwartzPolyIntegralBound n M).comp (invMinkowskiFourierCLM n).continuous
  obtain ⟨s_inv, C_inv, _, hp_inv_le⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (Fin n → Fin 4 → ℝ) ℂ) p_inv
      hp_inv_cont
  let E_1 : (Fin n → Fin 4 → ℝ) → ℂ := fun v => Complex.exp ((L_clm v : ℝ) : ℂ)
  let B_sem : (ℕ × ℕ) → ℝ := fun kj =>
    R ^ kj.1 * ∑ i ∈ Finset.range (kj.2 + 1),
      (kj.2.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i g *
        ‖iteratedFDeriv ℝ (kj.2 - i) E_1 0‖
  have hB_sem_nn : ∀ kj, 0 ≤ B_sem kj := fun kj =>
    mul_nonneg (pow_nonneg hR_pos.le _) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (norm_nonneg _))
  have h_gexp_sem : ∀ (Λ : ℝ) (hΛ : 0 ≤ Λ) (kj : ℕ × ℕ),
      (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ kj)
        (SchwartzMap.smulLeftCLM ℂ g (ψ_ray Λ)) ≤
        B_sem kj * (1 + Λ) ^ kj.2 * Real.exp (-δ * Λ) := by
    intro Λ hΛ ⟨k_p, j_d⟩
    rw [SchwartzMap.schwartzSeminormFamily_apply]
    have h_bd_nn : 0 ≤ B_sem (k_p, j_d) * (1 + Λ) ^ j_d * Real.exp (-δ * Λ) :=
      mul_nonneg (mul_nonneg (hB_sem_nn (k_p, j_d)) (pow_nonneg (by linarith) j_d))
        (Real.exp_nonneg _)
    refine SchwartzMap.seminorm_le_bound ℝ k_p j_d _ h_bd_nn fun p => ?_
    let E_Λ : (Fin n → Fin 4 → ℝ) → ℂ :=
      fun u => Complex.exp ((Λ : ℂ) * ((L_clm u : ℝ) : ℂ))
    have h_fn_eq : (SchwartzMap.smulLeftCLM ℂ g (ψ_ray Λ) : (Fin n → Fin 4 → ℝ) → ℂ) =
        fun u => g u * E_Λ u := by
      ext u
      rw [SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth, smul_eq_mul]
      by_cases hu : u ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ)
      · have hu_R : u ∈ Metric.closedBall (0 : Fin n → Fin 4 → ℝ) R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hg_in_R u hu
        change g u * (((vladimirovCutoffBump n R hR_pos u : ℝ) : ℂ) *
          vladimirov_kernel n (z_ray Λ) u) = g u * E_Λ u
        have h_b1 : vladimirovCutoffBump n R hR_pos u = 1 :=
          (vladimirovCutoffBump n R hR_pos).one_of_mem_closedBall hu_R
        have h_ker : vladimirov_kernel n (z_ray Λ) u = E_Λ u := by
          have h_in : ∀ k : Fin n,
              minkowskiInnerC (fun μ => (u k μ : ℂ)) (zImPoint n 0 (Λ • (-d)) k) =
              -(Complex.I * (Λ : ℂ) * ((minkowskiInner (u k) (d k) : ℝ) : ℂ)) := by
            intro k
            dsimp [minkowskiInnerC, zImPoint]
            rw [minkowskiInner_explicit]
            push_cast
            ring
          dsimp [vladimirov_kernel, E_Λ, z_ray]
          congr 1
          simp_rw [h_in, Finset.sum_neg_distrib, ← Finset.mul_sum]
          have h_sum_c : (∑ x : Fin n, ((minkowskiInner (u x) (d x) : ℝ) : ℂ)) =
              ((∑ x : Fin n, minkowskiInner (u x) (d x) : ℝ) : ℂ) := by push_cast; rfl
          rw [h_sum_c, hd_sum u]
          push_cast
          calc -Complex.I * -(Complex.I * (Λ : ℂ) * -(L_clm u : ℂ))
              = -(Complex.I * Complex.I) * ((Λ : ℂ) * (L_clm u : ℂ)) := by ring
            _ = (Λ : ℂ) * (L_clm u : ℂ) := by rw [Complex.I_mul_I]; ring
        rw [h_b1, h_ker, Complex.ofReal_one, one_mul]
      · have hg0 : g u = 0 := by
          by_contra hne
          exact hu (subset_tsupport _ (Function.mem_support.mpr hne))
        rw [hg0, zero_mul, zero_mul]
    rw [h_fn_eq]
    by_cases hp : p ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ)
    · have hp_norm : ‖p‖ ^ k_p ≤ R ^ k_p :=
        pow_le_pow_left₀ (norm_nonneg p) (hg_in_R p hp) k_p
      have hp_L : L_clm p ≤ -δ := hL_ball p (hg_supp hp)
      have hEΛ_sm : ContDiff ℝ (⊤ : ℕ∞) E_Λ :=
        Complex.contDiff_exp.comp
          (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp L_clm.contDiff))
      have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
        (f := (g : (Fin n → Fin 4 → ℝ) → ℂ)) (g := E_Λ) (n := j_d) (N := (⊤ : ℕ∞))
        (g.smooth ⊤) hEΛ_sm p (WithTop.coe_le_coe.mpr le_top)
      have h_sum_le : (∑ i ∈ Finset.range (j_d + 1),
          (j_d.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g : (Fin n → Fin 4 → ℝ) → ℂ) p‖ *
            ‖iteratedFDeriv ℝ (j_d - i) E_Λ p‖) ≤
          (∑ i ∈ Finset.range (j_d + 1),
            (j_d.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i g *
              ‖iteratedFDeriv ℝ (j_d - i) E_1 0‖) *
            (1 + Λ) ^ j_d * Real.exp (-δ * Λ) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : j_d - i ≤ j_d := Nat.sub_le j_d i
        have hg_i := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g i p
        have hE_i := norm_iteratedFDeriv_exp_scaled_linear_le L_clm hΛ p hp_L (j_d - i)
        have h_pow_le : (1 + Λ) ^ (j_d - i) ≤ (1 + Λ) ^ j_d :=
          pow_le_pow_right₀ (by linarith) hi_le
        calc (j_d.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g : (Fin n → Fin 4 → ℝ) → ℂ) p‖ *
              ‖iteratedFDeriv ℝ (j_d - i) E_Λ p‖
            ≤ (j_d.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i g *
                (Real.exp (-δ * Λ) * ((1 + Λ) ^ (j_d - i) *
                  ‖iteratedFDeriv ℝ (j_d - i) E_1 0‖)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hg_i (Nat.cast_nonneg _))
                hE_i (norm_nonneg _) (by positivity)
          _ ≤ (j_d.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i g *
                (Real.exp (-δ * Λ) * ((1 + Λ) ^ j_d *
                  ‖iteratedFDeriv ℝ (j_d - i) E_1 0‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h_pow_le (norm_nonneg _))
                  (Real.exp_nonneg _))
                (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
          _ = (j_d.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i g *
                ‖iteratedFDeriv ℝ (j_d - i) E_1 0‖ * (1 + Λ) ^ j_d * Real.exp (-δ * Λ) := by
              ring
      calc ‖p‖ ^ k_p * ‖iteratedFDeriv ℝ j_d (fun u => g u * E_Λ u) p‖
          ≤ R ^ k_p * ((∑ i ∈ Finset.range (j_d + 1),
              (j_d.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i g *
                ‖iteratedFDeriv ℝ (j_d - i) E_1 0‖) *
              (1 + Λ) ^ j_d * Real.exp (-δ * Λ)) :=
            mul_le_mul hp_norm (h_leib.trans h_sum_le) (norm_nonneg _) (pow_nonneg hR_pos.le _)
        _ = B_sem (k_p, j_d) * (1 + Λ) ^ j_d * Real.exp (-δ * Λ) := by dsimp [B_sem]; ring
    · have h_compl : (tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ))ᶜ ∈ 𝓝 p :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hp
      have h_ev0 : (fun u => g u * E_Λ u) =ᶠ[𝓝 p] fun _ => (0 : ℂ) := by
        filter_upwards [h_compl] with u hu
        have hg0 : g u = 0 := by
          by_contra hne
          exact hu (subset_tsupport _ (Function.mem_support.mpr hne))
        rw [hg0, zero_mul]
      rw [(h_ev0.iteratedFDeriv ℝ j_d).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply,
        norm_zero, mul_zero]
      exact h_bd_nn
  let J_max : ℕ := s_inv.sup Prod.snd
  let C_sup : ℝ := ∑ kj ∈ s_inv, B_sem kj
  have hC_sup_nn : 0 ≤ C_sup := Finset.sum_nonneg fun kj _ => hB_sem_nn kj
  have h_sup_le : ∀ (Λ : ℝ) (hΛ : 0 ≤ Λ),
      (s_inv.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
        (SchwartzMap.smulLeftCLM ℂ g (ψ_ray Λ)) ≤
        C_sup * (1 + Λ) ^ J_max * Real.exp (-δ * Λ) := by
    intro Λ hΛ
    have h_sub : ∀ u : Finset (ℕ × ℕ), u ⊆ s_inv →
        (u.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
          (SchwartzMap.smulLeftCLM ℂ g (ψ_ray Λ)) ≤
          (∑ kj ∈ u, B_sem kj) * (1 + Λ) ^ J_max * Real.exp (-δ * Λ) := by
      intro u
      induction u using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert a u ha ih =>
        intro hu
        rw [Finset.sup_insert, Seminorm.sup_apply, Finset.sum_insert ha]
        have ha_mem : a ∈ s_inv := hu (Finset.mem_insert_self a u)
        have ha_J : a.2 ≤ J_max := Finset.le_sup (f := Prod.snd) ha_mem
        have h_pow_J : (1 + Λ) ^ a.2 ≤ (1 + Λ) ^ J_max :=
          pow_le_pow_right₀ (by linarith) ha_J
        have h1 : (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ a)
            (SchwartzMap.smulLeftCLM ℂ g (ψ_ray Λ)) ≤
            B_sem a * (1 + Λ) ^ J_max * Real.exp (-δ * Λ) :=
          (h_gexp_sem Λ hΛ a).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h_pow_J (hB_sem_nn a)) (Real.exp_nonneg _))
        have h2 := ih fun x hx => hu (Finset.mem_insert_of_mem hx)
        have h_sum_nn : 0 ≤ ∑ kj ∈ u, B_sem kj := Finset.sum_nonneg fun kj _ => hB_sem_nn kj
        refine max_le (h1.trans ?_) (h2.trans ?_)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Real.exp_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [hB_sem_nn a]) (by positivity))
            (Real.exp_nonneg _)
    exact h_sub s_inv fun _ h => h
  have hy0_mem : zImPoint n 0 y₀ ∈ forward_tube_n n := by
    simpa using hy_mem 0 le_rfl
  let K_tot : ℝ := C_H * (1 + ‖y₀‖ + ‖d‖) ^ M *
    (tubeGapFactor n (zImPoint n 0 y₀)) ^ N_H * (C_inv : ℝ) * C_sup
  have h_F_le : ∀ Λ : ℝ, 1 ≤ Λ →
      ‖F_ode Λ‖ ≤ K_tot * ((2 / δ) ^ (M + J_max) *
        ((δ * Λ) ^ (M + J_max) * Real.exp (-(δ * Λ)))) := by
    intro Λ hΛ1
    have hΛ0 : 0 ≤ Λ := by linarith
    have hyΛ : zImPoint n 0 (y₀ + Λ • d) ∈ forward_tube_n n := hy_mem Λ hΛ0
    have hF_apply : F_ode Λ =
        zImPointIntegralCLM (h_ana n α) hCH h_bd hyΛ (Φ_mul (ψ_ray Λ)) := rfl
    have h_yΛ_le : 1 + ‖y₀ + Λ • d‖ ≤ (1 + ‖y₀‖ + ‖d‖) * (1 + Λ) := by
      have h1 : ‖y₀ + Λ • d‖ ≤ ‖y₀‖ + Λ * ‖d‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul Λ d, Real.norm_of_nonneg hΛ0]
      nlinarith [norm_nonneg y₀, norm_nonneg d]
    have h_yΛ_pow : (1 + ‖y₀ + Λ • d‖) ^ M ≤ (1 + ‖y₀‖ + ‖d‖) ^ M * (1 + Λ) ^ M :=
      (pow_le_pow_left₀ (by positivity) h_yΛ_le M).trans_eq (mul_pow _ _ M)
    have h_gap_pow : (tubeGapFactor n (zImPoint n 0 (y₀ + Λ • d))) ^ N_H ≤
        (tubeGapFactor n (zImPoint n 0 y₀)) ^ N_H :=
      pow_le_pow_left₀ (tubeGapFactor_nonneg hyΛ) (h_gap_le Λ hΛ0) N_H
    have h_int_bd : ‖F_ode Λ‖ ≤ C_H * (1 + ‖y₀ + Λ • d‖) ^ M *
        (tubeGapFactor n (zImPoint n 0 (y₀ + Λ • d))) ^ N_H *
        schwartzPolyIntegralBound n M (Φ_mul (ψ_ray Λ)) := by
      let K_Λ : ℝ := C_H * (1 + ‖y₀ + Λ • d‖) ^ M *
        (tubeGapFactor n (zImPoint n 0 (y₀ + Λ • d))) ^ N_H
      have hKΛ_nn : 0 ≤ K_Λ :=
        mul_nonneg (mul_nonneg hCH (by positivity)) (pow_nonneg (tubeGapFactor_nonneg hyΛ) N_H)
      calc ‖F_ode Λ‖
          ≤ ∫ x : Fin n → Fin 4 → ℝ,
              ‖H n α (zImPoint n x (y₀ + Λ • d)) * (Φ_mul (ψ_ray Λ)) x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : Fin n → Fin 4 → ℝ,
              K_Λ * ((1 + ‖x‖) ^ M * ‖(Φ_mul (ψ_ray Λ)) x‖) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((integrable_one_add_norm_pow_mul_schwartz n M (Φ_mul (ψ_ray Λ))).const_mul K_Λ)
              (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            rw [norm_mul]
            have hzx : zImPoint n x (y₀ + Λ • d) ∈ forward_tube_n n :=
              (zImPoint_mem_forward_tube_iff n x _).mpr hyΛ
            have hHz := h_bd _ hzx
            rw [tubeGapFactor_zImPoint_eq n x _] at hHz
            have h_zle : 1 + ‖zImPoint n x (y₀ + Λ • d)‖ ≤
                (1 + ‖y₀ + Λ • d‖) * (1 + ‖x‖) := by
              linarith [norm_zImPoint_le n x (y₀ + Λ • d),
                mul_nonneg (norm_nonneg (y₀ + Λ • d)) (norm_nonneg x)]
            have h_zp : (1 + ‖zImPoint n x (y₀ + Λ • d)‖) ^ M ≤
                (1 + ‖y₀ + Λ • d‖) ^ M * (1 + ‖x‖) ^ M :=
              (pow_le_pow_left₀ (by positivity) h_zle M).trans_eq (mul_pow _ _ M)
            calc ‖H n α (zImPoint n x (y₀ + Λ • d))‖ * ‖(Φ_mul (ψ_ray Λ)) x‖
                ≤ (C_H * ((1 + ‖y₀ + Λ • d‖) ^ M * (1 + ‖x‖) ^ M) *
                    (tubeGapFactor n (zImPoint n 0 (y₀ + Λ • d))) ^ N_H) *
                    ‖(Φ_mul (ψ_ray Λ)) x‖ :=
                  mul_le_mul_of_nonneg_right
                    (hHz.trans (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left h_zp hCH)
                      (pow_nonneg (tubeGapFactor_nonneg hyΛ) N_H)))
                    (norm_nonneg _)
              _ = K_Λ * ((1 + ‖x‖) ^ M * ‖(Φ_mul (ψ_ray Λ)) x‖) := by dsimp [K_Λ]; ring
        _ = K_Λ * ∫ x : Fin n → Fin 4 → ℝ, (1 + ‖x‖) ^ M * ‖(Φ_mul (ψ_ray Λ)) x‖ :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ K_Λ * schwartzPolyIntegralBound n M (Φ_mul (ψ_ray Λ)) :=
            mul_le_mul_of_nonneg_left
              (integral_one_add_norm_pow_mul_schwartz_le n M (Φ_mul (ψ_ray Λ))) hKΛ_nn
    have h_pinv : schwartzPolyIntegralBound n M (Φ_mul (ψ_ray Λ)) ≤
        (C_inv : ℝ) * (C_sup * (1 + Λ) ^ J_max * Real.exp (-δ * Λ)) := by
      have h1 : schwartzPolyIntegralBound n M (Φ_mul (ψ_ray Λ)) =
          p_inv (SchwartzMap.smulLeftCLM ℂ g (ψ_ray Λ)) :=
        (schwartzPolySeminorm_apply n M (Φ_mul (ψ_ray Λ))).symm
      rw [h1]
      exact (hp_inv_le _).trans (mul_le_mul_of_nonneg_left (h_sup_le Λ hΛ0) C_inv.coe_nonneg)
    have h_1add : 1 + Λ ≤ (2 / δ) * (δ * Λ) := by
      have h2 : (2 / δ) * (δ * Λ) = 2 * Λ := by field_simp [hδ_pos.ne']
      linarith
    have h_pow_MJ : (1 + Λ) ^ (M + J_max) ≤ (2 / δ) ^ (M + J_max) * (δ * Λ) ^ (M + J_max) :=
      (pow_le_pow_left₀ (by positivity) h_1add (M + J_max)).trans_eq (mul_pow _ _ _)
    have h_neg_mul : -δ * Λ = -(δ * Λ) := by ring
    have h_lhs_nn1 : 0 ≤ C_H * ((1 + ‖y₀‖ + ‖d‖) ^ M * (1 + Λ) ^ M) :=
      mul_nonneg hCH (by positivity)
    have h_lhs_nn2 : 0 ≤ (C_H * ((1 + ‖y₀‖ + ‖d‖) ^ M * (1 + Λ) ^ M)) *
        (tubeGapFactor n (zImPoint n 0 y₀)) ^ N_H :=
      mul_nonneg h_lhs_nn1 (pow_nonneg (tubeGapFactor_nonneg hy0_mem) N_H)
    calc ‖F_ode Λ‖
        ≤ (C_H * ((1 + ‖y₀‖ + ‖d‖) ^ M * (1 + Λ) ^ M) *
            (tubeGapFactor n (zImPoint n 0 y₀)) ^ N_H) *
            ((C_inv : ℝ) * (C_sup * (1 + Λ) ^ J_max * Real.exp (-δ * Λ))) := by
          refine h_int_bd.trans (mul_le_mul ?_ h_pinv
            (schwartzPolyIntegralBound_nonneg n M _) h_lhs_nn2)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h_yΛ_pow hCH) h_gap_pow
            (pow_nonneg (tubeGapFactor_nonneg hyΛ) N_H) h_lhs_nn1
      _ = K_tot * ((1 + Λ) ^ (M + J_max) * Real.exp (-(δ * Λ))) := by
          rw [pow_add, h_neg_mul]; dsimp [K_tot]; ring
      _ ≤ K_tot * ((2 / δ) ^ (M + J_max) *
            ((δ * Λ) ^ (M + J_max) * Real.exp (-(δ * Λ)))) := by
          have hK_nn : 0 ≤ K_tot := by
            dsimp [K_tot]
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCH (by positivity))
              (pow_nonneg (tubeGapFactor_nonneg hy0_mem) N_H)) C_inv.coe_nonneg) hC_sup_nn
          have h_rhs_re : (2 / δ) ^ (M + J_max) *
              ((δ * Λ) ^ (M + J_max) * Real.exp (-(δ * Λ))) =
              ((2 / δ) ^ (M + J_max) * (δ * Λ) ^ (M + J_max)) * Real.exp (-(δ * Λ)) := by ring
          rw [h_rhs_re]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h_pow_MJ (Real.exp_nonneg _)) hK_nn
  have h_exp_lim : Tendsto
      (fun Λ : ℝ => K_tot * ((2 / δ) ^ (M + J_max) *
        ((δ * Λ) ^ (M + J_max) * Real.exp (-(δ * Λ)))))
      Filter.atTop (𝓝 0) := by
    have h_u := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (M + J_max)).comp
      (Filter.tendsto_id.const_mul_atTop hδ_pos)
    simpa using (h_u.const_mul ((2 / δ) ^ (M + J_max))).const_mul K_tot
  refine squeeze_zero_norm' ?_ h_exp_lim
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with Λ hΛ
  exact h_F_le Λ hΛ


end

end QFT
