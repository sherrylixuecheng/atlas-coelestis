import QFT.OS.Vacuum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import QFT.OS.Bridge.TubeExtensionData

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace Convolution
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma osBoundaryRayCoeff_zero_f (n M_n : ℕ) (C_n : ℝ) (j : ℕ) :
    osBoundaryRayCoeff n M_n C_n 0 j = 0 := by
  unfold osBoundaryRayCoeff
  have h0 : ((schwartzDirDerivCLM n (-tubeImDir n unit_time_vector))^[j]) 0 = 0 :=
    iter_zero_of_map_zero (map_zero _) j
  rw [h0, schwartzPolyIntegralBound_zero, mul_zero]

lemma continuous_osBoundaryRayCoeff_f (n M_n : ℕ) (C_n : ℝ) (j : ℕ) :
    Continuous (fun f => osBoundaryRayCoeff n M_n C_n f j) := by
  unfold osBoundaryRayCoeff
  exact continuous_const.mul ((continuous_schwartzPolyIntegralBound n ((n - 1) * M_n)).comp
    (continuous_iter_clm (schwartzDirDerivCLM n (-tubeImDir n unit_time_vector)).continuous j))

noncomputable def osBoundaryRayIterIntegral
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  ∫ x : Fin n → Fin 4 → ℝ,
    osMultiTimeBoundaryH hOS D_mt n α x t *
      (((schwartzDirDerivCLM n (-tubeImDir n unit_time_vector))^[j]) f) x

lemma hasDerivAt_osBoundaryRayIterIntegral
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (j : ℕ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (osBoundaryRayIterIntegral hOS D_mt n α f j)
      (Complex.I * osBoundaryRayIterIntegral hOS D_mt n α f (j + 1) t) t := by
  let g := ((schwartzDirDerivCLM n (-tubeImDir n unit_time_vector))^[j]) f
  have h_ord : (0 : Fin n → ℝ) + t • osUnitTimeDir n ∈ osTimeOrderedR n := by
    rw [zero_add]
    exact smul_osUnitTimeDir_mem_osTimeOrderedR n ht
  have hd := hasDerivAt_osMultiTimeTubeH_schwartz hOS D_mt α 0 (osUnitTimeDir n)
    g h_ord
  have h_fn : (fun τ : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
      osMultiTimeTubeH hOS D_mt n α
        (fun i => spatialPart (x i)) (osTimeZIm n x (0 + τ • osUnitTimeDir n)) * g x) =
      osBoundaryRayIterIntegral hOS D_mt n α f j := by
    ext τ
    simp only [zero_add]
    rfl
  have h_val : Complex.I * (∫ x : Fin n → Fin 4 → ℝ,
      osMultiTimeTubeH hOS D_mt n α
        (fun i => spatialPart (x i)) (osTimeZIm n x (0 + t • osUnitTimeDir n)) *
        (schwartzDirDerivCLM n (-(fun i => euclidTimeVec (osUnitTimeDir n i))) g) x) =
      Complex.I * osBoundaryRayIterIntegral hOS D_mt n α f (j + 1) t := by
    congr 1
    unfold osBoundaryRayIterIntegral osMultiTimeBoundaryH
    congr 1
    ext x
    rw [zero_add, euclidTimeVec_osUnitTimeDir_eq_tubeImDir]
    dsimp only [g]
    rw [← Function.iterate_succ_apply' (schwartzDirDerivCLM n (-tubeImDir n unit_time_vector)) j f]
  rwa [h_fn, h_val] at hd

lemma norm_osBoundaryRayIterIntegral_le
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    {n M_n : ℕ} {C_n : ℝ} (hCn : 0 ≤ C_n)
    (h_bd : ∀ (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ) (τ : Fin (n - 1) → ℂ),
      (∀ k : Fin (n - 1), 0 < (τ k).re) →
      ‖D_mt.H n α x_sp τ‖ ≤
        C_n * ∏ k : Fin (n - 1), (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ M_n)
    (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (j : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ‖osBoundaryRayIterIntegral hOS D_mt n α f j t‖ ≤
      osBoundaryRayCoeff n M_n C_n f j / t ^ ((n - 1) * M_n) := by
  let g := ((schwartzDirDerivCLM n (-tubeImDir n unit_time_vector))^[j]) f
  have ht_pos : 0 < t := ht.1
  have h_ord := smul_osUnitTimeDir_mem_osTimeOrderedR n ht_pos
  have h_gap_pow : (osTimeGapFactor n (osTimeZIm n 0 (t • osUnitTimeDir n))) ^ M_n ≤
      (2 : ℝ) ^ ((n - 1) * M_n) / t ^ ((n - 1) * M_n) := by
    have h_prod : osTimeGapFactor n (osTimeZIm n 0 (t • osUnitTimeDir n)) ≤ (2 / t) ^ (n - 1) := by
      unfold osTimeGapFactor
      calc ∏ k : Fin (n - 1),
            (1 + ((osTimeZIm n 0 (t • osUnitTimeDir n) ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im -
              (osTimeZIm n 0 (t • osUnitTimeDir n) ⟨k.val, fin_sub_one_lt k⟩).im)⁻¹)
          ≤ ∏ _k : Fin (n - 1), (2 / t) := by
            refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
            · have hk := sub_pos.mpr ((osTimeZIm_mem_osTimeOrderedC 0 h_ord) k)
              positivity
            · have h_diff : (osTimeZIm n 0 (t • osUnitTimeDir n)
                  ⟨k.val + 1, fin_sub_one_succ_lt k⟩).im -
                (osTimeZIm n 0 (t • osUnitTimeDir n) ⟨k.val, fin_sub_one_lt k⟩).im = t := by
                dsimp [osTimeZIm, osUnitTimeDir]
                push_cast
                simp
                ring
              rw [h_diff]
              calc 1 + t⁻¹ = (t + 1) / t := by field_simp [ht_pos.ne']
                _ ≤ 2 / t := div_le_div_of_nonneg_right (by linarith [ht.2]) ht_pos.le
        _ = (2 / t) ^ (n - 1) := by rw [Finset.prod_const, Finset.card_fin]
    have hp := pow_le_pow_left₀
      (osTimeGapFactor_nonneg (osTimeZIm_mem_osTimeOrderedC 0 h_ord)) h_prod M_n
    rwa [← pow_mul, div_pow] at hp
  have h_y_norm : ‖t • osUnitTimeDir n‖ ≤ (n : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h_u : ‖osUnitTimeDir n‖ ≤ (n : ℝ) := by
      refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr fun i => ?_
      dsimp [osUnitTimeDir]
      rw [abs_of_nonneg (Nat.cast_nonneg i.val)]
      exact_mod_cast i.isLt.le
    calc t * ‖osUnitTimeDir n‖ ≤ 1 * (n : ℝ) :=
          mul_le_mul ht.2 h_u (norm_nonneg _) zero_le_one
      _ = (n : ℝ) := one_mul _
  let K_t : ℝ := C_n * ((4 * ((n : ℝ) + 1)) ^ ((n - 1) * M_n) / t ^ ((n - 1) * M_n))
  have hKt_nn : 0 ≤ K_t := by dsimp [K_t]; positivity
  have h_pt : ∀ x : Fin n → Fin 4 → ℝ,
      ‖osMultiTimeBoundaryH hOS D_mt n α x t * g x‖ ≤
        K_t * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖) := by
    intro x
    rw [norm_mul]
    have h_mem := osTimeZIm_mem_osTimeOrderedC x h_ord
    have h1 := norm_osMultiTimeTubeH_le hOS D_mt h_bd α (fun i => spatialPart (x i)) h_mem
    have h2 := osTimePolyFactor_le_of_ball x (t • osUnitTimeDir n) le_rfl h_mem
      (by rw [sub_self, norm_zero])
    rw [add_zero, osTimeGapFactor_osTimeZIm_eq n x _] at h2
    have h2_le : (2 * (1 + ‖t • osUnitTimeDir n‖)) ^ (n - 1) ≤ (2 * ((n : ℝ) + 1)) ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (n - 1)
    have h3 : (osTimePolyFactor n (osTimeZIm n x (t • osUnitTimeDir n))) ^ M_n ≤
        ((4 * ((n : ℝ) + 1)) ^ ((n - 1) * M_n) / t ^ ((n - 1) * M_n)) *
          (1 + ‖x‖) ^ ((n - 1) * M_n) := by
      have hp := pow_le_pow_left₀ (osTimePolyFactor_nonneg h_mem) h2 M_n
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp
      have h_mul : (osTimeGapFactor n (osTimeZIm n 0 (t • osUnitTimeDir n))) ^ M_n *
            (2 * (1 + ‖t • osUnitTimeDir n‖)) ^ ((n - 1) * M_n) ≤
          (4 * ((n : ℝ) + 1)) ^ ((n - 1) * M_n) / t ^ ((n - 1) * M_n) := by
        have h2m : (2 * (1 + ‖t • osUnitTimeDir n‖)) ^ ((n - 1) * M_n) ≤
            (2 * ((n : ℝ) + 1)) ^ ((n - 1) * M_n) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        calc _ ≤ ((2 : ℝ) ^ ((n - 1) * M_n) / t ^ ((n - 1) * M_n)) *
                (2 * ((n : ℝ) + 1)) ^ ((n - 1) * M_n) :=
              mul_le_mul h_gap_pow h2m (by positivity) (by positivity)
          _ = ((2 : ℝ) * (2 * ((n : ℝ) + 1))) ^ ((n - 1) * M_n) / t ^ ((n - 1) * M_n) := by
              rw [div_mul_eq_mul_div, ← mul_pow]
          _ = (4 * ((n : ℝ) + 1)) ^ ((n - 1) * M_n) / t ^ ((n - 1) * M_n) := by ring_nf
      exact hp.trans (mul_le_mul_of_nonneg_right h_mul (by positivity))
    have h4 : ‖osMultiTimeBoundaryH hOS D_mt n α x t‖ ≤ K_t * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
      calc _ ≤ C_n * (((4 * ((n : ℝ) + 1)) ^ ((n - 1) * M_n) / t ^ ((n - 1) * M_n)) *
                (1 + ‖x‖) ^ ((n - 1) * M_n)) := h1.trans (mul_le_mul_of_nonneg_left h3 hCn)
        _ = K_t * (1 + ‖x‖) ^ ((n - 1) * M_n) := by dsimp [K_t]; ring
    calc ‖osMultiTimeBoundaryH hOS D_mt n α x t‖ * ‖g x‖
        ≤ (K_t * (1 + ‖x‖) ^ ((n - 1) * M_n)) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right h4 (norm_nonneg (g x))
      _ = K_t * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖) := by ring
  have h_int_norm : Integrable
      (fun x : Fin n → Fin 4 → ℝ =>
        ‖osMultiTimeBoundaryH hOS D_mt n α x t * g x‖) volume :=
    (integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α h_ord g).norm
  calc ‖osBoundaryRayIterIntegral hOS D_mt n α f j t‖
      ≤ ∫ x : Fin n → Fin 4 → ℝ,
          ‖osMultiTimeBoundaryH hOS D_mt n α x t * g x‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ x : Fin n → Fin 4 → ℝ, K_t * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖) :=
        MeasureTheory.integral_mono h_int_norm
          ((integrable_one_add_norm_pow_mul_schwartz n ((n - 1) * M_n) g).const_mul K_t) h_pt
    _ = K_t * ∫ x : Fin n → Fin 4 → ℝ, (1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖ :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ K_t * schwartzPolyIntegralBound n ((n - 1) * M_n) g :=
        mul_le_mul_of_nonneg_left
          (integral_one_add_norm_pow_mul_schwartz_le n ((n - 1) * M_n) g) hKt_nn
    _ = osBoundaryRayCoeff n M_n C_n f j / t ^ ((n - 1) * M_n) := by
        dsimp [K_t, osBoundaryRayCoeff, g]
        ring

lemma exists_tendsto_osMultiTimeBoundaryH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    {n M_n : ℕ} {C_n : ℝ} (hCn : 0 ≤ C_n)
    (h_bd : ∀ (α : Fin n → ι) (x_sp : Fin n → Fin 3 → ℝ) (τ : Fin (n - 1) → ℂ),
      (∀ k : Fin (n - 1), 0 < (τ k).re) →
      ‖D_mt.H n α x_sp τ‖ ≤
        C_n * ∏ k : Fin (n - 1), (1 + ((τ k).re)⁻¹ + ‖τ k‖) ^ M_n)
    (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    ∃ w : ℂ,
      Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
          osMultiTimeBoundaryH hOS D_mt n α x t * f x)
        (𝓝[>] 0) (𝓝 w) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
        ‖(∫ x : Fin n → Fin 4 → ℝ,
            osMultiTimeBoundaryH hOS D_mt n α x t * f x) - w‖ ≤
          Distribution.odeLipschitzBound ((n - 1) * M_n)
            (osBoundaryRayCoeff n M_n C_n f) * t) ∧
      ‖w‖ ≤ (2 : ℝ) ^ ((n - 1) * M_n) * osBoundaryRayCoeff n M_n C_n f 0 +
        Distribution.odeLipschitzBound ((n - 1) * M_n)
          (osBoundaryRayCoeff n M_n C_n f) * (1 / 2) := by
  let L_lip : ℝ := Distribution.odeLipschitzBound ((n - 1) * M_n)
    (osBoundaryRayCoeff n M_n C_n f)
  have hL_nn : 0 ≤ L_lip :=
    Distribution.odeLipschitzBound_nonneg _ (fun j => osBoundaryRayCoeff_nonneg hCn f j)
  have h_lip : ∀ t₁ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ t₂ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ‖osBoundaryRayIterIntegral hOS D_mt n α f 0 t₁ -
        osBoundaryRayIterIntegral hOS D_mt n α f 0 t₂‖ ≤ L_lip * |t₁ - t₂| :=
    Distribution.ode_poly_singularity_lipschitz
      (fun j => osBoundaryRayCoeff_nonneg hCn f j)
      (fun j t ht => hasDerivAt_osBoundaryRayIterIntegral hOS D_mt n α f j ht.1)
      (fun j s hs => norm_osBoundaryRayIterIntegral_le hOS D_mt hCn h_bd α f j
        ⟨hs.1, by linarith [hs.2]⟩)
  let t_seq : ℕ → ℝ := fun k => (1 / 4 : ℝ) / ((k : ℝ) + 1)
  have ht_seq_mem : ∀ k : ℕ, t_seq k ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨by dsimp [t_seq]; positivity, ?_⟩
    dsimp [t_seq]
    rw [div_le_iff₀ hk_pos]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let a_seq : ℕ → ℂ := fun k => osBoundaryRayIterIntegral hOS D_mt n α f 0 (t_seq k)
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
      ‖osBoundaryRayIterIntegral hOS D_mt n α f 0 t - w‖ ≤ L_lip * t := by
    intro t ht
    have h_lhs : Tendsto
        (fun k : ℕ => ‖osBoundaryRayIterIntegral hOS D_mt n α f 0 t - a_seq k‖)
        atTop (𝓝 ‖osBoundaryRayIterIntegral hOS D_mt n α f 0 t - w‖) :=
      (tendsto_const_nhds.sub hw).norm
    have h_rhs : Tendsto (fun k : ℕ => L_lip * |t - t_seq k|) atTop (𝓝 (L_lip * t)) := by
      have habs : |t - 0| = t := by rw [sub_zero, abs_of_pos ht.1]
      have h_lim_abs : Tendsto (fun k : ℕ => L_lip * |t - t_seq k|)
          atTop (𝓝 (L_lip * |t - 0|)) :=
        (tendsto_const_nhds (x := L_lip)).mul
          (((tendsto_const_nhds (x := t)).sub ht_seq_zero).abs)
      rwa [habs] at h_lim_abs
    exact le_of_tendsto_of_tendsto h_lhs h_rhs
      (Filter.Eventually.of_forall (fun k => h_lip t ht (t_seq k) (ht_seq_mem k)))
  refine ⟨w, ?_, h_rate, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (L_lip + 1))
    refine ⟨δ, lt_min (by norm_num) (div_pos hε (by positivity)), fun t ht_pos ht_dist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
    have ht_ioc : t ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
      ⟨ht_pos, ht_dist.le.trans (min_le_left _ _)⟩
    rw [dist_eq_norm]
    calc ‖osBoundaryRayIterIntegral hOS D_mt n α f 0 t - w‖
        ≤ L_lip * t := h_rate t ht_ioc
      _ ≤ (L_lip + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
      _ < (L_lip + 1) * (ε / (L_lip + 1)) :=
          mul_lt_mul_of_pos_left (ht_dist.trans_le (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · have h_half_mem : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
    have h_half_bd := norm_osBoundaryRayIterIntegral_le hOS D_mt hCn h_bd α f 0
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h_div_eq : osBoundaryRayCoeff n M_n C_n f 0 / (1 / 2 : ℝ) ^ ((n - 1) * M_n) =
        (2 : ℝ) ^ ((n - 1) * M_n) * osBoundaryRayCoeff n M_n C_n f 0 := by
      rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
    rw [h_div_eq] at h_half_bd
    have h_tri : ‖w‖ ≤ ‖osBoundaryRayIterIntegral hOS D_mt n α f 0 (1 / 2)‖ +
        ‖osBoundaryRayIterIntegral hOS D_mt n α f 0 (1 / 2) - w‖ := by
      simpa [norm_sub_rev] using norm_add_le
        (osBoundaryRayIterIntegral hOS D_mt n α f 0 (1 / 2))
        (w - osBoundaryRayIterIntegral hOS D_mt n α f 0 (1 / 2))
    linarith [h_rate (1 / 2) h_half_mem]

noncomputable def osReconstructedVal
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) : ℂ :=
  (exists_tendsto_osMultiTimeBoundaryH hOS D_mt
    (D_mt.growth_bound n).choose_spec.choose_spec.1
    (D_mt.growth_bound n).choose_spec.choose_spec.2
    α f).choose

lemma tendsto_osReconstructedVal
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeBoundaryH hOS D_mt n α x t * f x)
      (𝓝[>] 0) (𝓝 (osReconstructedVal hOS D_mt n α f)) :=
  (exists_tendsto_osMultiTimeBoundaryH hOS D_mt
    (D_mt.growth_bound n).choose_spec.choose_spec.1
    (D_mt.growth_bound n).choose_spec.choose_spec.2
    α f).choose_spec.1

lemma norm_sub_osReconstructedVal_le
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let C_n := (D_mt.growth_bound n).choose
    let M_n := (D_mt.growth_bound n).choose_spec.choose
    ‖(∫ x : Fin n → Fin 4 → ℝ, osMultiTimeBoundaryH hOS D_mt n α x t * f x) -
      osReconstructedVal hOS D_mt n α f‖ ≤
      Distribution.odeLipschitzBound ((n - 1) * M_n)
        (osBoundaryRayCoeff n M_n C_n f) * t :=
  (exists_tendsto_osMultiTimeBoundaryH hOS D_mt
    (D_mt.growth_bound n).choose_spec.choose_spec.1
    (D_mt.growth_bound n).choose_spec.choose_spec.2
    α f).choose_spec.2.1 t ht

noncomputable def osReconstructedCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ := by
  let L_lin : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →ₗ[ℂ] ℂ :=
    { toFun := osReconstructedVal hOS D_mt n α
      map_add' := fun f g => by
        have hf := tendsto_osReconstructedVal hOS D_mt n α f
        have hg := tendsto_osReconstructedVal hOS D_mt n α g
        have hfg := tendsto_osReconstructedVal hOS D_mt n α (f + g)
        have h_ev : (fun t : ℝ => ∫ x,
            osMultiTimeBoundaryH hOS D_mt n α x t * (f + g) x) =ᶠ[𝓝[>] 0]
            fun t => (∫ x, osMultiTimeBoundaryH hOS D_mt n α x t * f x) +
              (∫ x, osMultiTimeBoundaryH hOS D_mt n α x t * g x) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have h_ord := smul_osUnitTimeDir_mem_osTimeOrderedR n ht
          have h_if := integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α h_ord f
          have h_ig := integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α h_ord g
          have h_bdy : ∀ (u : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
              (∫ x, osMultiTimeBoundaryH hOS D_mt n α x t * u x) =
                ∫ x, osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i))
                  (osTimeZIm n x (t • osUnitTimeDir n)) * u x := fun _ => rfl
          rw [h_bdy (f + g), h_bdy f, h_bdy g]
          have h_add_pt : ∀ x,
              osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i))
                  (osTimeZIm n x (t • osUnitTimeDir n)) * (f + g) x =
                osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i))
                    (osTimeZIm n x (t • osUnitTimeDir n)) * f x +
                  osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i))
                    (osTimeZIm n x (t • osUnitTimeDir n)) * g x := fun x => by
            exact mul_add _ _ _
          rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h_add_pt)]
          exact MeasureTheory.integral_add h_if h_ig
        exact tendsto_nhds_unique hfg ((hf.add hg).congr' h_ev.symm)
      map_smul' := fun c f => by
        have hf := tendsto_osReconstructedVal hOS D_mt n α f
        have hcf := tendsto_osReconstructedVal hOS D_mt n α (c • f)
        have h_ev : (fun t : ℝ => ∫ x,
            osMultiTimeBoundaryH hOS D_mt n α x t * (c • f) x) =ᶠ[𝓝[>] 0]
            fun t => c * ∫ x, osMultiTimeBoundaryH hOS D_mt n α x t * f x := by
          filter_upwards [self_mem_nhdsWithin] with t _
          have h_pt : (fun x => osMultiTimeBoundaryH hOS D_mt n α x t * (c • f) x) =
              fun x => c * (osMultiTimeBoundaryH hOS D_mt n α x t * f x) := by
            ext x
            change osMultiTimeBoundaryH hOS D_mt n α x t * (c * f x) = _
            ring
          rw [h_pt, MeasureTheory.integral_const_mul]
        simpa using tendsto_nhds_unique hcf ((hf.const_mul c).congr' h_ev.symm) }
  refine { toLinearMap := L_lin, cont := ?_ }
  refine continuous_of_tendsto_nhds_zero L_lin ?_
  let C_n := (D_mt.growth_bound n).choose
  let M_n := (D_mt.growth_bound n).choose_spec.choose
  let U_bd : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ → ℝ := fun f =>
    (2 : ℝ) ^ ((n - 1) * M_n) * osBoundaryRayCoeff n M_n C_n f 0 +
      Distribution.odeLipschitzBound ((n - 1) * M_n)
        (osBoundaryRayCoeff n M_n C_n f) * (1 / 2)
  have hU_cont : Continuous U_bd :=
    (continuous_const.mul (continuous_osBoundaryRayCoeff_f n M_n C_n 0)).add
      ((continuous_odeLipschitzBound ((n - 1) * M_n)
        (fun j => continuous_osBoundaryRayCoeff_f n M_n C_n j)).mul continuous_const)
  have hU_zero : U_bd 0 = 0 := by
    dsimp [U_bd]
    have h_fn : osBoundaryRayCoeff n M_n C_n 0 = fun _ => 0 := by
      ext j
      exact osBoundaryRayCoeff_zero_f n M_n C_n j
    rw [h_fn, odeLipschitzBound_zero]
    ring
  have hU_lim : Tendsto U_bd (𝓝 0) (𝓝 0) := hU_zero ▸ hU_cont.continuousAt
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun f => ?_) hU_lim)
  exact (exists_tendsto_osMultiTimeBoundaryH hOS D_mt
    (D_mt.growth_bound n).choose_spec.choose_spec.1
    (D_mt.growth_bound n).choose_spec.choose_spec.2
    α f).choose_spec.2.2

noncomputable def osReconstructedWightmanFamily_of_data
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS) :
    WightmanFamily ι :=
  fun n α => _root_.ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) ℂ (osReconstructedCLM hOS D_mt n α)

@[simp]
lemma osReconstructedWightmanFamily_of_data_apply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    osReconstructedWightmanFamily_of_data hOS D_mt n α f =
      osReconstructedVal hOS D_mt n α f := rfl

theorem osReconstructed_translationInvariant
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS) :
    WightmanTranslationInvariant (osReconstructedWightmanFamily_of_data hOS D_mt) := by
  intro n α a f f' h_shift
  have hf := tendsto_osReconstructedVal hOS D_mt n α f
  have hf' := tendsto_osReconstructedVal hOS D_mt n α f'
  have h_ev : (fun t : ℝ => ∫ x, osMultiTimeBoundaryH hOS D_mt n α x t * f' x) =
      fun t : ℝ => ∫ x, osMultiTimeBoundaryH hOS D_mt n α x t * f x := by
    ext t
    have h_H_shift : ∀ x : Fin n → Fin 4 → ℝ,
        osMultiTimeBoundaryH hOS D_mt n α (fun i => x i + a) t =
          osMultiTimeBoundaryH hOS D_mt n α x t := by
      intro x
      dsimp [osMultiTimeBoundaryH, osMultiTimeTubeH]
      have h_tau : osTauOfTimeZ n (osTimeZIm n (fun i => x i + a) (t • osUnitTimeDir n)) =
          osTauOfTimeZ n (osTimeZIm n x (t • osUnitTimeDir n)) := by
        ext k
        dsimp [osTauOfTimeZ, osTimeZIm]
        push_cast
        ring
      rw [h_tau]
      exact D_mt.spatial_shift n α _ _ (spatialPart a)
    have h_int := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun y : Fin n → Fin 4 → ℝ => osMultiTimeBoundaryH hOS D_mt n α y t * f' y)
      (fun _ : Fin n => a)
    rw [← h_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    change osMultiTimeBoundaryH hOS D_mt n α (fun i => x i + a) t *
        f' (fun i => x i + a) =
      osMultiTimeBoundaryH hOS D_mt n α x t * f x
    rw [h_H_shift x, h_shift x]
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique hf' (h_ev ▸ hf)

lemma lorentzOfSL2C_su2_time_and_spatial (U : SU2) (x : Fin 4 → ℝ) :
    ((lorentzOfSL2C (su2ToSL2C U)).mulVec x) 0 = x 0 ∧
      spatialPart ((lorentzOfSL2C (su2ToSL2C U)).mulVec x) =
        euclidSpatialRot U (spatialPart x) := by
  have hx_decomp : x = euclidTimeVec (x 0) + euclidSpatialVec (spatialPart x) := by
    have h := euclidTimeVec_add_spatialPart x (x 0)
    simp only [sub_self, euclidTimeVec_zero, add_zero] at h
    exact h.symm
  have h_time : (lorentzOfSL2C (su2ToSL2C U)).mulVec (euclidTimeVec (x 0)) =
      euclidTimeVec (x 0) := by
    have h_coe : (fun μ =>
        (((lorentzOfSL2C (su2ToSL2C U)).mulVec (euclidTimeVec (x 0))) μ : ℂ)) =
        fun μ => (euclidTimeVec (x 0) μ : ℂ) := by
      rw [lorentzOfSL2C_mulVec_coe]
      change (spinorPhi_matrix (su2ToSL2C U) (sl2c_conj (su2ToSL2C U))).mulVec
        (fun μ => (euclidTimeVec (x 0) μ : ℂ)) = _
      rw [spinorPhi_matrix_mulVec]
      unfold spinor_action
      have h_ut : vec_to_spinor (fun μ => (euclidTimeVec (x 0) μ : ℂ)) =
          (x 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [euclidTimeVec, vec_to_spinor, sigma_0, sigma_1, sigma_2, sigma_3]
      have h_tr : (sl2c_conj (su2ToSL2C U)).valᵀ = star U.val := by
        ext i j
        simp [sl2c_conj, su2ToSL2C]
      have h_uu : U.val * star U.val = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
      rw [h_ut, h_tr, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      change spinor_to_vec ((x 0 : ℂ) • (U.val * star U.val)) = _
      rw [h_uu, ← h_ut, spinor_to_vec_left_inv]
    ext μ
    exact Complex.ofReal_inj.mp (congrFun h_coe μ)
  have h_sp_vec : (lorentzOfSL2C (su2ToSL2C U)).mulVec (euclidSpatialVec (spatialPart x)) =
      euclidSpatialVec (euclidSpatialRot U (spatialPart x)) := by
    have h_coe : (fun μ =>
        (((lorentzOfSL2C (su2ToSL2C U)).mulVec (euclidSpatialVec (spatialPart x))) μ : ℂ)) =
        fun μ => (euclidSpatialVec (euclidSpatialRot U (spatialPart x)) μ : ℂ) := by
      rw [lorentzOfSL2C_mulVec_coe]
      have h_wick1 : (fun μ => (euclidSpatialVec (spatialPart x) μ : ℂ)) =
          wickEmbed (euclidSpatialVec (spatialPart x)) :=
        (wickEmbed_eq_coeReal_of_time_zero (by simp [euclidSpatialVec])).symm
      have h_wick2 : (fun μ => (euclidSpatialVec (euclidSpatialRot U (spatialPart x)) μ : ℂ)) =
          wickEmbed (euclidSpatialVec (euclidSpatialRot U (spatialPart x))) :=
        (wickEmbed_eq_coeReal_of_time_zero (by simp [euclidSpatialVec])).symm
      rw [h_wick1, h_wick2, ← euclidRotApply_su2Conj_euclidSpatialVec, wickEmbed_euclidRotApply]
      have h_pair : (su2ToSL2C U, sl2c_conj (su2ToSL2C U)) =
          (su2ToSL2C U, su2ToSL2C (su2Conj U)) := by
        rw [su2ToSL2C_su2Conj]
      rw [h_pair]
    ext μ
    exact Complex.ofReal_inj.mp (congrFun h_coe μ)
  have h_mul : (lorentzOfSL2C (su2ToSL2C U)).mulVec x =
      euclidTimeVec (x 0) + euclidSpatialVec (euclidSpatialRot U (spatialPart x)) := by
    conv_lhs => rw [hx_decomp]
    rw [Matrix.mulVec_add, h_time, h_sp_vec]
  refine ⟨?_, ?_⟩
  · rw [h_mul]
    simp [euclidTimeVec, euclidSpatialVec]
  · ext j
    dsimp [spatialPart]
    rw [h_mul]
    simp [euclidTimeVec, euclidSpatialVec]

lemma integral_comp_lorentzActLM (n : ℕ) (A : SL2C) (g : (Fin n → Fin 4 → ℝ) → ℂ) :
    (∫ x : Fin n → Fin 4 → ℝ, g (lorentzActLM n A x)) = ∫ x : Fin n → Fin 4 → ℝ, g x :=
  MeasurePreserving.integral_comp (measurePreserving_lorentzEquiv_n n A)
    (lorentzEquiv n A).toHomeomorph.measurableEmbedding g

theorem osReconstructed_su2_covariant
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (U : SU2) :
    IsWightmanLorentzCovariant R (osReconstructedWightmanFamily_of_data hOS D_mt)
      (su2ToSL2C U) := by
  intro n f α
  have h_lhs_lim := tendsto_osReconstructedVal hOS D_mt n α
    (schwartzLorentzCLM n (su2ToSL2C U)⁻¹ f)
  have h_rhs_lim : Tendsto
      (fun t : ℝ => ∑ β : Fin n → ι,
        (∏ i : Fin n, R.rep (su2ToSL2C U) (α i) (β i)) *
          (∫ x, osMultiTimeBoundaryH hOS D_mt n β x t * f x))
      (𝓝[>] 0)
      (𝓝 (∑ β : Fin n → ι,
        (∏ i : Fin n, R.rep (su2ToSL2C U) (α i) (β i)) *
          osReconstructedWightmanFamily_of_data hOS D_mt n β f)) :=
    tendsto_finsetSum _ (fun β _ =>
      (tendsto_osReconstructedVal hOS D_mt n β f).const_mul _)
  have h_rep_eq : osSpinorRotMatrix R U = R.rep (su2ToSL2C U) := by
    dsimp [osSpinorRotMatrix]
    rw [HolomorphicLorentzRep.rep_apply, su2ToSL2C_su2Conj]
  have h_ev : (fun t : ℝ => ∫ x,
      osMultiTimeBoundaryH hOS D_mt n α x t *
        (schwartzLorentzCLM n (su2ToSL2C U)⁻¹ f) x) =ᶠ[𝓝[>] 0]
      fun t : ℝ => ∑ β : Fin n → ι,
        (∏ i : Fin n, R.rep (su2ToSL2C U) (α i) (β i)) *
          (∫ x, osMultiTimeBoundaryH hOS D_mt n β x t * f x) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← integral_comp_lorentzActLM n (su2ToSL2C U)]
    have h_pt : (fun x : Fin n → Fin 4 → ℝ =>
        osMultiTimeBoundaryH hOS D_mt n α (lorentzActLM n (su2ToSL2C U) x) t *
          (schwartzLorentzCLM n (su2ToSL2C U)⁻¹ f) (lorentzActLM n (su2ToSL2C U) x)) =
        fun x => ∑ β : Fin n → ι,
          (∏ i : Fin n, R.rep (su2ToSL2C U) (α i) (β i)) *
            (osMultiTimeBoundaryH hOS D_mt n β x t * f x) := by
      ext x
      have hf_cancel : (schwartzLorentzCLM n (su2ToSL2C U)⁻¹ f)
          (lorentzActLM n (su2ToSL2C U) x) = f x :=
        schwartzLorentz_rel n (su2ToSL2C U) f x
      rw [hf_cancel]
      have h_sp : (fun i => spatialPart (lorentzActLM n (su2ToSL2C U) x i)) =
          fun i => euclidSpatialRot U (spatialPart (x i)) :=
        funext (fun i => (lorentzOfSL2C_su2_time_and_spatial U (x i)).2)
      have h_zt : osTimeZIm n (lorentzActLM n (su2ToSL2C U) x) (t • osUnitTimeDir n) =
          osTimeZIm n x (t • osUnitTimeDir n) := by
        ext i
        dsimp [osTimeZIm, lorentzActLM]
        rw [(lorentzOfSL2C_su2_time_and_spatial U (x i)).1]
      dsimp [osMultiTimeBoundaryH, osMultiTimeTubeH]
      rw [h_sp, h_zt, D_mt.spinorRot, h_rep_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun β _ => mul_assoc _ _ _)
    rw [h_pt]
    have h_ord := smul_osUnitTimeDir_mem_osTimeOrderedR n ht
    exact (MeasureTheory.integral_finsetSum Finset.univ (fun β _ =>
      (integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt β h_ord f).const_mul
        (∏ i : Fin n, R.rep (su2ToSL2C U) (α i) (β i)))).trans
      (Finset.sum_congr rfl (fun β _ => MeasureTheory.integral_const_mul _ _))
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique h_lhs_lim (h_rhs_lim.congr' h_ev.symm)


noncomputable def osTimeRayIntegralCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    {n : ℕ} (α : Fin n → ι) {y_t : Fin n → ℝ} (hy : y_t ∈ osTimeOrderedR n) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ := by
  let L_lin : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x y_t) * g x
      map_add' := fun f g => by
        have hf := integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α hy f
        have hg := integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α hy g
        have h_pt : (fun x =>
            osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x y_t) * (f + g) x) =
            fun x => osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x y_t) * f x +
              osMultiTimeTubeH hOS D_mt n α
                (fun i => spatialPart (x i)) (osTimeZIm n x y_t) * g x := by
          ext x
          exact mul_add _ _ _
        rw [h_pt, MeasureTheory.integral_add hf hg]
      map_smul' := fun c f => by
        have h_pt : (fun x =>
            osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x y_t) * (c • f) x) =
            fun x => c * (osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x y_t) * f x) := by
          ext x
          change _ * (c * f x) = _
          ring
        rw [h_pt, MeasureTheory.integral_const_mul]
        simp }
  refine { toLinearMap := L_lin, cont := continuous_of_tendsto_nhds_zero L_lin ?_ }
  obtain ⟨C_n, M_n, hCn, h_bd⟩ := D_mt.growth_bound n
  let K : ℝ := C_n * (osTimeGapFactor n (osTimeZIm n 0 y_t) * (2 * (1 + ‖y_t‖)) ^ (n - 1)) ^ M_n
  have hK_nn : 0 ≤ K :=
    mul_nonneg hCn (pow_nonneg (mul_nonneg
      (osTimeGapFactor_nonneg (osTimeZIm_mem_osTimeOrderedC 0 hy)) (by positivity)) M_n)
  have h_lim : Tendsto (fun g => K * schwartzPolyIntegralBound n ((n - 1) * M_n) g)
      (𝓝 0) (𝓝 0) := by
    simpa [schwartzPolyIntegralBound_zero] using
      ((continuous_schwartzPolyIntegralBound n ((n - 1) * M_n)).tendsto 0).const_mul K
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h_lim)
  calc ‖L_lin g‖
      ≤ ∫ x : Fin n → Fin 4 → ℝ,
          ‖osMultiTimeTubeH hOS D_mt n α
            (fun i => spatialPart (x i)) (osTimeZIm n x y_t) * g x‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ x : Fin n → Fin 4 → ℝ, K * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖) := by
        refine MeasureTheory.integral_mono
          (integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α hy g).norm
          ((integrable_one_add_norm_pow_mul_schwartz n ((n - 1) * M_n) g).const_mul K)
          (fun x => ?_)
        dsimp only
        rw [norm_mul]
        have h_mem := osTimeZIm_mem_osTimeOrderedC x hy
        have h1 := norm_osMultiTimeTubeH_le hOS D_mt h_bd α (fun i => spatialPart (x i)) h_mem
        have h2 := osTimePolyFactor_le_of_ball x y_t le_rfl h_mem (by rw [sub_self, norm_zero])
        rw [add_zero, osTimeGapFactor_osTimeZIm_eq n x y_t] at h2
        have hp := pow_le_pow_left₀ (osTimePolyFactor_nonneg h_mem) h2 M_n
        rw [mul_pow, ← pow_mul] at hp
        have h_le : ‖osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i))
            (osTimeZIm n x y_t)‖ ≤ K * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
          calc _ ≤ C_n * ((osTimeGapFactor n (osTimeZIm n 0 y_t) *
                      (2 * (1 + ‖y_t‖)) ^ (n - 1)) ^ M_n * (1 + ‖x‖) ^ ((n - 1) * M_n)) :=
                h1.trans (mul_le_mul_of_nonneg_left hp hCn)
            _ = K * (1 + ‖x‖) ^ ((n - 1) * M_n) := by dsimp [K]; ring
        calc ‖osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)) (osTimeZIm n x y_t)‖ *
              ‖g x‖
            ≤ (K * (1 + ‖x‖) ^ ((n - 1) * M_n)) * ‖g x‖ :=
              mul_le_mul_of_nonneg_right h_le (norm_nonneg (g x))
          _ = K * ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖) := by ring
    _ = K * ∫ x : Fin n → Fin 4 → ℝ, (1 + ‖x‖) ^ ((n - 1) * M_n) * ‖g x‖ :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ K * schwartzPolyIntegralBound n ((n - 1) * M_n) g :=
        mul_le_mul_of_nonneg_left
          (integral_one_add_norm_pow_mul_schwartz_le n ((n - 1) * M_n) g) hK_nn

lemma hasDerivAt_osMultiTime_vladimirov_ray_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    {n : ℕ} (α : Fin n → ι) {R_b : ℝ} (hR_pos : 0 < R_b)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (y₀ d_t : Fin n → ℝ) (s : ℝ)
    (hys : y₀ + s • d_t ∈ osTimeOrderedR n) :
    let d : Fin n → Fin 4 → ℝ := fun i => euclidTimeVec (d_t i)
    HasDerivAt
      (fun τ : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) *
          (((invMinkowskiFourierCLM n).comp (SchwartzMap.smulLeftCLM ℂ g))
            (vladimirov_psi_schwartz n R_b hR_pos (zImPoint n 0 (τ • (-d))))) x)
      0 s := by
  intro d
  obtain ⟨C_n, M_n, hCn, h_bd⟩ := D_mt.growth_bound n
  obtain ⟨ρ, B_gap, hρ_pos, hB_nn, h_ball⟩ := exists_uniform_ball_in_osTimeOrderedC hys
  let neg_d_c : Fin n → Fin 4 → ℂ := fun k μ => ((-d k μ : ℝ) : ℂ)
  let d_c : Fin n → ℂ := fun i => (d_t i : ℂ)
  let z_ray : ℝ → Fin n → Fin 4 → ℂ := fun τ => zImPoint n 0 (τ • (-d))
  let ψ_ray : ℝ → SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
    fun τ => vladimirov_psi_schwartz n R_b hR_pos (z_ray τ)
  let Φ_mul : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
    (invMinkowskiFourierCLM n).comp (SchwartzMap.smulLeftCLM ℂ g)
  let F_ode : ℝ → ℂ := fun τ => ∫ x : Fin n → Fin 4 → ℝ,
    osMultiTimeTubeH hOS D_mt n α
      (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) * (Φ_mul (ψ_ray τ)) x
  change HasDerivAt F_ode 0 s
  let R₀ : ℝ := ρ / 4
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  let δ_s : ℝ := min 1 (R₀ / (‖d_t‖ + 1))
  have hδs_pos : 0 < δ_s := lt_min zero_lt_one (div_pos hR₀_pos (by positivity))
  let ys : Fin n → ℝ := y₀ + s • d_t
  let S_ys : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
    osTimeRayIntegralCLM hOS D_mt α hys
  let T_ys : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ := S_ys.comp Φ_mul
  have h1_deriv := hasDerivAt_osMultiTimeTubeH_schwartz hOS D_mt α y₀ d_t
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
  have h2_fderiv := (vladimirov_hasFDerivAt_schwartz_family n R_b hR_pos (z_ray s)
    T_ys).restrictScalars ℝ
  have h2_deriv : HasDerivAt (fun τ : ℝ => T_ys (ψ_ray τ))
      (T_ys (vladimirov_deriv_psi_schwartz n R_b hR_pos (z_ray s) (Complex.I • neg_d_c))) s :=
    h2_fderiv.comp_hasDerivAt s hz_ray_deriv
  have h_cancel : Complex.I * S_ys (schwartzDirDerivCLM n (-d) (Φ_mul (ψ_ray s))) +
      T_ys (vladimirov_deriv_psi_schwartz n R_b hR_pos (z_ray s) (Complex.I • neg_d_c)) = 0 := by
    have h_arg_eq : Complex.I • schwartzDirDerivCLM n (-d) (Φ_mul (ψ_ray s)) +
        Φ_mul (vladimirov_deriv_psi_schwartz n R_b hR_pos (z_ray s) (Complex.I • neg_d_c)) =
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
          (g p * vladimirov_psi n R_b hR_pos (z_ray s) p)) +
        g p * ((vladimirov_phase_CLM n (Complex.I • neg_d_c) p) *
          vladimirov_psi n R_b hR_pos (z_ray s) p) = 0
      have h_neg_sum : (∑ k : Fin n, minkowskiInner (p k) (-d k)) =
          -(∑ k : Fin n, minkowskiInner (p k) (d k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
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
          (g p * vladimirov_psi n R_b hR_pos (z_ray s) p)) =
          (Complex.I * (Complex.I *
            ((-((∑ k : Fin n, minkowskiInner (p k) (d k) : ℝ)) : ℝ) : ℂ))) *
            (g p * vladimirov_psi n R_b hR_pos (z_ray s) p) := by ring
      rw [h_reassoc, hI2]
      ring
    have hS := congrArg S_ys h_arg_eq
    rw [map_add, map_smul, map_zero, smul_eq_mul] at hS
    exact hS
  have h_sum_deriv : HasDerivAt
      (fun τ : ℝ => (∫ x, osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) * (Φ_mul (ψ_ray s)) x) +
        (T_ys (ψ_ray τ) - T_ys (ψ_ray s))) 0 s := by
    have h1_d : HasDerivAt
        (fun τ : ℝ => ∫ x, osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) * (Φ_mul (ψ_ray s)) x)
        (Complex.I * S_ys (schwartzDirDerivCLM n (-d) (Φ_mul (ψ_ray s)))) s := h1_deriv
    have h_add := h1_d.add (h2_deriv.sub_const (T_ys (ψ_ray s)))
    rwa [h_cancel] at h_add
  rw [hasDerivAt_iff_isLittleO] at h_sum_deriv ⊢
  simp only [smul_zero, sub_zero] at h_sum_deriv ⊢
  let cross : ℝ → ℂ := fun τ =>
    ∫ x : Fin n → Fin 4 → ℝ,
      (osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) -
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x ys)) *
        (Φ_mul (ψ_ray τ - ψ_ray s)) x
  have hτ_ord_of_lt : ∀ {τ : ℝ}, |τ - s| < δ_s → y₀ + τ • d_t ∈ osTimeOrderedR n := by
    intro τ hτ_lt k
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
      have hδ_le : δ_s ≤ R₀ / (‖d_t‖ + 1) := min_le_right _ _
      have h1 : |τ - s| * ‖d_t‖ < R₀ := by
        calc |τ - s| * ‖d_t‖ ≤ |τ - s| * (‖d_t‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < (R₀ / (‖d_t‖ + 1)) * (‖d_t‖ + 1) :=
              mul_lt_mul_of_pos_right (hτ_lt.trans_le hδ_le) (by positivity)
          _ = R₀ := div_mul_cancel₀ R₀ (by positivity)
      dsimp [R₀] at h1
      linarith
    simpa [osTimeZIm] using hw_mem k
  have h_decomp : (fun τ : ℝ => F_ode τ - F_ode s) =ᶠ[𝓝 s]
      fun τ : ℝ =>
        ((∫ x, osMultiTimeTubeH hOS D_mt n α
            (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) * (Φ_mul (ψ_ray s)) x) +
          (T_ys (ψ_ray τ) - T_ys (ψ_ray s)) -
          ((∫ x, osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x ys) * (Φ_mul (ψ_ray s)) x) +
            (T_ys (ψ_ray s) - T_ys (ψ_ray s)))) + cross τ := by
    have h_nhds : Set.Ioo (s - δ_s) (s + δ_s) ∈ 𝓝 s :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [h_nhds] with τ hτ
    have hτ_lt : |τ - s| < δ_s := abs_sub_lt_iff.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hτ_ord := hτ_ord_of_lt hτ_lt
    let S_τ := osTimeRayIntegralCLM hOS D_mt α hτ_ord
    have hFτ : F_ode τ = S_τ (Φ_mul (ψ_ray τ)) := rfl
    have hFs : F_ode s = S_ys (Φ_mul (ψ_ray s)) := rfl
    have h1_τ : (∫ x, osMultiTimeTubeH hOS D_mt n α
        (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) * (Φ_mul (ψ_ray s)) x) =
        S_τ (Φ_mul (ψ_ray s)) := rfl
    have h1_s : (∫ x, osMultiTimeTubeH hOS D_mt n α
        (fun i => spatialPart (x i)) (osTimeZIm n x ys) * (Φ_mul (ψ_ray s)) x) =
        S_ys (Φ_mul (ψ_ray s)) := rfl
    have h_cross_eq : cross τ =
        S_τ (Φ_mul (ψ_ray τ - ψ_ray s)) - S_ys (Φ_mul (ψ_ray τ - ψ_ray s)) := by
      have hi1 := integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α hτ_ord
        (Φ_mul (ψ_ray τ - ψ_ray s))
      have hi2 := integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt α hys
        (Φ_mul (ψ_ray τ - ψ_ray s))
      have h_Sτ : S_τ (Φ_mul (ψ_ray τ - ψ_ray s)) =
          ∫ x, osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i))
            (osTimeZIm n x (y₀ + τ • d_t)) * (Φ_mul (ψ_ray τ - ψ_ray s)) x := rfl
      have h_Sys : S_ys (Φ_mul (ψ_ray τ - ψ_ray s)) =
          ∫ x, osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i))
            (osTimeZIm n x ys) * (Φ_mul (ψ_ray τ - ψ_ray s)) x := rfl
      have h_cross_def : cross τ = ∫ x,
          (osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) -
            osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x ys)) *
            (Φ_mul (ψ_ray τ - ψ_ray s)) x := rfl
      rw [h_cross_def, h_Sτ, h_Sys]
      have h_sub_pt : ∀ x,
          (osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) -
            osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x ys)) *
            (Φ_mul (ψ_ray τ - ψ_ray s)) x =
          osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) *
              (Φ_mul (ψ_ray τ - ψ_ray s)) x -
            osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x ys) *
              (Φ_mul (ψ_ray τ - ψ_ray s)) x := fun x => sub_mul _ _ _
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h_sub_pt)]
      exact MeasureTheory.integral_sub hi1 hi2
    rw [hFτ, hFs, h1_τ, h1_s, h_cross_eq]
    dsimp [T_ys]
    rw [map_sub, map_sub, map_sub]
    ring
  suffices h_cross_o : cross =o[𝓝 s] fun τ : ℝ => τ - s by
    exact (h_sum_deriv.add h_cross_o).congr' h_decomp.symm EventuallyEq.rfl
  let B_H : ℝ := C_n * (B_gap * (2 * (1 + ‖ys‖ + ρ)) ^ (n - 1)) ^ M_n
  have hBH_nn : 0 ≤ B_H :=
    mul_nonneg hCn (pow_nonneg (mul_nonneg hB_nn (by positivity)) M_n)
  let K_der : ℝ := ((‖d_c‖ + 1) / R₀) * B_H
  have hK_nn : 0 ≤ K_der := by dsimp [K_der]; positivity
  let p_poly : Seminorm ℝ (SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :=
    (schwartzPolySeminorm n ((n - 1) * M_n)).comp (Φ_mul.restrictScalars ℝ).toLinearMap
  have hp_poly_fn : (p_poly : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ → ℝ) =
      fun u => schwartzPolyIntegralBound n ((n - 1) * M_n) (Φ_mul u) :=
    funext fun u => schwartzPolySeminorm_apply n ((n - 1) * M_n) (Φ_mul u)
  have hp_cont : Continuous p_poly := by
    rw [hp_poly_fn]
    exact (continuous_schwartzPolyIntegralBound n ((n - 1) * M_n)).comp Φ_mul.continuous
  obtain ⟨s_sem, C_sem, _, hp_le⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (Fin n → Fin 4 → ℝ) ℂ) p_poly hp_cont
  obtain ⟨C_q, hCq_nn, hCq_ev⟩ :=
    schwartz_finset_seminorm_quadratic n R_b hR_pos (z_ray s) s_sem
  let C_d : ℝ := (s_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
    (vladimirov_deriv_psi_schwartz n R_b hR_pos (z_ray s) (Complex.I • neg_d_c))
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
      vladimirov_deriv_psi_schwartz n R_b hR_pos (z_ray s) (z_ray τ - z_ray s)
    have h_split : ψ_ray τ - ψ_ray s = rem +
        (τ - s) •
          vladimirov_deriv_psi_schwartz n R_b hR_pos (z_ray s) (Complex.I • neg_d_c) := by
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
          vladimirov_deriv_psi_schwartz n R_b hR_pos (z_ray s) (Complex.I • neg_d_c)) =
        |τ - s| * C_d := by
      rw [map_smul_eq_mul, Real.norm_eq_abs]
    linarith
  have h_poly_le : schwartzPolyIntegralBound n ((n - 1) * M_n) (Φ_mul (ψ_ray τ - ψ_ray s)) ≤
      (C_sem : ℝ) * (C_q * ‖neg_d_c‖ ^ 2 + C_d) * |τ - s| := by
    have h1 : schwartzPolyIntegralBound n ((n - 1) * M_n) (Φ_mul (ψ_ray τ - ψ_ray s)) =
        p_poly (ψ_ray τ - ψ_ray s) := (schwartzPolySeminorm_apply n ((n - 1) * M_n) _).symm
    rw [h1]
    calc p_poly (ψ_ray τ - ψ_ray s)
        ≤ (C_sem : ℝ) * (s_sem.sup (schwartzSeminormFamily ℝ (Fin n → Fin 4 → ℝ) ℂ))
            (ψ_ray τ - ψ_ray s) := hp_le _
      _ ≤ (C_sem : ℝ) * ((C_q * ‖neg_d_c‖ ^ 2 + C_d) * |τ - s|) :=
          mul_le_mul_of_nonneg_left h_psi_lin C_sem.coe_nonneg
      _ = (C_sem : ℝ) * (C_q * ‖neg_d_c‖ ^ 2 + C_d) * |τ - s| := by ring
  have h_mvt_H : ∀ x : Fin n → Fin 4 → ℝ,
      ‖osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) -
        osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i)) (osTimeZIm n x ys)‖ ≤
        K_der * (1 + ‖x‖) ^ ((n - 1) * M_n) * |τ - s| := by
    intro x
    let a_l : ℝ := min s τ
    let b_r : ℝ := max s τ
    have h_diff_seg : ∀ r ∈ Set.Icc a_l b_r,
        HasDerivWithinAt
          (fun u : ℝ => osMultiTimeTubeH hOS D_mt n α
            (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + u • d_t)))
          (Complex.I * fderiv ℂ
            (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
            (osTimeZIm n x (y₀ + r • d_t)) d_c)
          (Set.Icc a_l b_r) r ∧
        ‖Complex.I * fderiv ℂ
          (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
          (osTimeZIm n x (y₀ + r • d_t)) d_c‖ ≤
          K_der * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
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
      have hz_lt : ‖osTimeZIm n x (y₀ + r • d_t) - osTimeZIm n x ys‖ < R₀ := by
        have h_sub_z : ‖osTimeZIm n x (y₀ + r • d_t) - osTimeZIm n x ys‖ ≤ |r - s| * ‖d_t‖ := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
          simp only [Pi.sub_apply]
          have h_eq : osTimeZIm n x (y₀ + r • d_t) i - osTimeZIm n x ys i =
              Complex.I * (((r - s) * d_t i : ℝ) : ℂ) := by
            dsimp [osTimeZIm, ys]
            push_cast
            ring
          rw [h_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (d_t i)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm d_t i) (abs_nonneg _)
        have hδ_le : δ_s ≤ R₀ / (‖d_t‖ + 1) := min_le_right _ _
        calc ‖osTimeZIm n x (y₀ + r • d_t) - osTimeZIm n x ys‖
            ≤ |r - s| * (‖d_t‖ + 1) :=
              h_sub_z.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
          _ < (R₀ / (‖d_t‖ + 1)) * (‖d_t‖ + 1) :=
              mul_lt_mul_of_pos_right (hr_lt.trans_le hδ_le) (by positivity)
          _ = R₀ := div_mul_cancel₀ R₀ (by positivity)
      have hz_mem : osTimeZIm n x (y₀ + r • d_t) ∈ osTimeOrderedC n := by
        refine (h_ball x ?_).1
        rw [Metric.mem_ball, dist_eq_norm]
        dsimp [R₀] at hz_lt
        linarith
      have hdf_zr : HasFDerivAt
          (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
          (fderiv ℂ (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
            (osTimeZIm n x (y₀ + r • d_t)))
          (osTimeZIm n x (y₀ + r • d_t)) :=
        ((differentiableOn_osMultiTimeTubeH hOS D_mt n α
          (fun i => spatialPart (x i))).differentiableAt
          ((isOpen_osTimeOrderedC n).mem_nhds hz_mem)).hasFDerivAt
      have hd_line : HasDerivAt (fun u : ℝ => osTimeZIm n x (y₀ + u • d_t))
          (Complex.I • d_c) r := by
        rw [hasDerivAt_pi]
        intro i
        have hr' : HasDerivAt (fun u : ℝ => y₀ i + u * d_t i) (d_t i) r := by
          simpa using ((hasDerivAt_id r).mul_const (d_t i)).const_add (y₀ i)
        have hc := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hr').const_mul
          Complex.I).const_add (x i 0 : ℂ)
        simpa [osTimeZIm, d_c] using hc
      have hd_H : HasDerivAt
          (fun u : ℝ => osMultiTimeTubeH hOS D_mt n α
            (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + u • d_t)))
          (Complex.I * fderiv ℂ
            (osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
            (osTimeZIm n x (y₀ + r • d_t)) d_c) r := by
        have hc := (hdf_zr.restrictScalars ℝ).comp_hasDerivAt r hd_line
        rwa [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul] at hc
      have h_sub2 : Metric.ball (osTimeZIm n x (y₀ + r • d_t)) (2 * R₀) ⊆ osTimeOrderedC n := by
        intro w hw
        rw [Metric.mem_ball, dist_eq_norm] at hw
        refine (h_ball x ?_).1
        rw [Metric.mem_ball, dist_eq_norm]
        have h_tri : ‖w - osTimeZIm n x ys‖ ≤
            ‖w - osTimeZIm n x (y₀ + r • d_t)‖ +
              ‖osTimeZIm n x (y₀ + r • d_t) - osTimeZIm n x ys‖ := by
          simpa using norm_add_le (w - osTimeZIm n x (y₀ + r • d_t))
            (osTimeZIm n x (y₀ + r • d_t) - osTimeZIm n x ys)
        dsimp [R₀] at hw hz_lt
        linarith
      have h_bd2 : ∀ w ∈ Metric.ball (osTimeZIm n x (y₀ + r • d_t)) (2 * R₀),
          ‖osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)) w‖ ≤
            B_H * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
        intro w hw
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hw_ρ : w ∈ Metric.ball (osTimeZIm n x ys) ρ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have h_tri : ‖w - osTimeZIm n x ys‖ ≤
              ‖w - osTimeZIm n x (y₀ + r • d_t)‖ +
                ‖osTimeZIm n x (y₀ + r • d_t) - osTimeZIm n x ys‖ := by
            simpa using norm_add_le (w - osTimeZIm n x (y₀ + r • d_t))
              (osTimeZIm n x (y₀ + r • d_t) - osTimeZIm n x ys)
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
      have h_fd := norm_fderiv_osTimeOrderedC_le_of_ball_bound
        (differentiableOn_osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i)))
        hR₀_pos (mul_nonneg hBH_nn (by positivity)) h_sub2 h_bd2 d_c
      refine ⟨hd_H.hasDerivWithinAt, ?_⟩
      rw [norm_mul, Complex.norm_I, one_mul]
      exact h_fd.trans_eq (by dsimp [K_der]; ring)
    have h_mvt := (convex_Icc a_l b_r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (h_diff_seg r hr).1) (fun r hr => (h_diff_seg r hr).2)
      ⟨min_le_left s τ, le_max_left s τ⟩ ⟨min_le_right s τ, le_max_right s τ⟩
    rw [Real.norm_eq_abs] at h_mvt
    exact h_mvt
  calc ‖cross τ‖
      ≤ ∫ x : Fin n → Fin 4 → ℝ,
          ‖(osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) -
            osMultiTimeTubeH hOS D_mt n α
              (fun i => spatialPart (x i)) (osTimeZIm n x ys)) *
            (Φ_mul (ψ_ray τ - ψ_ray s)) x‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ x : Fin n → Fin 4 → ℝ,
          (K_der * |τ - s|) *
            ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖(Φ_mul (ψ_ray τ - ψ_ray s)) x‖) := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_one_add_norm_pow_mul_schwartz n ((n - 1) * M_n)
            (Φ_mul (ψ_ray τ - ψ_ray s))).const_mul (K_der * |τ - s|))
          (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [norm_mul]
        calc _ ≤ (K_der * (1 + ‖x‖) ^ ((n - 1) * M_n) * |τ - s|) *
                  ‖(Φ_mul (ψ_ray τ - ψ_ray s)) x‖ :=
              mul_le_mul_of_nonneg_right (h_mvt_H x) (norm_nonneg _)
          _ = (K_der * |τ - s|) *
                ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖(Φ_mul (ψ_ray τ - ψ_ray s)) x‖) := by ring
    _ = (K_der * |τ - s|) *
          ∫ x : Fin n → Fin 4 → ℝ,
            (1 + ‖x‖) ^ ((n - 1) * M_n) * ‖(Φ_mul (ψ_ray τ - ψ_ray s)) x‖ :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (K_der * |τ - s|) *
          schwartzPolyIntegralBound n ((n - 1) * M_n) (Φ_mul (ψ_ray τ - ψ_ray s)) :=
        mul_le_mul_of_nonneg_left
          (integral_one_add_norm_pow_mul_schwartz_le n ((n - 1) * M_n)
            (Φ_mul (ψ_ray τ - ψ_ray s)))
          (mul_nonneg hK_nn (abs_nonneg _))
    _ ≤ (K_der * |τ - s|) * ((C_sem : ℝ) * (C_q * ‖neg_d_c‖ ^ 2 + C_d) * |τ - s|) :=
        mul_le_mul_of_nonneg_left h_poly_le (mul_nonneg hK_nn (abs_nonneg _))
    _ = (K_der * (C_sem : ℝ) * (C_q * ‖neg_d_c‖ ^ 2 + C_d) * |τ - s|) * ‖τ - s‖ := by
        rw [Real.norm_eq_abs]; ring
    _ ≤ c_eps * ‖τ - s‖ :=
        mul_le_mul_of_nonneg_right h_coef_lt.le (norm_nonneg _)

lemma osReconstructed_positiveEnergy_ball
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (n : ℕ) (α : Fin n → ι) {q : Fin n → Fin 4 → ℝ}
    (m : Fin n) (_hm_lt : m.val + 1 < n) (hq_neg : partial_sum_p n q m 0 < 0) :
    ∃ r_q : ℝ, 0 < r_q ∧ ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Metric.ball q r_q →
      osReconstructedVal hOS D_mt n α (invMinkowskiFourierCLM n g) = 0 := by
  let L_clm : (Fin n → Fin 4 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).comp
      (partial_sum_p_CLM n m)
  have hLq : L_clm q = partial_sum_p n q m 0 := rfl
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
  obtain ⟨C_n, M_n, hCn, h_bd⟩ := D_mt.growth_bound n
  have h_lim := tendsto_osReconstructedVal hOS D_mt n α (invMinkowskiFourierCLM n g)
  suffices h_zero_t : ∀ t : ℝ, 0 < t →
      (∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeBoundaryH hOS D_mt n α x t * (invMinkowskiFourierCLM n g) x) = 0 by
    have h_ev : (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        osMultiTimeBoundaryH hOS D_mt n α x t *
          (invMinkowskiFourierCLM n g) x) =ᶠ[𝓝[>] 0] fun _ => (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact h_zero_t t ht
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique h_lim (tendsto_const_nhds.congr' h_ev.symm)
  intro t ht
  let R_b : ℝ := ‖q‖ + r_q + 1
  have hR_pos : 0 < R_b := by dsimp [R_b]; positivity
  have hg_in_R : ∀ p ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ), ‖p‖ ≤ R_b := by
    intro p hp
    have hb := hg_supp hp
    rw [Metric.mem_ball, dist_eq_norm] at hb
    have h1 : ‖p‖ ≤ ‖p - q‖ + ‖q‖ := by simpa using norm_add_le (p - q) q
    dsimp [R_b]
    linarith
  let y₀ : Fin n → ℝ := t • osUnitTimeDir n
  let d_t : Fin n → ℝ := fun k => if k ≤ m then -1 else 0
  let d : Fin n → Fin 4 → ℝ := fun k => euclidTimeVec (d_t k)
  have hy_mem : ∀ τ : ℝ, 0 ≤ τ → y₀ + τ • d_t ∈ osTimeOrderedR n := by
    intro τ hτ k
    let i0 : Fin n := ⟨k.val, fin_sub_one_lt k⟩
    let i1 : Fin n := ⟨k.val + 1, fin_sub_one_succ_lt k⟩
    have hy0_diff : y₀ i1 - y₀ i0 = t := by
      dsimp [y₀, osUnitTimeDir, i0, i1]
      push_cast
      ring
    have hd_nn : 0 ≤ d_t i1 - d_t i0 := by
      by_cases him : i0 ≤ m
      · by_cases hi1m : i1 ≤ m
        · simp [d_t, him, hi1m]
        · simp [d_t, him, hi1m]
      · have hi1m : ¬ i1 ≤ m := fun hc =>
          him (le_trans (Fin.le_iff_val_le_val.mpr (Nat.le_succ _)) hc)
        simp [d_t, him, hi1m]
    change y₀ i0 + τ * d_t i0 < y₀ i1 + τ * d_t i1
    nlinarith
  have h_gap_le : ∀ τ : ℝ, 0 ≤ τ →
      osTimeGapFactor n (osTimeZIm n 0 (y₀ + τ • d_t)) ≤
        osTimeGapFactor n (osTimeZIm n 0 y₀) := by
    intro τ hτ
    unfold osTimeGapFactor
    refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
    · have hk := sub_pos.mpr (osTimeZIm_mem_osTimeOrderedC 0 (hy_mem τ hτ) k)
      positivity
    · refine add_le_add le_rfl ?_
      let i0 : Fin n := ⟨k.val, fin_sub_one_lt k⟩
      let i1 : Fin n := ⟨k.val + 1, fin_sub_one_succ_lt k⟩
      have hy0_pos : 0 < (osTimeZIm n 0 y₀ i1).im - (osTimeZIm n 0 y₀ i0).im :=
        sub_pos.mpr (osTimeZIm_mem_osTimeOrderedC 0 (smul_osUnitTimeDir_mem_osTimeOrderedR n ht) k)
      refine inv_anti₀ hy0_pos ?_
      have hd_nn : 0 ≤ d_t i1 - d_t i0 := by
        by_cases him : i0 ≤ m
        · by_cases hi1m : i1 ≤ m
          · simp [d_t, him, hi1m]
          · simp [d_t, him, hi1m]
        · have hi1m : ¬ i1 ≤ m := fun hc =>
            him (le_trans (Fin.le_iff_val_le_val.mpr (Nat.le_succ _)) hc)
          simp [d_t, him, hi1m]
      dsimp [osTimeZIm]
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_add, one_mul, zero_mul]
      nlinarith
  let z_ray : ℝ → Fin n → Fin 4 → ℂ := fun τ => zImPoint n 0 (τ • (-d))
  let ψ_ray : ℝ → SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
    fun τ => vladimirov_psi_schwartz n R_b hR_pos (z_ray τ)
  let Φ_mul : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
    (invMinkowskiFourierCLM n).comp (SchwartzMap.smulLeftCLM ℂ g)
  let F_ode : ℝ → ℂ := fun τ => ∫ x : Fin n → Fin 4 → ℝ,
    osMultiTimeTubeH hOS D_mt n α
      (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + τ • d_t)) * (Φ_mul (ψ_ray τ)) x
  have hd_sum : ∀ p : Fin n → Fin 4 → ℝ,
      (∑ k : Fin n, minkowskiInner (p k) (d k)) = -(L_clm p) := by
    intro p
    have h_term : ∀ k : Fin n, minkowskiInner (p k) (d k) = if k ≤ m then -(p k 0) else 0 := by
      intro k
      rw [minkowskiInner_explicit]
      by_cases hk : k ≤ m
      · simp [d, d_t, hk, euclidTimeVec]
      · simp [d, d_t, hk, euclidTimeVec]
    simp_rw [h_term]
    rw [← Finset.sum_filter, Finset.sum_neg_distrib]
    change -(∑ k ∈ Finset.univ.filter (· ≤ m), p k 0) = -(partial_sum_p n p m 0)
    simp [partial_sum_p, Finset.sum_apply]
  have hF_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt F_ode 0 s := fun s hs =>
    hasDerivAt_osMultiTime_vladimirov_ray_eq_zero hOS D_mt α hR_pos g y₀ d_t s
      (hy_mem s hs)
  have hF_const : ∀ Λ : ℝ, 0 ≤ Λ → F_ode Λ = F_ode 0 := by
    intro Λ hΛ
    have h_mvt := (convex_Icc 0 Λ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r (hr : r ∈ Set.Icc 0 Λ) => (hF_deriv r hr.1).hasDerivWithinAt)
      (fun _ _ => norm_zero.le)
      ⟨le_rfl, hΛ⟩ ⟨hΛ, le_rfl⟩
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h_mvt
    exact h_mvt
  have hF0_eq : F_ode 0 = ∫ x : Fin n → Fin 4 → ℝ,
      osMultiTimeBoundaryH hOS D_mt n α x t * (invMinkowskiFourierCLM n g) x := by
    have h_g0 : SchwartzMap.smulLeftCLM ℂ g (ψ_ray 0) = g := by
      ext p
      rw [SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth, smul_eq_mul]
      by_cases hp : p ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ)
      · have hp_R : p ∈ Metric.closedBall (0 : Fin n → Fin 4 → ℝ) R_b := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hg_in_R p hp
        change g p * (((vladimirovCutoffBump n R_b hR_pos p : ℝ) : ℂ) *
          vladimirov_kernel n (z_ray 0) p) = g p
        have h_bump1 : vladimirovCutoffBump n R_b hR_pos p = 1 :=
          (vladimirovCutoffBump n R_b hR_pos).one_of_mem_closedBall hp_R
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
    dsimp [F_ode, Φ_mul, osMultiTimeBoundaryH]
    rw [h_g0]
    congr 1
    ext x
    rw [zero_smul, add_zero]
  suffices hF_tend : Tendsto F_ode Filter.atTop (𝓝 0) by
    have h_ev_c : F_ode =ᶠ[Filter.atTop] fun _ => F_ode 0 := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with Λ hΛ
      exact hF_const Λ hΛ
    exact hF0_eq ▸ tendsto_nhds_unique (tendsto_const_nhds.congr' h_ev_c.symm) hF_tend
  let p_inv : Seminorm ℝ (SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :=
    (schwartzPolySeminorm n ((n - 1) * M_n)).comp
      ((invMinkowskiFourierCLM n).restrictScalars ℝ).toLinearMap
  have hp_inv_fn : (p_inv : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ → ℝ) =
      fun u => schwartzPolyIntegralBound n ((n - 1) * M_n) (invMinkowskiFourierCLM n u) :=
    funext fun u => schwartzPolySeminorm_apply n ((n - 1) * M_n) (invMinkowskiFourierCLM n u)
  have hp_inv_cont : Continuous p_inv := by
    rw [hp_inv_fn]
    exact (continuous_schwartzPolyIntegralBound n ((n - 1) * M_n)).comp
      (invMinkowskiFourierCLM n).continuous
  obtain ⟨s_inv, C_inv, _, hp_inv_le⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (Fin n → Fin 4 → ℝ) ℂ) p_inv
      hp_inv_cont
  let E_1 : (Fin n → Fin 4 → ℝ) → ℂ := fun v => Complex.exp ((L_clm v : ℝ) : ℂ)
  let B_sem : (ℕ × ℕ) → ℝ := fun kj =>
    R_b ^ kj.1 * ∑ i ∈ Finset.range (kj.2 + 1),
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
      · have hu_R : u ∈ Metric.closedBall (0 : Fin n → Fin 4 → ℝ) R_b := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hg_in_R u hu
        change g u * (((vladimirovCutoffBump n R_b hR_pos u : ℝ) : ℂ) *
          vladimirov_kernel n (z_ray Λ) u) = g u * E_Λ u
        have h_b1 : vladimirovCutoffBump n R_b hR_pos u = 1 :=
          (vladimirovCutoffBump n R_b hR_pos).one_of_mem_closedBall hu_R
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
    · have hp_norm : ‖p‖ ^ k_p ≤ R_b ^ k_p :=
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
        refine Finset.sum_le_sum fun i _ => ?_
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
          ≤ R_b ^ k_p * ((∑ i ∈ Finset.range (j_d + 1),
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
  have hy0_ord : y₀ ∈ osTimeOrderedR n := by simpa using hy_mem 0 le_rfl
  let K_0 : ℝ := C_n * (osTimeGapFactor n (osTimeZIm n 0 y₀) *
    (2 * (1 + ‖y₀‖ + ‖d_t‖)) ^ (n - 1)) ^ M_n
  have hK0_nn : 0 ≤ K_0 :=
    mul_nonneg hCn (pow_nonneg (mul_nonneg
      (osTimeGapFactor_nonneg (osTimeZIm_mem_osTimeOrderedC 0 hy0_ord)) (by positivity)) M_n)
  let J_eff : ℕ := J_max + (n - 1) * M_n
  let K_tot : ℝ := K_0 * (C_inv : ℝ) * C_sup
  have hK_tot_nn : 0 ≤ K_tot := mul_nonneg (mul_nonneg hK0_nn C_inv.coe_nonneg) hC_sup_nn
  have h_F_le : ∀ Λ : ℝ, 1 ≤ Λ →
      ‖F_ode Λ‖ ≤ K_tot * ((2 / δ) ^ J_eff *
        ((δ * Λ) ^ J_eff * Real.exp (-(δ * Λ)))) := by
    intro Λ hΛ1
    have hΛ0 : 0 ≤ Λ := by linarith
    have hyΛ : y₀ + Λ • d_t ∈ osTimeOrderedR n := hy_mem Λ hΛ0
    have h_gap_pow : (osTimeGapFactor n (osTimeZIm n 0 (y₀ + Λ • d_t))) ^ M_n ≤
        (osTimeGapFactor n (osTimeZIm n 0 y₀)) ^ M_n :=
      pow_le_pow_left₀
        (osTimeGapFactor_nonneg (osTimeZIm_mem_osTimeOrderedC 0 hyΛ)) (h_gap_le Λ hΛ0) M_n
    have h_yΛ_le : 1 + ‖y₀ + Λ • d_t‖ ≤ (1 + ‖y₀‖ + ‖d_t‖) * (1 + Λ) := by
      have h1 : ‖y₀ + Λ • d_t‖ ≤ ‖y₀‖ + Λ * ‖d_t‖ := by
        calc ‖y₀ + Λ • d_t‖ ≤ ‖y₀‖ + ‖Λ • d_t‖ := norm_add_le _ _
          _ = ‖y₀‖ + Λ * ‖d_t‖ := by rw [norm_smul Λ d_t, Real.norm_of_nonneg hΛ0]
      nlinarith [norm_nonneg y₀, norm_nonneg d_t]
    have h_int_bd : ‖F_ode Λ‖ ≤
        (K_0 * (1 + Λ) ^ ((n - 1) * M_n)) *
          schwartzPolyIntegralBound n ((n - 1) * M_n) (Φ_mul (ψ_ray Λ)) := by
      calc ‖F_ode Λ‖
          ≤ ∫ x : Fin n → Fin 4 → ℝ,
              ‖osMultiTimeTubeH hOS D_mt n α
                (fun i => spatialPart (x i)) (osTimeZIm n x (y₀ + Λ • d_t)) *
                (Φ_mul (ψ_ray Λ)) x‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x : Fin n → Fin 4 → ℝ,
              (K_0 * (1 + Λ) ^ ((n - 1) * M_n)) *
                ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖(Φ_mul (ψ_ray Λ)) x‖) := by
            refine MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((integrable_one_add_norm_pow_mul_schwartz n ((n - 1) * M_n)
                (Φ_mul (ψ_ray Λ))).const_mul (K_0 * (1 + Λ) ^ ((n - 1) * M_n)))
              (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            rw [norm_mul]
            have h_mem := osTimeZIm_mem_osTimeOrderedC x hyΛ
            have h1 := norm_osMultiTimeTubeH_le hOS D_mt h_bd α
              (fun i => spatialPart (x i)) h_mem
            have h2 := osTimePolyFactor_le_of_ball x (y₀ + Λ • d_t) le_rfl h_mem
              (by rw [sub_self, norm_zero])
            rw [add_zero, osTimeGapFactor_osTimeZIm_eq n x _] at h2
            have hp := pow_le_pow_left₀ (osTimePolyFactor_nonneg h_mem) h2 M_n
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp
            have hy_pow : (2 * (1 + ‖y₀ + Λ • d_t‖)) ^ ((n - 1) * M_n) ≤
                (2 * (1 + ‖y₀‖ + ‖d_t‖)) ^ ((n - 1) * M_n) * (1 + Λ) ^ ((n - 1) * M_n) := by
              have hb : 2 * (1 + ‖y₀ + Λ • d_t‖) ≤ (2 * (1 + ‖y₀‖ + ‖d_t‖)) * (1 + Λ) := by
                linarith
              exact (pow_le_pow_left₀ (by positivity) hb _).trans_eq (mul_pow _ _ _)
            have h_mul : (osTimeGapFactor n (osTimeZIm n 0 (y₀ + Λ • d_t))) ^ M_n *
                  (2 * (1 + ‖y₀ + Λ • d_t‖)) ^ ((n - 1) * M_n) ≤
                (osTimeGapFactor n (osTimeZIm n 0 y₀) *
                  (2 * (1 + ‖y₀‖ + ‖d_t‖)) ^ (n - 1)) ^ M_n * (1 + Λ) ^ ((n - 1) * M_n) := by
              have h_rhs :
                  (osTimeGapFactor n (osTimeZIm n 0 y₀) *
                    (2 * (1 + ‖y₀‖ + ‖d_t‖)) ^ (n - 1)) ^ M_n * (1 + Λ) ^ ((n - 1) * M_n) =
                  (osTimeGapFactor n (osTimeZIm n 0 y₀)) ^ M_n *
                    ((2 * (1 + ‖y₀‖ + ‖d_t‖)) ^ ((n - 1) * M_n) * (1 + Λ) ^ ((n - 1) * M_n)) := by
                rw [mul_pow, ← pow_mul, mul_assoc]
              rw [h_rhs]
              exact mul_le_mul h_gap_pow hy_pow (by positivity)
                (pow_nonneg (osTimeGapFactor_nonneg (osTimeZIm_mem_osTimeOrderedC 0 hy0_ord)) M_n)
            have h_le : ‖osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i))
                (osTimeZIm n x (y₀ + Λ • d_t))‖ ≤
                (K_0 * (1 + Λ) ^ ((n - 1) * M_n)) * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
              calc _ ≤ C_n * (((osTimeGapFactor n (osTimeZIm n 0 y₀) *
                          (2 * (1 + ‖y₀‖ + ‖d_t‖)) ^ (n - 1)) ^ M_n *
                          (1 + Λ) ^ ((n - 1) * M_n)) * (1 + ‖x‖) ^ ((n - 1) * M_n)) :=
                    h1.trans (mul_le_mul_of_nonneg_left
                      (hp.trans (mul_le_mul_of_nonneg_right h_mul (by positivity))) hCn)
                _ = (K_0 * (1 + Λ) ^ ((n - 1) * M_n)) * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
                    dsimp [K_0]; ring
            calc ‖osMultiTimeTubeH hOS D_mt n α (fun i => spatialPart (x i))
                    (osTimeZIm n x (y₀ + Λ • d_t))‖ * ‖(Φ_mul (ψ_ray Λ)) x‖
                ≤ ((K_0 * (1 + Λ) ^ ((n - 1) * M_n)) * (1 + ‖x‖) ^ ((n - 1) * M_n)) *
                    ‖(Φ_mul (ψ_ray Λ)) x‖ :=
                  mul_le_mul_of_nonneg_right h_le (norm_nonneg _)
              _ = (K_0 * (1 + Λ) ^ ((n - 1) * M_n)) *
                    ((1 + ‖x‖) ^ ((n - 1) * M_n) * ‖(Φ_mul (ψ_ray Λ)) x‖) := by ring
        _ = (K_0 * (1 + Λ) ^ ((n - 1) * M_n)) *
              ∫ x : Fin n → Fin 4 → ℝ,
                (1 + ‖x‖) ^ ((n - 1) * M_n) * ‖(Φ_mul (ψ_ray Λ)) x‖ :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (K_0 * (1 + Λ) ^ ((n - 1) * M_n)) *
              schwartzPolyIntegralBound n ((n - 1) * M_n) (Φ_mul (ψ_ray Λ)) :=
            mul_le_mul_of_nonneg_left
              (integral_one_add_norm_pow_mul_schwartz_le n ((n - 1) * M_n) (Φ_mul (ψ_ray Λ)))
              (mul_nonneg hK0_nn (by positivity))
    have h_pinv : schwartzPolyIntegralBound n ((n - 1) * M_n) (Φ_mul (ψ_ray Λ)) ≤
        (C_inv : ℝ) * (C_sup * (1 + Λ) ^ J_max * Real.exp (-δ * Λ)) := by
      have h1 : schwartzPolyIntegralBound n ((n - 1) * M_n) (Φ_mul (ψ_ray Λ)) =
          p_inv (SchwartzMap.smulLeftCLM ℂ g (ψ_ray Λ)) :=
        (schwartzPolySeminorm_apply n ((n - 1) * M_n) (Φ_mul (ψ_ray Λ))).symm
      rw [h1]
      exact (hp_inv_le _).trans (mul_le_mul_of_nonneg_left (h_sup_le Λ hΛ0) C_inv.coe_nonneg)
    have h_1add : 1 + Λ ≤ (2 / δ) * (δ * Λ) := by
      have h2 : (2 / δ) * (δ * Λ) = 2 * Λ := by field_simp [hδ_pos.ne']
      linarith
    have h_pow_J : (1 + Λ) ^ J_eff ≤ (2 / δ) ^ J_eff * (δ * Λ) ^ J_eff :=
      (pow_le_pow_left₀ (by positivity) h_1add J_eff).trans_eq (mul_pow _ _ _)
    have h_neg_mul : -δ * Λ = -(δ * Λ) := by ring
    calc ‖F_ode Λ‖
        ≤ (K_0 * (1 + Λ) ^ ((n - 1) * M_n)) *
            ((C_inv : ℝ) * (C_sup * (1 + Λ) ^ J_max * Real.exp (-δ * Λ))) :=
          h_int_bd.trans (mul_le_mul_of_nonneg_left h_pinv (mul_nonneg hK0_nn (by positivity)))
      _ = K_tot * ((1 + Λ) ^ J_eff * Real.exp (-(δ * Λ))) := by
          rw [h_neg_mul]; dsimp [K_tot, J_eff]; rw [pow_add]; ring
      _ ≤ K_tot * (((2 / δ) ^ J_eff * (δ * Λ) ^ J_eff) * Real.exp (-(δ * Λ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h_pow_J (Real.exp_nonneg _)) hK_tot_nn
      _ = K_tot * ((2 / δ) ^ J_eff * ((δ * Λ) ^ J_eff * Real.exp (-(δ * Λ)))) := by ring
  have h_exp_lim : Tendsto
      (fun Λ : ℝ => K_tot * ((2 / δ) ^ J_eff *
        ((δ * Λ) ^ J_eff * Real.exp (-(δ * Λ)))))
      Filter.atTop (𝓝 0) := by
    have h_u := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero J_eff).comp
      (Filter.tendsto_id.const_mul_atTop hδ_pos)
    simpa using (h_u.const_mul ((2 / δ) ^ J_eff)).const_mul K_tot
  refine squeeze_zero_norm' ?_ h_exp_lim
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with Λ hΛ
  exact h_F_le Λ hΛ

lemma schwartzLorentzCLM_invMinkowskiFourierCLM (n : ℕ) (A : SL2C)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    schwartzLorentzCLM n A (invMinkowskiFourierCLM n g) =
      invMinkowskiFourierCLM n (schwartzLorentzCLM n A g) := by
  apply minkowskiFourier_injective
  intro p
  have hinv : A⁻¹⁻¹ = A := inv_inv A
  conv_lhs => rw [← hinv]
  rw [minkowskiFourier_schwartzLorentzCLM_n, hinv,
      minkowskiFourier_invMinkowskiFourierCLM_all,
      minkowskiFourier_invMinkowskiFourierCLM_all]
  rfl

theorem osReconstructed_spectrumCondition_of_poincare
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (hP : PoincareCovariant R (osReconstructedWightmanFamily_of_data hOS D_mt)) :
    SpectrumCondition (osReconstructedWightmanFamily_of_data hOS D_mt) := by
  let W := osReconstructedWightmanFamily_of_data hOS D_mt
  have hW_trans : WightmanTranslationInvariant W :=
    osReconstructed_translationInvariant hOS D_mt
  rw [spectrumCondition_iff_tsupport]
  intro n α f h_disj
  let g_full : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := minkowskiFourierCLM n f
  have hf_eq : f = invMinkowskiFourierCLM n g_full :=
    (invMinkowskiFourierCLM_minkowskiFourierCLM n f).symm
  have h_loc_ball : ∀ q : Fin n → Fin 4 → ℝ, q ∉ spectralRegion n →
      ∃ r_q : ℝ, 0 < r_q ∧ ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
        tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Metric.ball q r_q →
        W n α (invMinkowskiFourierCLM n g) = 0 := by
    intro q hq_not
    by_cases h_sum : ∑ i : Fin n, q i = 0
    · have h_ex : ∃ m : Fin n, partial_sum_p n q m ∉ closure forward_light_cone := by
        by_contra h_all
        push Not at h_all
        exact hq_not ⟨h_sum, h_all⟩
      obtain ⟨m, hq_cone⟩ := h_ex
      have hm_lt : m.val + 1 < n := by
        by_contra h_ge
        push Not at h_ge
        have h_all : Finset.univ.filter (fun i : Fin n => i ≤ m) = Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Fin.le_iff_val_le_val.mpr (by have := i.isLt; omega)
        have h_eq0 : partial_sum_p n q m = 0 := by
          dsimp [partial_sum_p]
          rw [h_all, h_sum]
        apply hq_cone
        rw [h_eq0, closure_forward_light_cone_eq]
        exact ⟨le_rfl, by simp [minkowskiInner_explicit]⟩
      obtain ⟨w, hw_cone, hw_neg⟩ := exists_cone_sep_of_notMem_closure hq_cone
      obtain ⟨t_w, ht_w, P, hP_ut⟩ := exists_sl2c_mulVec_unit_time_vector hw_cone
      let q' : Fin n → Fin 4 → ℝ := lorentzEquiv n P⁻¹ q
      have h_ps_q' : partial_sum_p n q' m =
          (lorentzOfSL2C P⁻¹).mulVec (partial_sum_p n q m) := by
        change (∑ i ∈ Finset.univ.filter (· ≤ m), (lorentzOfSL2C P⁻¹).mulVec (q i)) =
          (lorentzOfSL2C P⁻¹).mulVec (∑ i ∈ Finset.univ.filter (· ≤ m), q i)
        rw [Matrix.mulVec_sum]
      have hq'_neg : partial_sum_p n q' m 0 < 0 := by
        have h_ut_in : minkowskiInner (partial_sum_p n q' m) unit_time_vector =
            partial_sum_p n q' m 0 := by
          rw [minkowskiInner_explicit]
          simp [unit_time_vector]
        have h_pair := minkowskiInner_lorentz_pair P (partial_sum_p n q m) (t_w • unit_time_vector)
        rw [hP_ut, ← h_ps_q', minkowskiInner_smul_right, h_ut_in] at h_pair
        nlinarith [hw_neg, ht_w]
      have h_pe_β : ∀ β : Fin n → ι, ∃ r_b : ℝ, 0 < r_b ∧
          ∀ u : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
            tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Metric.ball q' r_b →
            W n β (invMinkowskiFourierCLM n u) = 0 :=
        fun β => osReconstructed_positiveEnergy_ball hOS D_mt n β m hm_lt hq'_neg
      let r' : ℝ := (Finset.univ : Finset (Fin n → ι)).inf'
        ⟨α, Finset.mem_univ α⟩ (fun β => (h_pe_β β).choose)
      have hr'_pos : 0 < r' :=
        (Finset.lt_inf'_iff _).mpr (fun β _ => (h_pe_β β).choose_spec.1)
      obtain ⟨r_q, hrq_pos, hrq_map⟩ := Metric.continuousAt_iff.mp
        (lorentzEquiv n P⁻¹).continuous.continuousAt r' hr'_pos
      refine ⟨r_q, hrq_pos, fun g hg_supp => ?_⟩
      let u := schwartzLorentzCLM n P g
      have hu_supp : tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Metric.ball q' r' := by
        let h_homeo := (lorentzEquiv n P⁻¹).toHomeomorph
        have h_cl_eq : closure (Function.support (u : (Fin n → Fin 4 → ℝ) → ℂ)) =
            h_homeo '' tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) := by
          have h_s_eq : Function.support (u : (Fin n → Fin 4 → ℝ) → ℂ) =
              h_homeo '' Function.support (g : (Fin n → Fin 4 → ℝ) → ℂ) := by
            ext p
            simp only [Function.mem_support, Set.mem_image]
            constructor
            · intro hp
              refine ⟨lorentzEquiv n P p, hp, funext fun i => ?_⟩
              change (lorentzOfSL2C P⁻¹).mulVec ((lorentzOfSL2C P).mulVec (p i)) = p i
              rw [Matrix.mulVec_mulVec, ← lorentzOfSL2C_mul, inv_mul_cancel,
                  lorentzOfSL2C_one, Matrix.one_mulVec]
            · rintro ⟨y, hy, rfl⟩
              have h_py : lorentzEquiv n P (h_homeo y) = y := funext fun i => by
                change (lorentzOfSL2C P).mulVec ((lorentzOfSL2C P⁻¹).mulVec (y i)) = y i
                rw [Matrix.mulVec_mulVec, ← lorentzOfSL2C_mul, mul_inv_cancel,
                    lorentzOfSL2C_one, Matrix.one_mulVec]
              change g (lorentzEquiv n P (h_homeo y)) ≠ 0
              rwa [h_py]
          rw [h_s_eq, ← h_homeo.image_closure]
          rfl
        change closure (Function.support (u : (Fin n → Fin 4 → ℝ) → ℂ)) ⊆ Metric.ball q' r'
        rw [h_cl_eq]
        rintro _ ⟨y, hy_ts, rfl⟩
        exact hrq_map (hg_supp hy_ts)
      have hg_lorentz : invMinkowskiFourierCLM n g =
          schwartzLorentzCLM n P⁻¹ (invMinkowskiFourierCLM n u) := by
        rw [schwartzLorentzCLM_invMinkowskiFourierCLM]
        congr 1
        ext x
        dsimp [u]
        rw [schwartzLorentzCLM_apply, schwartzLorentzCLM_apply]
        congr 1
        ext i
        rw [Matrix.mulVec_mulVec, ← lorentzOfSL2C_mul, mul_inv_cancel, lorentzOfSL2C_one,
            Matrix.one_mulVec]
      rw [hg_lorentz, wightman_lorentz_cov R W hP n P (invMinkowskiFourierCLM n u) α]
      refine Finset.sum_eq_zero (fun β _ => ?_)
      have hβ_le : r' ≤ (h_pe_β β).choose := Finset.inf'_le _ (Finset.mem_univ β)
      have h0 := (h_pe_β β).choose_spec.2 u (hu_supp.trans (Metric.ball_subset_ball hβ_le))
      change _ * W n β (invMinkowskiFourierCLM n u) = 0
      rw [h0, mul_zero]
    · obtain ⟨r_q, hrq_pos, hrq⟩ := exists_div_exp_sub_one_schwartz n h_sum
      refine ⟨r_q, hrq_pos, fun g hg => ?_⟩
      obtain ⟨a, h, hh_eq⟩ := hrq g hg
      rw [hh_eq, map_sub]
      have h_tr := hW_trans n α a (invMinkowskiFourierCLM n h)
        (schwartzDiagTranslateN n a (invMinkowskiFourierCLM n h))
        (schwartzDiagTranslateN_shift n a (invMinkowskiFourierCLM n h))
      exact sub_eq_zero.mpr h_tr
  have h_compact : ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      HasCompactSupport (g : (Fin n → Fin 4 → ℝ) → ℂ) →
      Disjoint (tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ)) (spectralRegion n) →
      W n α (invMinkowskiFourierCLM n g) = 0 := by
    intro g hg_comp hg_disj
    let K := tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ)
    have hK_comp : IsCompact K := hg_comp
    have hK_not : ∀ q ∈ K, q ∉ spectralRegion n :=
      fun q hqK hqS => Set.disjoint_left.mp hg_disj hqK hqS
    let r_fn : K → ℝ := fun q => (h_loc_ball q.1 (hK_not q.1 q.2)).choose
    have hr_pos : ∀ q : K, 0 < r_fn q :=
      fun q => (h_loc_ball q.1 (hK_not q.1 q.2)).choose_spec.1
    have hr_van : ∀ (q : K) (u : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
        tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Metric.ball q.1 (r_fn q) →
        W n α (invMinkowskiFourierCLM n u) = 0 :=
      fun q => (h_loc_ball q.1 (hK_not q.1 q.2)).choose_spec.2
    have h_cov : K ⊆ ⋃ q : K, Metric.ball q.1 (r_fn q / 3) := by
      intro p hp
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (by linarith [hr_pos ⟨p, hp⟩])⟩
    obtain ⟨t_fin, ht_cov⟩ := hK_comp.elim_finite_subcover
      (fun q : K => Metric.ball q.1 (r_fn q / 3))
      (fun _ => Metric.isOpen_ball) h_cov
    suffices h_ind : ∀ (S : Finset K) (u : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
        tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
          (⋃ q ∈ S, Metric.ball q.1 (r_fn q / 3)) →
        W n α (invMinkowskiFourierCLM n u) = 0 from h_ind t_fin g ht_cov
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u hu
      have hu0 : u = 0 := by
        ext p
        by_contra hne
        have hp_mem : p ∈ tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) :=
          subset_tsupport _ (Function.mem_support.mpr hne)
        have hp_emp := hu hp_mem
        simp at hp_emp
      rw [hu0, map_zero, map_zero]
    | @insert q₀ S hq₀ ih =>
      intro u hu
      let b : ContDiffBump q₀.1 :=
        { rIn := r_fn q₀ / 3
          rOut := r_fn q₀ / 2
          rIn_pos := by linarith [hr_pos q₀]
          rIn_lt_rOut := by linarith [hr_pos q₀] }
      let b_c : (Fin n → Fin 4 → ℝ) → ℂ := fun p => (b p : ℂ)
      have hb_comp : HasCompactSupport b_c :=
        b.hasCompactSupport.comp_left Complex.ofReal_zero
      have hb_sm : ContDiff ℝ (⊤ : ℕ∞) b_c :=
        Complex.ofRealCLM.contDiff.comp b.contDiff
      let b_sch : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := hb_comp.toSchwartzMap hb_sm
      let u₁ : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := SchwartzMap.smulLeftCLM ℂ b_sch u
      let u₂ : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := u - u₁
      have hu_decomp : u = u₁ + u₂ := (add_sub_cancel u₁ u).symm
      have hu₁_supp : tsupport (u₁ : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
          Metric.ball q₀.1 (r_fn q₀) := by
        have h1 : tsupport (u₁ : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
            tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) ∩
              tsupport (b_sch : (Fin n → Fin 4 → ℝ) → ℂ) :=
          SchwartzMap.tsupport_smulLeftCLM_subset b_sch u
        intro p hp
        have hp_b : p ∈ tsupport b_c := (h1 hp).2
        have h_b_sub : Function.support b_c ⊆ Metric.closedBall q₀.1 (r_fn q₀ / 2) := by
          intro x hx
          rw [Function.mem_support] at hx
          by_contra hx_out
          rw [Metric.mem_closedBall, not_le] at hx_out
          have hb0 : b x = 0 := b.zero_of_le_dist hx_out.le
          exact hx (by dsimp [b_c]; rw [hb0, Complex.ofReal_zero])
        have hp_cb : p ∈ Metric.closedBall q₀.1 (r_fn q₀ / 2) :=
          closure_minimal h_b_sub Metric.isClosed_closedBall hp_b
        exact Metric.closedBall_subset_ball (by linarith [hr_pos q₀]) hp_cb
      have hu₂_supp : tsupport (u₂ : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
          ⋃ q ∈ S, Metric.ball q.1 (r_fn q / 3) := by
        have h_supp_u2 : Function.support (u₂ : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
            tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) \
              Metric.ball q₀.1 (r_fn q₀ / 3) := by
          intro p hp
          rw [Function.mem_support] at hp
          refine ⟨?_, ?_⟩
          · by_contra h_not
            have hu0 : u p = 0 := by
              by_contra hne
              exact h_not (subset_tsupport _ (Function.mem_support.mpr hne))
            have hu10 : u₁ p = 0 := by
              dsimp [u₁]
              rw [SchwartzMap.smulLeftCLM_apply_apply b_sch.hasTemperateGrowth,
                smul_eq_mul, hu0, mul_zero]
            exact hp (by dsimp [u₂]; rw [_root_.sub_apply, hu0, hu10, sub_zero])
          · intro hp_in
            have hb1 : b p = 1 :=
              b.one_of_mem_closedBall (Metric.ball_subset_closedBall hp_in)
            have hu1_eq : u₁ p = u p := by
              dsimp [u₁]
              rw [SchwartzMap.smulLeftCLM_apply_apply b_sch.hasTemperateGrowth, smul_eq_mul]
              change (b p : ℂ) * u p = u p
              rw [hb1, Complex.ofReal_one, one_mul]
            exact hp (by dsimp [u₂]; rw [_root_.sub_apply, hu1_eq, sub_self])
        have h_closed_diff : IsClosed (tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) \
            Metric.ball q₀.1 (r_fn q₀ / 3)) :=
          (isClosed_tsupport _).sdiff Metric.isOpen_ball
        intro p hp
        obtain ⟨hp_u, hp_not_q0⟩ := closure_minimal h_supp_u2 h_closed_diff hp
        have hp_ins := hu hp_u
        rw [Finset.set_biUnion_insert, Set.mem_union] at hp_ins
        rcases hp_ins with hp_q0 | hp_S
        · exact False.elim (hp_not_q0 hp_q0)
        · exact hp_S
      rw [hu_decomp, map_add, map_add, hr_van q₀ u₁ hu₁_supp, ih u₂ hu₂_supp, add_zero]
  rw [hf_eq]
  have h_seq_tend : Tendsto
      (fun k : ℕ => W n α (invMinkowskiFourierCLM n (schwartzCutoffSeq n g_full k)))
      Filter.atTop (𝓝 (W n α (invMinkowskiFourierCLM n g_full))) :=
    ((W n α).continuous.comp (invMinkowskiFourierCLM n).continuous).tendsto g_full |>.comp
      (schwartzCutoffSeq_tendsto n g_full)
  have h_seq_zero : ∀ k : ℕ,
      W n α (invMinkowskiFourierCLM n (schwartzCutoffSeq n g_full k)) = 0 := by
    intro k
    refine h_compact (schwartzCutoffSeq n g_full k)
      (schwartzCutoffSeq_hasCompactSupport n g_full k) ?_
    have h_sub : tsupport (schwartzCutoffSeq n g_full k : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
        tsupport (g_full : (Fin n → Fin 4 → ℝ) → ℂ) := by
      refine closure_minimal ?_ (isClosed_tsupport _)
      intro p hp
      rw [Function.mem_support, schwartzCutoffSeq_apply] at hp
      exact subset_tsupport _ (Function.mem_support.mpr fun hg0 => hp (by rw [hg0, mul_zero]))
    exact Set.disjoint_of_subset_left h_sub h_disj
  have h_ev0 : (fun k : ℕ => W n α (invMinkowskiFourierCLM n (schwartzCutoffSeq n g_full k))) =
      fun _ => (0 : ℂ) := funext h_seq_zero
  exact tendsto_nhds_unique h_seq_tend (h_ev0 ▸ tendsto_const_nhds)

lemma seminorm_zero_schwartzTranslateN_le (n k : ℕ) (v0 : Fin n → Fin 4 → ℝ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    SchwartzMap.seminorm ℝ k 0 (schwartzTranslateN n v0 g) ≤
      (2 * (1 + ‖v0‖)) ^ k *
        (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ k 0 g) := by
  refine SchwartzMap.seminorm_le_bound ℝ k 0 _
    (mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
    (fun x => ?_)
  rw [norm_iteratedFDeriv_zero]
  change ‖x‖ ^ k * ‖g (x - v0)‖ ≤ _
  let u := x - v0
  have hx_le : ‖x‖ ≤ (1 + ‖v0‖) * (1 + ‖u‖) := by
    have hx_eq : x = u + v0 := by simp [u]
    have h1 : ‖x‖ ≤ ‖u‖ + ‖v0‖ := hx_eq ▸ norm_add_le u v0
    nlinarith [norm_nonneg u, norm_nonneg v0]
  have hx_pow : ‖x‖ ^ k ≤ (2 * (1 + ‖v0‖)) ^ k * (‖u‖ ^ 0 + ‖u‖ ^ k) := by
    calc ‖x‖ ^ k
        ≤ ((1 + ‖v0‖) * (1 + ‖u‖)) ^ k := pow_le_pow_left₀ (norm_nonneg x) hx_le k
      _ = (1 + ‖v0‖) ^ k * (1 + ‖u‖) ^ k := mul_pow _ _ k
      _ ≤ (1 + ‖v0‖) ^ k * ((2 : ℝ) ^ k * (‖u‖ ^ 0 + ‖u‖ ^ k)) :=
          mul_le_mul_of_nonneg_left (one_add_norm_pow_le_two_pow_mul k u) (by positivity)
      _ = (2 * (1 + ‖v0‖)) ^ k * (‖u‖ ^ 0 + ‖u‖ ^ k) := by rw [mul_pow]; ring
  have hu0 : ‖u‖ ^ 0 * ‖g u‖ ≤ SchwartzMap.seminorm ℝ 0 0 g := by
    simpa [norm_iteratedFDeriv_zero] using g.le_seminorm ℝ 0 0 u
  have huk : ‖u‖ ^ k * ‖g u‖ ≤ SchwartzMap.seminorm ℝ k 0 g := by
    simpa [norm_iteratedFDeriv_zero] using g.le_seminorm ℝ k 0 u
  calc ‖x‖ ^ k * ‖g u‖
      ≤ ((2 * (1 + ‖v0‖)) ^ k * (‖u‖ ^ 0 + ‖u‖ ^ k)) * ‖g u‖ :=
        mul_le_mul_of_nonneg_right hx_pow (norm_nonneg _)
    _ = (2 * (1 + ‖v0‖)) ^ k * (‖u‖ ^ 0 * ‖g u‖ + ‖u‖ ^ k * ‖g u‖) := by ring
    _ ≤ (2 * (1 + ‖v0‖)) ^ k *
          (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ k 0 g) :=
        mul_le_mul_of_nonneg_left (add_le_add hu0 huk) (by positivity)

lemma schwartzPolyIntegralBound_schwartzTranslateN_le (n M : ℕ)
    {v0 : Fin n → Fin 4 → ℝ} {B : ℝ} (hB_nn : 0 ≤ B) (hv0 : ‖v0‖ ≤ B)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    let P := (volume : Measure (Fin n → Fin 4 → ℝ)).integrablePower
    schwartzPolyIntegralBound n M (schwartzTranslateN n v0 g) ≤
      (2 * (1 + B)) ^ (M + P) * 6 * schwartzPolyWeightConst n M *
        (SchwartzMap.seminorm ℝ 0 0 g +
          SchwartzMap.seminorm ℝ P 0 g +
          SchwartzMap.seminorm ℝ (M + P) 0 g) := by
  intro P
  have hc_ge1 : 1 ≤ 2 * (1 + B) := by linarith
  have hv_le : 2 * (1 + ‖v0‖) ≤ 2 * (1 + B) := by linarith
  have hs0 : SchwartzMap.seminorm ℝ 0 0 (schwartzTranslateN n v0 g) ≤
      2 * SchwartzMap.seminorm ℝ 0 0 g := by
    have h1 := seminorm_zero_schwartzTranslateN_le n 0 v0 g
    linarith
  have hsP : SchwartzMap.seminorm ℝ P 0 (schwartzTranslateN n v0 g) ≤
      (2 * (1 + B)) ^ P *
        (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ P 0 g) := by
    have h1 := seminorm_zero_schwartzTranslateN_le n P v0 g
    have h2 : (2 * (1 + ‖v0‖)) ^ P ≤ (2 * (1 + B)) ^ P :=
      pow_le_pow_left₀ (by positivity) hv_le P
    exact h1.trans (mul_le_mul_of_nonneg_right h2
      (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
  have hsMP : SchwartzMap.seminorm ℝ (M + P) 0 (schwartzTranslateN n v0 g) ≤
      (2 * (1 + B)) ^ (M + P) *
        (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ (M + P) 0 g) := by
    have h1 := seminorm_zero_schwartzTranslateN_le n (M + P) v0 g
    have h2 : (2 * (1 + ‖v0‖)) ^ (M + P) ≤ (2 * (1 + B)) ^ (M + P) :=
      pow_le_pow_left₀ (by positivity) hv_le (M + P)
    exact h1.trans (mul_le_mul_of_nonneg_right h2
      (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
  have hpow0 : (1 : ℝ) ≤ (2 * (1 + B)) ^ (M + P) := one_le_pow₀ hc_ge1
  have hpowP : (2 * (1 + B)) ^ P ≤ (2 * (1 + B)) ^ (M + P) :=
    pow_le_pow_right₀ hc_ge1 (Nat.le_add_left P M)
  have h_a0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 g := apply_nonneg _ _
  have h_aP : 0 ≤ SchwartzMap.seminorm ℝ P 0 g := apply_nonneg _ _
  have h_aMP : 0 ≤ SchwartzMap.seminorm ℝ (M + P) 0 g := apply_nonneg _ _
  unfold schwartzPolyIntegralBound
  dsimp only
  have h_inner : 2 * SchwartzMap.seminorm ℝ 0 0 (schwartzTranslateN n v0 g) +
      SchwartzMap.seminorm ℝ P 0 (schwartzTranslateN n v0 g) +
      SchwartzMap.seminorm ℝ (M + P) 0 (schwartzTranslateN n v0 g) ≤
      (2 * (1 + B)) ^ (M + P) * 6 *
        (SchwartzMap.seminorm ℝ 0 0 g +
          SchwartzMap.seminorm ℝ P 0 g +
          SchwartzMap.seminorm ℝ (M + P) 0 g) := by
    nlinarith
  calc schwartzPolyWeightConst n M *
        (2 * SchwartzMap.seminorm ℝ 0 0 (schwartzTranslateN n v0 g) +
          SchwartzMap.seminorm ℝ P 0 (schwartzTranslateN n v0 g) +
          SchwartzMap.seminorm ℝ (M + P) 0 (schwartzTranslateN n v0 g))
      ≤ schwartzPolyWeightConst n M *
          ((2 * (1 + B)) ^ (M + P) * 6 *
            (SchwartzMap.seminorm ℝ 0 0 g +
              SchwartzMap.seminorm ℝ P 0 g +
              SchwartzMap.seminorm ℝ (M + P) 0 g)) :=
        mul_le_mul_of_nonneg_left h_inner (schwartzPolyWeightConst_nonneg n M)
    _ = (2 * (1 + B)) ^ (M + P) * 6 * schwartzPolyWeightConst n M *
          (SchwartzMap.seminorm ℝ 0 0 g +
            SchwartzMap.seminorm ℝ P 0 g +
            SchwartzMap.seminorm ℝ (M + P) 0 g) := by ring

lemma schwartzDirDerivCLM_schwartzTranslateN (n : ℕ) (d v0 : Fin n → Fin 4 → ℝ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    schwartzDirDerivCLM n d (schwartzTranslateN n v0 g) =
      schwartzTranslateN n v0 (schwartzDirDerivCLM n d g) := by
  ext x
  change fderiv ℝ (fun y : Fin n → Fin 4 → ℝ => g (y - v0)) x d = fderiv ℝ g (x - v0) d
  have hd : HasFDerivAt (fun y : Fin n → Fin 4 → ℝ => g (y - v0))
      ((fderiv ℝ g (x - v0)).comp (ContinuousLinearMap.id ℝ _ - 0)) x :=
    g.differentiableAt.hasFDerivAt.comp x ((hasFDerivAt_id x).sub (hasFDerivAt_const v0 x))
  rw [hd.fderiv]
  simp

lemma schwartzDirDerivCLM_iter_schwartzTranslateN (n : ℕ) (d v0 : Fin n → Fin 4 → ℝ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (j : ℕ) :
    ((schwartzDirDerivCLM n d)^[j]) (schwartzTranslateN n v0 g) =
      schwartzTranslateN n v0 (((schwartzDirDerivCLM n d)^[j]) g) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, schwartzDirDerivCLM_schwartzTranslateN,
        Function.iterate_succ_apply']

lemma norm_sub_tubeRayIterIntegral_limit_le {n M N_H : ℕ}
    {H : (Fin n → Fin 4 → ℂ) → ℂ} (h_ana : AnalyticOn ℂ H (forward_tube_n n))
    {C_H : ℝ} (hCH : 0 ≤ C_H)
    (h_bd : ∀ z ∈ forward_tube_n n,
      ‖H z‖ ≤ C_H * (1 + ‖z‖) ^ M * (tubeGapFactor n z) ^ N_H)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) {w : ℂ}
    (hw : Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, H (tubeBoundaryLine n x v t) * f x)
      (𝓝[>] 0) (𝓝 w))
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    ‖(∫ x : Fin n → Fin 4 → ℝ, H (tubeBoundaryLine n x v t) * f x) - w‖ ≤
      Distribution.odeLipschitzBound ((n - 1) * N_H) (tubeRayCoeff n M N_H C_H v f) * t := by
  let L_lip : ℝ := Distribution.odeLipschitzBound ((n - 1) * N_H) (tubeRayCoeff n M N_H C_H v f)
  have h_lip := lipschitz_tubeRayIterIntegral_zero h_ana hCH h_bd hv f
  let t_seq : ℕ → ℝ := fun k => (1 / 4 : ℝ) / ((k : ℝ) + 1)
  have ht_seq_mem : ∀ k : ℕ, t_seq k ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨by dsimp [t_seq]; positivity, ?_⟩
    dsimp [t_seq]
    rw [div_le_iff₀ hk_pos]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht_seq_zero : Tendsto t_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [t_seq, div_eq_mul_inv] using h1.const_mul (1 / 4 : ℝ)
  have ht_seq_pos : Tendsto t_seq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t_seq ht_seq_zero
      (Filter.Eventually.of_forall fun k => (ht_seq_mem k).1)
  have hw_seq : Tendsto (fun k : ℕ => tubeRayIterIntegral n H v f 0 (t_seq k)) atTop (𝓝 w) :=
    hw.comp ht_seq_pos
  have h_lhs : Tendsto
      (fun k : ℕ => ‖tubeRayIterIntegral n H v f 0 t - tubeRayIterIntegral n H v f 0 (t_seq k)‖)
      atTop (𝓝 ‖tubeRayIterIntegral n H v f 0 t - w‖) :=
    (tendsto_const_nhds.sub hw_seq).norm
  have h_rhs : Tendsto (fun k : ℕ => L_lip * |t - t_seq k|) atTop (𝓝 (L_lip * t)) := by
    have habs : |t - 0| = t := by rw [sub_zero, abs_of_pos ht.1]
    have h_lim_abs : Tendsto (fun k : ℕ => L_lip * |t - t_seq k|)
        atTop (𝓝 (L_lip * |t - 0|)) :=
      (tendsto_const_nhds (x := L_lip)).mul
        (((tendsto_const_nhds (x := t)).sub ht_seq_zero).abs)
    rwa [habs] at h_lim_abs
  exact le_of_tendsto_of_tendsto h_lhs h_rhs
    (Filter.Eventually.of_forall fun k => h_lip t ht (t_seq k) (ht_seq_mem k))

lemma differentiableOn_re_pos_eq_of_re_one_eq :
    ∀ (m : ℕ) {G₁ G₂ : (Fin m → ℂ) → ℂ},
      DifferentiableOn ℂ G₁ {τ | ∀ k : Fin m, 0 < (τ k).re} →
      DifferentiableOn ℂ G₂ {τ | ∀ k : Fin m, 0 < (τ k).re} →
      (∀ τ : Fin m → ℂ, (∀ k : Fin m, (τ k).re = 1) → G₁ τ = G₂ τ) →
      ∀ τ : Fin m → ℂ, (∀ k : Fin m, 0 < (τ k).re) → G₁ τ = G₂ τ
  | 0, G₁, G₂, _, _, h_one, τ, _ => h_one τ (fun k => Fin.elim0 k)
  | m + 1, G₁, G₂, h₁, h₂, h_one, τ, hτ => by
    have h_cons_diff : ∀ (G : (Fin (m + 1) → ℂ) → ℂ),
        DifferentiableOn ℂ G {u | ∀ k : Fin (m + 1), 0 < (u k).re} →
        ∀ w : ℂ, 0 < w.re →
          DifferentiableOn ℂ (fun v : Fin m → ℂ => G (Fin.cons w v))
            {v | ∀ k : Fin m, 0 < (v k).re} := by
      intro G hG w hw
      let L : (Fin m → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v => @Fin.cons m (fun _ => ℂ) w v - @Fin.cons m (fun _ => ℂ) w 0
            map_add' := fun u v => by
              ext i
              refine Fin.cases (by simp) (fun j => by simp) i
            map_smul' := fun c u => by
              ext i
              refine Fin.cases (by simp) (fun j => by simp) i }
      have h_aff : Differentiable ℂ (fun v : Fin m → ℂ => @Fin.cons m (fun _ => ℂ) w v) := by
        have h_eq : (fun v : Fin m → ℂ => @Fin.cons m (fun _ => ℂ) w v) =
            fun v => L v + @Fin.cons m (fun _ => ℂ) w 0 := by
          ext v i
          simp [L]
        rw [h_eq]
        exact L.differentiable.add (differentiable_const _)
      exact hG.comp h_aff.differentiableOn (fun v hv k => by
        refine Fin.cases hw (fun j => hv j) k)
    have h_line_one : ∀ r : ℝ,
        G₁ (Fin.cons (1 + Complex.I * (r : ℂ)) (Fin.tail τ)) =
          G₂ (Fin.cons (1 + Complex.I * (r : ℂ)) (Fin.tail τ)) := by
      intro r
      let w : ℂ := 1 + Complex.I * (r : ℂ)
      have hw_re : w.re = 1 := by simp [w]
      have hw_pos : 0 < w.re := by linarith
      exact differentiableOn_re_pos_eq_of_re_one_eq m
        (h_cons_diff G₁ h₁ w hw_pos) (h_cons_diff G₂ h₂ w hw_pos)
        (fun v hv => h_one (Fin.cons w v) (fun k => Fin.cases hw_re hv k))
        (Fin.tail τ) (fun j => hτ j.succ)
    let U₁ : Set ℂ := {w : ℂ | 0 < w.re}
    have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const Complex.continuous_re
    have hU₁_pre : IsPreconnected U₁ := by
      refine (convex_iff_forall_pos.mpr ?_).isPreconnected
      intro u hu v hv a b ha hb _
      change 0 < (a • u + b • v).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hu' : 0 < u.re := hu
      have hv' : 0 < v.re := hv
      nlinarith
    let L₀ : ℂ →L[ℂ] (Fin (m + 1) → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w => Fin.cons w (0 : Fin m → ℂ)
          map_add' := fun a b => by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          map_smul' := fun c a => by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    have h_aff₀ : Differentiable ℂ (fun w : ℂ => Fin.cons w (Fin.tail τ)) := by
      have h_eq : (fun w : ℂ => Fin.cons w (Fin.tail τ)) =
          fun w => L₀ w + Fin.cons 0 (Fin.tail τ) := by
        ext w i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [L₀]
      rw [h_eq]
      exact L₀.differentiable.add (differentiable_const _)
    have h_maps₀ : Set.MapsTo (fun w : ℂ => Fin.cons w (Fin.tail τ)) U₁
        {u | ∀ k : Fin (m + 1), 0 < (u k).re} :=
      fun w hw k => Fin.cases hw (fun j => hτ j.succ) k
    let φ : ℂ → ℂ := fun w =>
      G₁ (Fin.cons w (Fin.tail τ)) - G₂ (Fin.cons w (Fin.tail τ))
    have hφ_diff : DifferentiableOn ℂ φ U₁ :=
      (h₁.comp h_aff₀.differentiableOn h_maps₀).sub
        (h₂.comp h_aff₀.differentiableOn h_maps₀)
    have hφ_ana : AnalyticOnNhd ℂ φ U₁ := hφ_diff.analyticOnNhd hU₁_open
    let w_seq : ℕ → ℂ := fun k => 1 + Complex.I * ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hw_tend : Tendsto w_seq atTop (𝓝 (1 : ℂ)) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc : Tendsto (fun k : ℕ => Complex.I * ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          ((Complex.continuous_ofReal.tendsto 0).comp h1).const_mul Complex.I
      simpa [w_seq] using hc.const_add (1 : ℂ)
    have hw_ne : ∀ k : ℕ, w_seq k ≠ 1 := by
      intro k hk
      have him : (w_seq k).im = (1 : ℂ).im := congrArg Complex.im hk
      have him_val : (w_seq k).im = ((k : ℝ) + 1)⁻¹ := by
        dsimp [w_seq]
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
      rw [him_val, Complex.one_im] at him
      exact (inv_ne_zero (by positivity : ((k : ℝ) + 1) ≠ 0)) him
    have hw_nhds : Tendsto w_seq atTop (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w_seq hw_tend
        (Filter.Eventually.of_forall hw_ne)
    have h_freq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), φ w = 0 :=
      hw_nhds.frequently
        (Filter.Eventually.of_forall (fun k : ℕ =>
          sub_eq_zero.mpr (h_line_one (((k : ℝ) + 1)⁻¹)))).frequently
    have h1_mem : (1 : ℂ) ∈ U₁ := by change (0 : ℝ) < (1 : ℂ).re; norm_num
    have h0_τ := hφ_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hU₁_pre h1_mem h_freq (hτ 0)
    have h_cons_self : Fin.cons (τ 0) (Fin.tail τ) = τ := Fin.cons_self_tail τ
    rw [← h_cons_self]
    exact sub_eq_zero.mp h0_τ


end

end QFT
