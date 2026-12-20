import QFT.OS.Vacuum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import QFT.OS.Bridge.WickSchwingerMatch

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace Convolution
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mz_pt_dist (n : ℕ) (t : ℝ) (y : Fin n → Fin 4 → ℝ) :
    ‖mzPointPQ n t y - fun m => (mzCenterPQ n t m : ℂ)‖ ≤ 2 * ‖y‖ := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  dsimp [mzPointPQ, mzCenterPQ, mzCombinePQ]
  split_ifs with hm
  · simp only [Complex.ofReal_zero, sub_zero, Complex.norm_real]
    have h1 : ‖y ⟨m.val, hm⟩ 3‖ ≤ ‖y‖ :=
      (norm_le_pi_norm (y ⟨m.val, hm⟩) 3).trans (norm_le_pi_norm y ⟨m.val, hm⟩)
    linarith [norm_nonneg y]
  · let i_m : Fin n := ⟨m.val - n, by omega⟩
    have h_sub : ((((i_m.val : ℂ) * (t : ℂ) - Complex.I * (y i_m 0 : ℂ)) + (y i_m 3 : ℂ)) /
          (Real.sqrt 2 : ℂ)) - (((i_m.val : ℝ) * t / Real.sqrt 2 : ℝ) : ℂ) =
        ((y i_m 3 : ℂ) - Complex.I * (y i_m 0 : ℂ)) / (Real.sqrt 2 : ℂ) := by
      push_cast
      ring
    change ‖((((i_m.val : ℂ) * (t : ℂ) - Complex.I * (y i_m 0 : ℂ)) + (y i_m 3 : ℂ)) /
        (Real.sqrt 2 : ℂ)) - (((i_m.val : ℝ) * t / Real.sqrt 2 : ℝ) : ℂ)‖ ≤ 2 * ‖y‖
    rw [h_sub, norm_div, Complex.norm_real, Real.norm_of_nonneg hs2_pos.le,
        div_le_iff₀ hs2_pos]
    have h0 : ‖y i_m 0‖ ≤ ‖y‖ := (norm_le_pi_norm (y i_m) 0).trans (norm_le_pi_norm y i_m)
    have h3 : ‖y i_m 3‖ ≤ ‖y‖ := (norm_le_pi_norm (y i_m) 3).trans (norm_le_pi_norm y i_m)
    have h_num : ‖(y i_m 3 : ℂ) - Complex.I * (y i_m 0 : ℂ)‖ ≤ 2 * ‖y‖ := by
      calc ‖(y i_m 3 : ℂ) - Complex.I * (y i_m 0 : ℂ)‖
          ≤ ‖(y i_m 3 : ℂ)‖ + ‖Complex.I * (y i_m 0 : ℂ)‖ := norm_sub_le _ _
        _ = ‖y i_m 3‖ + ‖y i_m 0‖ := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        _ ≤ 2 * ‖y‖ := by linarith
    have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    nlinarith [norm_nonneg y]

private lemma mz_dir0_norm (n : ℕ) (i : Fin n) : ‖mzDir0 n i‖ ≤ 1 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun m => ?_
  dsimp [mzDir0, mzCombinePQ]
  split_ifs with hm
  · simp
  · by_cases him : (⟨m.val - n, by omega⟩ : Fin n) = i
    · rw [him, Pi.single_eq_same, norm_div, norm_neg, Complex.norm_I,
          Complex.norm_real, Real.norm_of_nonneg hs2_pos.le, div_le_one hs2_pos]
      exact hs2_ge1
    · rw [Pi.single_eq_of_ne him, norm_zero]
      exact zero_le_one

private lemma mz_dir3_norm (n : ℕ) (i : Fin n) : ‖mzDir3 n i‖ ≤ 1 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun m => ?_
  dsimp [mzDir3, mzCombinePQ]
  split_ifs with hm
  · by_cases him : (⟨m.val, hm⟩ : Fin n) = i
    · rw [him, Pi.single_eq_same, norm_one]
    · rw [Pi.single_eq_of_ne him, norm_zero]
      exact zero_le_one
  · by_cases him : (⟨m.val - n, by omega⟩ : Fin n) = i
    · rw [him, Pi.single_eq_same, norm_div, norm_one,
          Complex.norm_real, Real.norm_of_nonneg hs2_pos.le, div_le_one hs2_pos]
      exact hs2_ge1
    · rw [Pi.single_eq_of_ne him, norm_zero]
      exact zero_le_one

private lemma mz_shift0_pq (n : ℕ) (t : ℝ) (i : Fin n) (x : Fin n → Fin 4 → ℝ) (u : ℝ) :
    mzPointPQ n t (x + u • minkSingleVec n i 0) =
      mzPointPQ n t x + (u : ℂ) • mzDir0 n i := by
  ext m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  dsimp [mzPointPQ, mzDir0, mzCombinePQ]
  split_ifs with hm
  · simp
  · by_cases him : (⟨m.val - n, by omega⟩ : Fin n) = i
    · rw [him]
      simp
      ring
    · simp [him]

private lemma mz_shift3_pq (n : ℕ) (t : ℝ) (i : Fin n) (x : Fin n → Fin 4 → ℝ) (u : ℝ) :
    mzPointPQ n t (x + u • minkSingleVec n i 3) =
      mzPointPQ n t x + (u : ℂ) • mzDir3 n i := by
  ext m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  dsimp [mzPointPQ, mzDir3, mzCombinePQ]
  split_ifs with hm
  · by_cases him : (⟨m.val, hm⟩ : Fin n) = i
    · rw [him]
      simp
    · simp [him]
  · by_cases him : (⟨m.val - n, by omega⟩ : Fin n) = i
    · rw [him]
      simp
      ring
    · simp [him]

private lemma mz_fderiv_ray {n : ℕ} {R_box t ρ M_mz : ℝ} (_hR_pos : 0 < R_box)
    (h_rho_big : 8 * (R_box + 2) < ρ)
    (x : Fin n → Fin 4 → ℝ) (hx : ‖x‖ ≤ R_box + 1)
    (H : (Fin (2 * n) → ℂ) → ℂ)
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (fun m => (mzCenterPQ n t m : ℂ)) ρ))
    (hH_bdd : ∀ z ∈ Metric.ball (fun m => (mzCenterPQ n t m : ℂ)) ρ, ‖H z‖ ≤ M_mz)
    (d : Fin (2 * n) → ℂ) (hd_norm : ‖d‖ ≤ 1) :
    HasDerivAt (fun u : ℝ => H (mzPointPQ n t x + (u : ℂ) • d))
      (fderiv ℂ H (mzPointPQ n t x) d) 0 ∧
    ‖fderiv ℂ H (mzPointPQ n t x) d‖ ≤ 2 * M_mz := by
  let z_x := mzPointPQ n t x
  let c_0 : Fin (2 * n) → ℂ := fun m => (mzCenterPQ n t m : ℂ)
  have h_maps1 : Set.MapsTo (fun ζ : ℂ => z_x + ζ • d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball c_0 ρ) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    rw [Metric.mem_ball, dist_eq_norm]
    have h_tri : ‖(z_x + ζ • d) - c_0‖ ≤ ‖z_x - c_0‖ + ‖ζ • d‖ := by
      simpa [add_sub_right_comm] using norm_add_le (z_x - c_0) (ζ • d)
    have h1 := mz_pt_dist n t x
    have h2 : ‖ζ • d‖ ≤ 1 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left hd_norm (norm_nonneg ζ)).trans
        ((mul_one ‖ζ‖).symm ▸ hζ.le)
    linarith
  have hzx_mem : z_x ∈ Metric.ball c_0 ρ := by
    simpa using h_maps1 (Metric.mem_ball_self zero_lt_one)
  have hdf_H : HasFDerivAt H (fderiv ℂ H z_x) (z_x + ((0 : ℝ) : ℂ) • d) := by
    have hz0 : z_x + ((0 : ℝ) : ℂ) • d = z_x := by simp
    rw [hz0]
    exact (hH_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hzx_mem)).hasFDerivAt
  have hd_u : HasDerivAt (fun u : ℝ => z_x + (u : ℂ) • d) d 0 := by
    have hc : HasDerivAt (fun u : ℝ => (u : ℂ) • d) ((1 : ℂ) • d) 0 :=
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := 0)).smul_const d
    simpa using hc.const_add z_x
  have hdf_R : HasFDerivAt H ((fderiv ℂ H z_x).restrictScalars ℝ)
      (z_x + ((0 : ℝ) : ℂ) • d) := hdf_H.restrictScalars ℝ
  have hd_real : HasDerivAt (fun u : ℝ => H (z_x + (u : ℂ) • d))
      (fderiv ℂ H z_x d) 0 :=
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hdf_R hd_u).congr_deriv rfl
  let φ_c : ℂ → ℂ := fun ζ => H (z_x + ζ • d)
  have hφ_diff : DifferentiableOn ℂ φ_c (Metric.ball 0 1) :=
    hH_diff.comp
      ((differentiable_const z_x).add (differentiable_id.smul_const d)).differentiableOn
      h_maps1
  have h_cl : closure (Metric.ball (0 : ℂ) (1 / 2)) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by norm_num))
  have hφ_dc : DiffContOnCl ℂ φ_c (Metric.ball 0 (1 / 2)) :=
    ⟨hφ_diff.mono (Metric.ball_subset_ball (by norm_num)), hφ_diff.continuousOn.mono h_cl⟩
  have hφ_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) (1 / 2), ‖φ_c ζ‖ ≤ M_mz := by
    intro ζ hζ
    have hn : dist ζ 0 = 1 / 2 := Metric.mem_sphere.mp hζ
    exact hH_bdd _ (h_maps1 (Metric.mem_ball.mpr (by linarith)))
  have h_cau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 2) hφ_dc hφ_sph
  have hφ_deriv0 : deriv φ_c 0 = fderiv ℂ H z_x d := by
    have hd_ζ : HasDerivAt (fun ζ : ℂ => z_x + ζ • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const d).const_add z_x
    have hdf_0 : HasFDerivAt H (fderiv ℂ H z_x) (z_x + (0 : ℂ) • d) := by
      simpa using hdf_H
    exact (hdf_0.comp_hasDerivAt 0 hd_ζ).deriv
  rw [hφ_deriv0] at h_cau
  exact ⟨hd_real, h_cau.trans_eq (by ring)⟩

lemma osMultiTimeBoundaryH_boost_pointwise
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    {n : ℕ} (_hn : 2 ≤ n) (α : Fin n → ι)
    {R_box t : ℝ} (_hR_pos : 0 < R_box) (ht : 0 < t)
    (h_rho_big : 8 * (R_box + 2) < mzCrossRadius (2 * n) (t / 16) (t / 16)) :
    ∃ (C_d : ℝ) (dB0 dB3 : Fin n → (Fin n → Fin 4 → ℝ) → ℂ),
      0 ≤ C_d ∧
      (∀ (i : Fin n) (x : Fin n → Fin 4 → ℝ), ‖x‖ ≤ R_box + 1 →
        HasDerivAt
          (fun u : ℝ => osMultiTimeBoundaryH hOS D_mt n α
            (x + u • minkSingleVec n i 0) t) (dB0 i x) 0 ∧
        ‖dB0 i x‖ ≤ C_d) ∧
      (∀ (i : Fin n) (x : Fin n → Fin 4 → ℝ), ‖x‖ ≤ R_box + 1 →
        HasDerivAt
          (fun u : ℝ => osMultiTimeBoundaryH hOS D_mt n α
            (x + u • minkSingleVec n i 3) t) (dB3 i x) 0 ∧
        ‖dB3 i x‖ ≤ C_d) ∧
      (∀ x : Fin n → Fin 4 → ℝ, ‖x‖ ≤ R_box →
        (∑ i : Fin n,
          ((x i 3 : ℂ) * dB0 i x +
            ((x i 0 : ℂ) + Complex.I * (i.val : ℂ) * (t : ℂ)) * dB3 i x)) =
          ∑ β : Fin n → ι,
            ((2 : ℂ)⁻¹ * dRepDiag R n α β) *
              osMultiTimeBoundaryH hOS D_mt n β x t) := by
  have : Nonempty (Fin n → ι) := ⟨α⟩
  obtain ⟨M_mz, hM_mz_nn, h_mz_slice⟩ := exists_mz_slice_holomorphic hOS D_mt _hn ht
  let r : ℝ := t / 16
  have hr : 0 < r := by dsimp [r]; positivity
  let ρ : ℝ := mzCrossRadius (2 * n) r r
  have hρ : 0 < ρ := mzCrossRadius_pos (2 * n) hr hr
  have hρ_le_r : ρ ≤ r := by
    dsimp [ρ, mzCrossRadius]
    have hm : min (1 / 4 : ℝ) (min (Real.pi / 8) (r / (2 * r)) / (2 * ((2 * n : ℕ) + 1))) ≤ 1 :=
      (min_le_left _ _).trans (by norm_num)
    nlinarith
  let C_d : ℝ := 2 * M_mz
  let dB0 : Fin n → (Fin n → Fin 4 → ℝ) → ℂ := fun i x =>
    deriv (fun u : ℝ => osMultiTimeBoundaryH hOS D_mt n α
      (x + u • minkSingleVec n i 0) t) 0
  let dB3 : Fin n → (Fin n → Fin 4 → ℝ) → ℂ := fun i x =>
    deriv (fun u : ℝ => osMultiTimeBoundaryH hOS D_mt n α
      (x + u • minkSingleVec n i 3) t) 0
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2_pos.ne'
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  let h_pt_dist := mz_pt_dist n t
  let h_dir0_norm := mz_dir0_norm n
  let h_dir3_norm := mz_dir3_norm n
  let h_fderiv_ray := mz_fderiv_ray (n := n) (t := t) (M_mz := M_mz) _hR_pos h_rho_big
  let h_shift0_pq := mz_shift0_pq n t
  let h_shift3_pq := mz_shift3_pq n t
  refine ⟨C_d, dB0, dB3, mul_nonneg (by norm_num) hM_mz_nn, ?_, ?_, ?_⟩
  · intro i x hx
    let x_perp : Fin n → ℝ × ℝ := fun j => (x j 1, x j 2)
    obtain ⟨H, hH_diff, hH_bdd, _, hH_pt⟩ := h_mz_slice x_perp α
    obtain ⟨hd_H, h_norm_H⟩ := h_fderiv_ray x hx H hH_diff hH_bdd
      (mzDir0 n i) (h_dir0_norm i)
    have h_ev : (fun u : ℝ => osMultiTimeBoundaryH hOS D_mt n α
        (x + u • minkSingleVec n i 0) t) =ᶠ[𝓝 0]
        fun u : ℝ => H (mzPointPQ n t x + (u : ℂ) • mzDir0 n i) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with u hu
      have hu_abs : |u| < 1 := abs_lt.mpr hu
      have h_perp : ∀ j : Fin n,
          ((x + u • minkSingleVec n i 0) j 1,
            (x + u • minkSingleVec n i 0) j 2) = x_perp j := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [x_perp]
        · simp [x_perp, hji]
      have h_mem : mzPointPQ n t (x + u • minkSingleVec n i 0) ∈
          Metric.ball (fun m => (mzCenterPQ n t m : ℂ)) ρ := by
        rw [h_shift0_pq, Metric.mem_ball, dist_eq_norm]
        have h2 : ‖(u : ℂ) • mzDir0 n i‖ ≤ 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (h_dir0_norm i) (abs_nonneg u)).trans
            ((mul_one |u|).symm ▸ hu_abs.le)
        calc ‖(mzPointPQ n t x + (u : ℂ) • mzDir0 n i) -
              fun m => (mzCenterPQ n t m : ℂ)‖
            ≤ ‖mzPointPQ n t x - fun m => (mzCenterPQ n t m : ℂ)‖ +
                ‖(u : ℂ) • mzDir0 n i‖ := by
              simpa [add_sub_right_comm] using
                norm_add_le (mzPointPQ n t x - fun m => (mzCenterPQ n t m : ℂ))
                  ((u : ℂ) • mzDir0 n i)
          _ ≤ 2 * ‖x‖ + 1 := add_le_add (h_pt_dist x) h2
          _ ≤ 2 * (R_box + 1) + 1 := by linarith
          _ < 8 * (R_box + 2) := by linarith [_hR_pos]
          _ < ρ := h_rho_big
      rw [← h_shift0_pq]
      exact (hH_pt _ h_perp h_mem).symm
    have hd_b := hd_H.congr_of_eventuallyEq h_ev
    have hd_eq : dB0 i x = fderiv ℂ H (mzPointPQ n t x) (mzDir0 n i) := hd_b.deriv
    exact ⟨hd_eq ▸ hd_b, hd_eq.symm ▸ h_norm_H⟩
  · intro i x hx
    let x_perp : Fin n → ℝ × ℝ := fun j => (x j 1, x j 2)
    obtain ⟨H, hH_diff, hH_bdd, _, hH_pt⟩ := h_mz_slice x_perp α
    obtain ⟨hd_H, h_norm_H⟩ := h_fderiv_ray x hx H hH_diff hH_bdd
      (mzDir3 n i) (h_dir3_norm i)
    have h_ev : (fun u : ℝ => osMultiTimeBoundaryH hOS D_mt n α
        (x + u • minkSingleVec n i 3) t) =ᶠ[𝓝 0]
        fun u : ℝ => H (mzPointPQ n t x + (u : ℂ) • mzDir3 n i) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with u hu
      have hu_abs : |u| < 1 := abs_lt.mpr hu
      have h_perp : ∀ j : Fin n,
          ((x + u • minkSingleVec n i 3) j 1,
            (x + u • minkSingleVec n i 3) j 2) = x_perp j := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [x_perp]
        · simp [x_perp, hji]
      have h_mem : mzPointPQ n t (x + u • minkSingleVec n i 3) ∈
          Metric.ball (fun m => (mzCenterPQ n t m : ℂ)) ρ := by
        rw [h_shift3_pq, Metric.mem_ball, dist_eq_norm]
        have h2 : ‖(u : ℂ) • mzDir3 n i‖ ≤ 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (h_dir3_norm i) (abs_nonneg u)).trans
            ((mul_one |u|).symm ▸ hu_abs.le)
        calc ‖(mzPointPQ n t x + (u : ℂ) • mzDir3 n i) -
              fun m => (mzCenterPQ n t m : ℂ)‖
            ≤ ‖mzPointPQ n t x - fun m => (mzCenterPQ n t m : ℂ)‖ +
                ‖(u : ℂ) • mzDir3 n i‖ := by
              simpa [add_sub_right_comm] using
                norm_add_le (mzPointPQ n t x - fun m => (mzCenterPQ n t m : ℂ))
                  ((u : ℂ) • mzDir3 n i)
          _ ≤ 2 * ‖x‖ + 1 := add_le_add (h_pt_dist x) h2
          _ ≤ 2 * (R_box + 1) + 1 := by linarith
          _ < 8 * (R_box + 2) := by linarith [_hR_pos]
          _ < ρ := h_rho_big
      rw [← h_shift3_pq]
      exact (hH_pt _ h_perp h_mem).symm
    have hd_b := hd_H.congr_of_eventuallyEq h_ev
    have hd_eq : dB3 i x = fderiv ℂ H (mzPointPQ n t x) (mzDir3 n i) := hd_b.deriv
    exact ⟨hd_eq ▸ hd_b, hd_eq.symm ▸ h_norm_H⟩
  · intro x hx
    let x_perp : Fin n → ℝ × ℝ := fun j => (x j 1, x j 2)
    choose H_fn hH_spec using h_mz_slice x_perp
    let c_0 : Fin (2 * n) → ℂ := fun m => (mzCenterPQ n t m : ℂ)
    let B_z : ℝ := ‖c_0‖ + ρ + 1
    have hBz_pos : 0 < B_z := by dsimp [B_z]; positivity
    have h_rot_diff_id : ∀ (θ : ℝ) (z : Fin (2 * n) → ℂ),
        ‖mzRotPQ n θ z - z‖ ≤ 8 * |θ| * ‖z‖ := by
      intro θ z
      have h_cos_1 : |Real.cos θ - 1| ≤ |θ| := by
        simpa using Real.abs_cos_sub_cos_le θ 0
      have h_sin : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
      have hs2_le2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num) |>.le
      have hw0_norm : ∀ i : Fin n, ‖mzW0 n z i‖ ≤ 3 * ‖z‖ := by
        intro i
        dsimp [mzW0]
        calc ‖(Real.sqrt 2 : ℂ) * z (mzIdxQ n i) - z (mzIdxP n i)‖
            ≤ ‖(Real.sqrt 2 : ℂ) * z (mzIdxQ n i)‖ + ‖z (mzIdxP n i)‖ := norm_sub_le _ _
          _ = Real.sqrt 2 * ‖z (mzIdxQ n i)‖ + ‖z (mzIdxP n i)‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs2_pos.le]
          _ ≤ 2 * ‖z‖ + ‖z‖ :=
              add_le_add (mul_le_mul hs2_le2 (norm_le_pi_norm z _) (norm_nonneg _) (by norm_num))
                (norm_le_pi_norm z _)
          _ = 3 * ‖z‖ := by ring
      have hw3_norm : ∀ i : Fin n, ‖mzW3 n z i‖ ≤ ‖z‖ := fun i => norm_le_pi_norm z _
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
      dsimp [mzRotPQ, mzCombinePQ]
      split_ifs with hm
      · let i_m : Fin n := ⟨m.val, hm⟩
        have h_eq : ((Real.sin θ : ℂ) * mzW0 n z i_m + (Real.cos θ : ℂ) * mzW3 n z i_m) -
            z m = (Real.sin θ : ℂ) * mzW0 n z i_m +
              ((Real.cos θ - 1 : ℝ) : ℂ) * mzW3 n z i_m := by
          dsimp [mzW3, mzIdxP, i_m]
          push_cast
          ring
        change ‖((Real.sin θ : ℂ) * mzW0 n z i_m + (Real.cos θ : ℂ) * mzW3 n z i_m) - z m‖ ≤ _
        rw [h_eq]
        calc ‖(Real.sin θ : ℂ) * mzW0 n z i_m + ((Real.cos θ - 1 : ℝ) : ℂ) * mzW3 n z i_m‖
            ≤ ‖(Real.sin θ : ℂ) * mzW0 n z i_m‖ +
                ‖((Real.cos θ - 1 : ℝ) : ℂ) * mzW3 n z i_m‖ := norm_add_le _ _
          _ = |Real.sin θ| * ‖mzW0 n z i_m‖ + |Real.cos θ - 1| * ‖mzW3 n z i_m‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ |θ| * (3 * ‖z‖) + |θ| * ‖z‖ :=
              add_le_add (mul_le_mul h_sin (hw0_norm i_m) (norm_nonneg _) (abs_nonneg _))
                (mul_le_mul h_cos_1 (hw3_norm i_m) (norm_nonneg _) (abs_nonneg _))
          _ ≤ 8 * |θ| * ‖z‖ := by nlinarith [abs_nonneg θ, norm_nonneg z]
      · let i_m : Fin n := ⟨m.val - n, by omega⟩
        have hz_q : z m = (mzW0 n z i_m + mzW3 n z i_m) / (Real.sqrt 2 : ℂ) := by
          have hm_eq : m = mzIdxQ n i_m := by ext; dsimp [mzIdxQ, i_m]; omega
          rw [hm_eq]
          dsimp [mzW0, mzW3]
          field_simp [hs2_ne]
          ring
        have h_eq : ((((Real.cos θ : ℂ) * mzW0 n z i_m - (Real.sin θ : ℂ) * mzW3 n z i_m) +
              ((Real.sin θ : ℂ) * mzW0 n z i_m + (Real.cos θ : ℂ) * mzW3 n z i_m)) /
              (Real.sqrt 2 : ℂ)) - z m =
            ((((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ)) * mzW0 n z i_m +
              (((Real.cos θ - 1 : ℝ) : ℂ) - (Real.sin θ : ℂ)) * mzW3 n z i_m) /
              (Real.sqrt 2 : ℂ) := by
          rw [hz_q]
          push_cast
          ring
        change ‖((((Real.cos θ : ℂ) * mzW0 n z i_m - (Real.sin θ : ℂ) * mzW3 n z i_m) +
            ((Real.sin θ : ℂ) * mzW0 n z i_m + (Real.cos θ : ℂ) * mzW3 n z i_m)) /
            (Real.sqrt 2 : ℂ)) - z m‖ ≤ _
        rw [h_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hs2_pos.le,
            div_le_iff₀ hs2_pos]
        have hc1 : ‖((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ)‖ ≤ 2 * |θ| := by
          calc ‖((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ)‖
              ≤ ‖((Real.cos θ - 1 : ℝ) : ℂ)‖ + ‖(Real.sin θ : ℂ)‖ := norm_add_le _ _
            _ = |Real.cos θ - 1| + |Real.sin θ| := by
                rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ 2 * |θ| := by linarith
        have hc2 : ‖((Real.cos θ - 1 : ℝ) : ℂ) - (Real.sin θ : ℂ)‖ ≤ 2 * |θ| := by
          calc ‖((Real.cos θ - 1 : ℝ) : ℂ) - (Real.sin θ : ℂ)‖
              ≤ ‖((Real.cos θ - 1 : ℝ) : ℂ)‖ + ‖(Real.sin θ : ℂ)‖ := norm_sub_le _ _
            _ = |Real.cos θ - 1| + |Real.sin θ| := by
                rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ 2 * |θ| := by linarith
        have h_num : ‖(((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ)) * mzW0 n z i_m +
              (((Real.cos θ - 1 : ℝ) : ℂ) - (Real.sin θ : ℂ)) * mzW3 n z i_m‖ ≤
            8 * |θ| * ‖z‖ := by
          calc _ ≤ ‖(((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ)) * mzW0 n z i_m‖ +
                ‖(((Real.cos θ - 1 : ℝ) : ℂ) - (Real.sin θ : ℂ)) * mzW3 n z i_m‖ :=
                norm_add_le _ _
            _ = ‖((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ)‖ * ‖mzW0 n z i_m‖ +
                ‖((Real.cos θ - 1 : ℝ) : ℂ) - (Real.sin θ : ℂ)‖ * ‖mzW3 n z i_m‖ := by
                rw [norm_mul, norm_mul]
            _ ≤ (2 * |θ|) * (3 * ‖z‖) + (2 * |θ|) * ‖z‖ :=
                add_le_add (mul_le_mul hc1 (hw0_norm i_m) (norm_nonneg _) (by positivity))
                  (mul_le_mul hc2 (hw3_norm i_m) (norm_nonneg _) (by positivity))
            _ = 8 * |θ| * ‖z‖ := by ring
        calc ‖(((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ)) * mzW0 n z i_m +
              (((Real.cos θ - 1 : ℝ) : ℂ) - (Real.sin θ : ℂ)) * mzW3 n z i_m‖
            ≤ 8 * |θ| * ‖z‖ * 1 := by rw [mul_one]; exact h_num
          _ ≤ 8 * |θ| * ‖z‖ * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_left hs2_ge1 (by positivity)
    let δ_θ : ℝ := ρ / (32 * B_z)
    have hδ_θ_pos : 0 < δ_θ := div_pos hρ (by positivity)
    have h_rot_maps : ∀ {θ : ℝ}, |θ| < δ_θ →
        Set.MapsTo (mzRotPQ n θ) (Metric.ball c_0 (ρ / 2)) (Metric.ball c_0 ρ) := by
      intro θ hθ z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hz_norm : ‖z‖ ≤ B_z := by
        have h1 : ‖z‖ ≤ ‖z - c_0‖ + ‖c_0‖ := by simpa using norm_add_le (z - c_0) c_0
        dsimp [B_z]
        linarith
      have h_diff_z : ‖mzRotPQ n θ z - z‖ < ρ / 4 := by
        calc ‖mzRotPQ n θ z - z‖
            ≤ 8 * |θ| * ‖z‖ := h_rot_diff_id θ z
          _ ≤ 8 * |θ| * B_z := mul_le_mul_of_nonneg_left hz_norm (by positivity)
          _ < 8 * δ_θ * B_z := mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_left hθ (by norm_num)) hBz_pos
          _ = ρ / 4 := by dsimp [δ_θ]; field_simp [hBz_pos.ne']; ring
      have h_tri : ‖mzRotPQ n θ z - c_0‖ ≤ ‖mzRotPQ n θ z - z‖ + ‖z - c_0‖ := by
        simpa using norm_add_le (mzRotPQ n θ z - z) (z - c_0)
      linarith
    have hzx_half : mzPointPQ n t x ∈ Metric.ball c_0 (ρ / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 := h_pt_dist x
      dsimp [c_0, ρ, r] at h_rho_big h1 ⊢
      linarith
    have h_eq_θ : ∀ {θ : ℝ}, |θ| < δ_θ →
        H_fn α (mzRotPQ n θ (mzPointPQ n t x)) =
          ∑ β : Fin n → ι,
            repDiagEntry R n α β (-(Complex.I * (θ : ℂ) / 2)) *
              H_fn β (mzPointPQ n t x) := by
      intro θ hθ
      refine differentiableOn_polydisc_eq_of_real_eq (2 * n) (half_pos hρ)
        ((hH_spec α).1.comp (mzRotPQ_clm_differentiable n θ).differentiableOn (h_rot_maps hθ))
        (DifferentiableOn.fun_sum fun β _ => (differentiableOn_const _).mul
          ((hH_spec β).1.mono (Metric.ball_subset_ball (by linarith))))
        (fun u hu => ?_) (mzPointPQ n t x) hzx_half
      let u_θ : Fin (2 * n) → ℝ := fun m => (mzRotPQ n θ (fun j => (u j : ℂ)) m).re
      have hu_θ_coe : (fun m => (u_θ m : ℂ)) = mzRotPQ n θ (fun j => (u j : ℂ)) := by
        ext m
        apply Complex.ext
        · rfl
        · dsimp [mzRotPQ, mzCombinePQ, mzW0, mzW3]
          split_ifs with hm <;> simp
      have hu_mem : (fun m => (u m : ℂ)) ∈ Metric.ball c_0 ρ :=
        Metric.ball_subset_ball (by linarith) hu
      have hu_θ_mem : (fun m => (u_θ m : ℂ)) ∈ Metric.ball c_0 ρ := by
        rw [hu_θ_coe]
        exact h_rot_maps hθ hu
      have h_ball_re : ∀ {w : Fin (2 * n) → ℂ}, w ∈ Metric.ball c_0 ρ →
          ∀ j : Fin (2 * n), |(w j).re - mzCenterPQ n t j| < t / 16 := by
        intro w hw j
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ] at hw
        have h1 : |(w j).re - mzCenterPQ n t j| ≤ ‖w j - (mzCenterPQ n t j : ℂ)‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w j - (mzCenterPQ n t j : ℂ))
        exact (h1.trans_lt (hw j)).trans_le hρ_le_r
      have hu_ord : mzEuclidOrig n x_perp u ∈ orderedEuclidN n := by
        intro i hi
        let k : Fin (n - 1) := ⟨i.val, by omega⟩
        have hgt := (mzTauOrig_and_Rot_re_gt n ht (h_ball_re hu_mem) k).1
        dsimp [mzTauOrig, mzW0, k] at hgt
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hgt
        dsimp [mzEuclidOrig]
        linarith
      have hu_θ_ord : mzEuclidOrig n x_perp u_θ ∈ orderedEuclidN n := by
        intro i hi
        let k : Fin (n - 1) := ⟨i.val, by omega⟩
        have hgt := (mzTauOrig_and_Rot_re_gt n ht (h_ball_re hu_θ_mem) k).1
        dsimp [mzTauOrig, mzW0, k] at hgt
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hgt
        dsimp [mzEuclidOrig]
        linarith
      have h_euclid_rot : mzEuclidOrig n x_perp u_θ =
          euclidRotN n (boostHalfSU2 θ) (boostHalfSU2 θ) (mzEuclidOrig n x_perp u) := by
        have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        ext i μ
        change _ = ((euclidRotOfSU2 (boostHalfSU2 θ) (boostHalfSU2 θ)).mulVec
          (mzEuclidOrig n x_perp u i)) μ
        rw [euclidRotOfSU2_mulVec, euclidRotApply_boostHalfSU2]
        fin_cases μ
        · dsimp [mzEuclidOrig, u_θ, mzRotPQ, mzW0, mzW3]
          simp only [mzCombinePQ_idxP, mzCombinePQ_idxQ]
          have h_re1 : ((((((Real.cos θ : ℂ) *
                ((Real.sqrt 2 : ℂ) * (u (mzIdxQ n i) : ℂ) - (u (mzIdxP n i) : ℂ)) -
              (Real.sin θ : ℂ) * (u (mzIdxP n i) : ℂ)) +
              ((Real.sin θ : ℂ) *
                ((Real.sqrt 2 : ℂ) * (u (mzIdxQ n i) : ℂ) - (u (mzIdxP n i) : ℂ)) +
              (Real.cos θ : ℂ) * (u (mzIdxP n i) : ℂ))) / (Real.sqrt 2 : ℂ))).re) =
              (((Real.cos θ * (Real.sqrt 2 * u (mzIdxQ n i) - u (mzIdxP n i)) -
                Real.sin θ * u (mzIdxP n i)) +
                (Real.sin θ * (Real.sqrt 2 * u (mzIdxQ n i) - u (mzIdxP n i)) +
                  Real.cos θ * u (mzIdxP n i))) / Real.sqrt 2) := by
            have hc : ((((Real.cos θ : ℂ) *
                  ((Real.sqrt 2 : ℂ) * (u (mzIdxQ n i) : ℂ) - (u (mzIdxP n i) : ℂ)) -
                (Real.sin θ : ℂ) * (u (mzIdxP n i) : ℂ)) +
                ((Real.sin θ : ℂ) *
                  ((Real.sqrt 2 : ℂ) * (u (mzIdxQ n i) : ℂ) - (u (mzIdxP n i) : ℂ)) +
                (Real.cos θ : ℂ) * (u (mzIdxP n i) : ℂ))) / (Real.sqrt 2 : ℂ)) =
              ((((Real.cos θ * (Real.sqrt 2 * u (mzIdxQ n i) - u (mzIdxP n i)) -
                  Real.sin θ * u (mzIdxP n i)) +
                  (Real.sin θ * (Real.sqrt 2 * u (mzIdxQ n i) - u (mzIdxP n i)) +
                    Real.cos θ * u (mzIdxP n i))) / Real.sqrt 2 : ℝ) : ℂ) := by
              push_cast
              rfl
            rw [hc, Complex.ofReal_re]
          have h_re2 : (((Real.sin θ : ℂ) *
                ((Real.sqrt 2 : ℂ) * (u (mzIdxQ n i) : ℂ) - (u (mzIdxP n i) : ℂ)) +
              (Real.cos θ : ℂ) * (u (mzIdxP n i) : ℂ)).re) =
              Real.sin θ * (Real.sqrt 2 * u (mzIdxQ n i) - u (mzIdxP n i)) +
                Real.cos θ * u (mzIdxP n i) := by
            have hc : ((Real.sin θ : ℂ) *
                  ((Real.sqrt 2 : ℂ) * (u (mzIdxQ n i) : ℂ) - (u (mzIdxP n i) : ℂ)) +
                (Real.cos θ : ℂ) * (u (mzIdxP n i) : ℂ)) =
              ((Real.sin θ * (Real.sqrt 2 * u (mzIdxQ n i) - u (mzIdxP n i)) +
                  Real.cos θ * u (mzIdxP n i) : ℝ) : ℂ) := by
              push_cast
              rfl
            rw [hc, Complex.ofReal_re]
          rw [h_re1, h_re2]
          field_simp [hs2_pos.ne']
          ring
        · rfl
        · rfl
        · dsimp [mzEuclidOrig, u_θ, mzRotPQ, mzW0, mzW3]
          simp only [mzCombinePQ_idxP]
          have hc : ((Real.sin θ : ℂ) *
                ((Real.sqrt 2 : ℂ) * (u (mzIdxQ n i) : ℂ) - (u (mzIdxP n i) : ℂ)) +
              (Real.cos θ : ℂ) * (u (mzIdxP n i) : ℂ)) =
            ((Real.sin θ * (Real.sqrt 2 * u (mzIdxQ n i) - u (mzIdxP n i)) +
                Real.cos θ * u (mzIdxP n i) : ℝ) : ℂ) := by
            push_cast
            rfl
          rw [hc, Complex.ofReal_re]
      dsimp only [Function.comp_apply]
      rw [← hu_θ_coe, (hH_spec α).2.2.1 u_θ hu_θ_mem, h_euclid_rot,
          hOS.os1_rotation n (boostHalfSU2 θ) (boostHalfSU2 θ) (mzEuclidOrig n x_perp u)
            hu_ord (h_euclid_rot ▸ hu_θ_ord) α]
      refine Finset.sum_congr rfl fun β _ => ?_
      dsimp only [Pi.mul_apply]
      rw [repDiagEntry_boostHalf_eq, (hH_spec β).2.2.1 u hu_mem]
    let z_x := mzPointPQ n t x
    let v_rot : Fin (2 * n) → ℂ :=
      ∑ i : Fin n,
        ((-((x i 3 : ℂ) * Complex.I)) • mzDir0 n i +
          ((i.val : ℂ) * (t : ℂ) - Complex.I * (x i 0 : ℂ)) • mzDir3 n i)
    have h_rot0 : mzRotPQ n 0 z_x = z_x := by
      ext m
      dsimp [mzRotPQ, mzCombinePQ, mzW0, mzW3]
      rw [Real.cos_zero, Real.sin_zero]
      split_ifs with hm
      · simp [mzIdxP]
      · have hm_eq : m = mzIdxQ n ⟨m.val - n, by omega⟩ := by ext; dsimp [mzIdxQ]; omega
        conv_rhs => rw [hm_eq]
        field_simp [hs2_ne]
        push_cast
        ring
    have hd_rot_z : HasDerivAt (fun θ : ℝ => mzRotPQ n θ z_x) v_rot 0 := by
      rw [hasDerivAt_pi]
      intro m
      have hd_cos : HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ)) 0 0 :=
        ((Complex.ofRealCLM.hasFDerivAt (x := Real.cos 0)).comp_hasDerivAt 0
          (Real.hasDerivAt_cos 0)).congr_deriv (by simp)
      have hd_sin : HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ)) 1 0 :=
        ((Complex.ofRealCLM.hasFDerivAt (x := Real.sin 0)).comp_hasDerivAt 0
          (Real.hasDerivAt_sin 0)).congr_deriv (by simp)
      have hw0_val : ∀ i : Fin n,
          mzW0 n z_x i = (i.val : ℂ) * (t : ℂ) - Complex.I * (x i 0 : ℂ) := by
        intro i
        dsimp [mzW0, z_x, mzPointPQ]
        simp only [mzCombinePQ_idxP, mzCombinePQ_idxQ]
        field_simp [hs2_ne]
        ring
      have hw3_val : ∀ i : Fin n, mzW3 n z_x i = (x i 3 : ℂ) := by
        intro i
        simp [mzW3, z_x, mzPointPQ]
      dsimp [mzRotPQ, mzCombinePQ]
      split_ifs with hm
      · let i_m : Fin n := ⟨m.val, hm⟩
        have hv_m : v_rot m = (i_m.val : ℂ) * (t : ℂ) - Complex.I * (x i_m 0 : ℂ) := by
          dsimp [v_rot]
          rw [Finset.sum_apply]
          have h_term : ∀ i : Fin n,
              ((-((x i 3 : ℂ) * Complex.I)) • mzDir0 n i +
                ((i.val : ℂ) * (t : ℂ) - Complex.I * (x i 0 : ℂ)) • mzDir3 n i) m =
              if i = i_m then (i_m.val : ℂ) * (t : ℂ) - Complex.I * (x i_m 0 : ℂ) else 0 := by
            intro i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            dsimp [mzDir0, mzDir3, mzCombinePQ]
            rw [dite_eq_left hm, dite_eq_left hm]
            by_cases hi : i = i_m
            · rw [hi]; simp [i_m]
            · simp [i_m, hi]
          simp_rw [h_term]
          simp
        rw [hv_m, ← hw0_val i_m]
        exact ((hd_sin.mul_const (mzW0 n z_x i_m)).add
          (hd_cos.mul_const (mzW3 n z_x i_m))).congr_deriv (by ring)
      · let i_m : Fin n := ⟨m.val - n, by omega⟩
        have hv_m : v_rot m =
            (((i_m.val : ℂ) * (t : ℂ) - Complex.I * (x i_m 0 : ℂ)) - (x i_m 3 : ℂ)) /
              (Real.sqrt 2 : ℂ) := by
          dsimp [v_rot]
          rw [Finset.sum_apply]
          have h_term : ∀ i : Fin n,
              ((-((x i 3 : ℂ) * Complex.I)) • mzDir0 n i +
                ((i.val : ℂ) * (t : ℂ) - Complex.I * (x i 0 : ℂ)) • mzDir3 n i) m =
              if i = i_m then
                (((i_m.val : ℂ) * (t : ℂ) - Complex.I * (x i_m 0 : ℂ)) - (x i_m 3 : ℂ)) /
                  (Real.sqrt 2 : ℂ)
              else 0 := by
            intro i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            dsimp [mzDir0, mzDir3, mzCombinePQ]
            rw [dite_eq_right hm, dite_eq_right hm]
            by_cases hi : i = i_m
            · rw [hi]
              simp only [i_m, Pi.single_eq_same, ↓reduceIte]
              field_simp [hs2_ne]
              ring_nf
              simp only [Complex.I_sq]
              ring
            · simp [i_m, hi]
          simp_rw [h_term]
          simp
        rw [hv_m, ← hw0_val i_m, ← hw3_val i_m]
        have hd_w0 := (hd_cos.mul_const (mzW0 n z_x i_m)).sub (hd_sin.mul_const (mzW3 n z_x i_m))
        have hd_w3 := (hd_sin.mul_const (mzW0 n z_x i_m)).add (hd_cos.mul_const (mzW3 n z_x i_m))
        exact ((hd_w0.add hd_w3).div_const (Real.sqrt 2 : ℂ)).congr_deriv (by ring)
    have hzx_mem : z_x ∈ Metric.ball c_0 ρ := Metric.ball_subset_ball (by linarith) hzx_half
    have hdf_Hα : HasFDerivAt (H_fn α) (fderiv ℂ (H_fn α) z_x) (mzRotPQ n 0 z_x) := by
      rw [h_rot0]
      exact ((hH_spec α).1.differentiableAt (Metric.isOpen_ball.mem_nhds hzx_mem)).hasFDerivAt
    have hdf_Hα_R : HasFDerivAt (H_fn α) ((fderiv ℂ (H_fn α) z_x).restrictScalars ℝ)
        (mzRotPQ n 0 z_x) := hdf_Hα.restrictScalars ℝ
    have hd_lhs : HasDerivAt (fun θ : ℝ => H_fn α (mzRotPQ n θ z_x))
        (fderiv ℂ (H_fn α) z_x v_rot) 0 :=
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hdf_Hα_R hd_rot_z).congr_deriv rfl
    have hd_rhs : HasDerivAt
        (fun θ : ℝ => ∑ β : Fin n → ι,
          repDiagEntry R n α β (-(Complex.I * (θ : ℂ) / 2)) * H_fn β z_x)
        (∑ β : Fin n → ι,
          (-(Complex.I * (2 : ℂ)⁻¹ * dRepDiag R n α β)) *
            osMultiTimeBoundaryH hOS D_mt n β x t) 0 := by
      have h_each : ∀ β ∈ (Finset.univ : Finset (Fin n → ι)),
          HasDerivAt (fun θ : ℝ =>
              repDiagEntry R n α β (-(Complex.I * (θ : ℂ) / 2)) * H_fn β z_x)
            ((-(Complex.I * (2 : ℂ)⁻¹ * dRepDiag R n α β)) *
              osMultiTimeBoundaryH hOS D_mt n β x t) 0 := by
        intro β _
        have h_val_β : H_fn β z_x = osMultiTimeBoundaryH hOS D_mt n β x t :=
          (hH_spec β).2.2.2 x (fun _ => rfl) hzx_mem
        rw [← h_val_β]
        exact (hasDerivAt_repDiagEntry_boostHalf R n α β).mul_const (H_fn β z_x)
      exact HasDerivAt.fun_sum h_each
    have h_ev_θ : (fun θ : ℝ => H_fn α (mzRotPQ n θ z_x)) =ᶠ[𝓝 0]
        fun θ : ℝ => ∑ β : Fin n → ι,
          repDiagEntry R n α β (-(Complex.I * (θ : ℂ) / 2)) * H_fn β z_x := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_θ_pos) hδ_θ_pos] with θ hθ
      exact h_eq_θ (abs_lt.mpr hθ)
    have h_der_eq := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq h_ev_θ)
    have hx_le1 : ‖x‖ ≤ R_box + 1 := by linarith
    have h_nhds1 : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    have hdB_axis : ∀ (axis : Fin 4) (_h1 : axis ≠ 1) (_h2 : axis ≠ 2)
        (v_dir : Fin n → Fin (2 * n) → ℂ),
        (∀ i : Fin n, ‖v_dir i‖ ≤ 1) →
        (∀ (i : Fin n) (y : Fin n → Fin 4 → ℝ) (u : ℝ),
          mzPointPQ n t (y + u • minkSingleVec n i axis) =
            mzPointPQ n t y + (u : ℂ) • v_dir i) →
        ∀ i : Fin n,
          deriv (fun u : ℝ => osMultiTimeBoundaryH hOS D_mt n α
              (x + u • minkSingleVec n i axis) t) 0 =
            fderiv ℂ (H_fn α) z_x (v_dir i) := by
      intro axis h1 h2 v_dir hv_norm h_shift_pq i
      obtain ⟨hd_H, _⟩ := h_fderiv_ray x hx_le1 (H_fn α) (hH_spec α).1 (hH_spec α).2.1
        (v_dir i) (hv_norm i)
      have h_ev : (fun u : ℝ => osMultiTimeBoundaryH hOS D_mt n α
          (x + u • minkSingleVec n i axis) t) =ᶠ[𝓝 0]
          fun u : ℝ => H_fn α (z_x + (u : ℂ) • v_dir i) := by
        filter_upwards [h_nhds1] with u hu
        have hu_abs : |u| < 1 := abs_lt.mpr hu
        have h_perp : ∀ j : Fin n,
            ((x + u • minkSingleVec n i axis) j 1,
              (x + u • minkSingleVec n i axis) j 2) = x_perp j := by
          intro j
          by_cases hji : j = i
          · subst hji; simp [x_perp, h1.symm, h2.symm]
          · simp [x_perp, hji]
        have h_mem : mzPointPQ n t (x + u • minkSingleVec n i axis) ∈ Metric.ball c_0 ρ := by
          rw [h_shift_pq i, Metric.mem_ball, dist_eq_norm]
          have h2n : ‖(u : ℂ) • v_dir i‖ ≤ 1 := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left (hv_norm i) (abs_nonneg u)).trans
              ((mul_one |u|).symm ▸ hu_abs.le)
          calc ‖(z_x + (u : ℂ) • v_dir i) - c_0‖
              ≤ ‖z_x - c_0‖ + ‖(u : ℂ) • v_dir i‖ := by
                simpa [add_sub_right_comm] using norm_add_le (z_x - c_0) ((u : ℂ) • v_dir i)
            _ ≤ 2 * ‖x‖ + 1 := add_le_add (h_pt_dist x) h2n
            _ ≤ 2 * R_box + 1 := by linarith
            _ < 8 * (R_box + 2) := by linarith [_hR_pos]
            _ < ρ := h_rho_big
        rw [← h_shift_pq i]
        exact ((hH_spec α).2.2.2 _ h_perp h_mem).symm
      exact (hd_H.congr_of_eventuallyEq h_ev).deriv
    have hdB0_eq : ∀ i : Fin n, dB0 i x = fderiv ℂ (H_fn α) z_x (mzDir0 n i) :=
      hdB_axis 0 (by simp) (by simp) (mzDir0 n) h_dir0_norm h_shift0_pq
    have hdB3_eq : ∀ i : Fin n, dB3 i x = fderiv ℂ (H_fn α) z_x (mzDir3 n i) :=
      hdB_axis 3 (by simp) (by simp) (mzDir3 n) h_dir3_norm h_shift3_pq
    have h_fderiv_expand : fderiv ℂ (H_fn α) z_x v_rot =
        ∑ i : Fin n,
          ((-((x i 3 : ℂ) * Complex.I)) * dB0 i x +
            ((i.val : ℂ) * (t : ℂ) - Complex.I * (x i 0 : ℂ)) * dB3 i x) := by
      dsimp [v_rot]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hdB0_eq i, ← hdB3_eq i]
    rw [h_fderiv_expand] at h_der_eq
    have h_mul_I := congrArg (Complex.I * ·) h_der_eq
    rw [Finset.mul_sum, Finset.mul_sum] at h_mul_I
    have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    have h_lhs_simp :
        (∑ i : Fin n, Complex.I *
          ((-((x i 3 : ℂ) * Complex.I)) * dB0 i x +
            ((i.val : ℂ) * (t : ℂ) - Complex.I * (x i 0 : ℂ)) * dB3 i x)) =
        ∑ i : Fin n,
          ((x i 3 : ℂ) * dB0 i x +
            ((x i 0 : ℂ) + Complex.I * (i.val : ℂ) * (t : ℂ)) * dB3 i x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (-(x i 3 : ℂ) * dB0 i x - (x i 0 : ℂ) * dB3 i x) * hI2
    have h_rhs_simp :
        (∑ β : Fin n → ι, Complex.I *
          ((-(Complex.I * (2 : ℂ)⁻¹ * dRepDiag R n α β)) *
            osMultiTimeBoundaryH hOS D_mt n β x t)) =
        ∑ β : Fin n → ι,
          ((2 : ℂ)⁻¹ * dRepDiag R n α β) *
            osMultiTimeBoundaryH hOS D_mt n β x t := by
      refine Finset.sum_congr rfl fun β _ => ?_
      linear_combination
        (-(2 : ℂ)⁻¹ * dRepDiag R n α β * osMultiTimeBoundaryH hOS D_mt n β x t) * hI2
    rwa [h_lhs_simp, h_rhs_simp] at h_mul_I

lemma schwartzDirDerivCLM_coordMul_diff_axis (n : ℕ) (i : Fin n) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    schwartzDirDerivCLM n (minkSingleVec n i μ) (schwartzCoordMulCLM n i ν f) =
      schwartzCoordMulCLM n i ν (schwartzDirDerivCLM n (minkSingleVec n i μ) f) := by
  ext x
  rw [schwartzDirDerivCLM_apply, schwartzCoordMulCLM_apply, schwartzDirDerivCLM_apply]
  let v := minkSingleVec n i μ
  have hd_coord : HasDerivAt (fun u : ℝ => (((x + u • v) i ν : ℝ) : ℂ)) 0 0 := by
    have h_const : (fun u : ℝ => (((x + u • v) i ν : ℝ) : ℂ)) = fun _ => (x i ν : ℂ) := by
      ext u
      dsimp [v]
      simp [hμν.symm]
    rw [h_const]
    exact hasDerivAt_const 0 (x i ν : ℂ)
  have hd_f : HasDerivAt (fun u : ℝ => f (x + u • v))
      (fderiv ℝ (f : (Fin n → Fin 4 → ℝ) → ℂ) x v) 0 := by
    have hd_l : HasDerivAt (fun u : ℝ => x + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hx0 : x + (0 : ℝ) • v = x := by simp
    have hdf' : HasFDerivAt (f : (Fin n → Fin 4 → ℝ) → ℂ)
        (fderiv ℝ (f : (Fin n → Fin 4 → ℝ) → ℂ) x) (x + (0 : ℝ) • v) :=
      hx0.symm ▸ f.differentiableAt.hasFDerivAt
    exact hdf'.comp_hasDerivAt 0 hd_l
  have hd_prod := hd_coord.mul hd_f
  simp only [zero_smul, add_zero, zero_mul, zero_add] at hd_prod
  have hd_lhs : HasDerivAt
      (fun u : ℝ => schwartzCoordMulCLM n i ν f (x + u • v))
      (fderiv ℝ (schwartzCoordMulCLM n i ν f : (Fin n → Fin 4 → ℝ) → ℂ) x v) 0 := by
    have hd_l : HasDerivAt (fun u : ℝ => x + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hx0 : x + (0 : ℝ) • v = x := by simp
    have hdf' : HasFDerivAt (schwartzCoordMulCLM n i ν f : (Fin n → Fin 4 → ℝ) → ℂ)
        (fderiv ℝ (schwartzCoordMulCLM n i ν f : (Fin n → Fin 4 → ℝ) → ℂ) x)
        (x + (0 : ℝ) • v) :=
      hx0.symm ▸ (schwartzCoordMulCLM n i ν f).differentiableAt.hasFDerivAt
    exact hdf'.comp_hasDerivAt 0 hd_l
  have h_fn : (fun u : ℝ => schwartzCoordMulCLM n i ν f (x + u • v)) =
      fun u : ℝ => (((x + u • v) i ν : ℝ) : ℂ) * f (x + u • v) := by
    ext u
    exact schwartzCoordMulCLM_apply n i ν f (x + u • v)
  rw [h_fn] at hd_lhs
  exact hd_lhs.unique hd_prod

lemma osReconstructed_infinitesimal_diagBoost_compact
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf_comp : HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ)) :
    osReconstructedVal hOS D_mt n α (schwartzBoostZGenCLM n f) =
      ∑ β : Fin n → ι,
        ((2 : ℂ)⁻¹ * dRepDiag R n α β) *
          osReconstructedVal hOS D_mt n β f := by
  obtain ⟨R_f, hRf_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin n → Fin 4 → ℝ))
    |>.mp hf_comp.isBounded
  let R_box : ℝ := max R_f 1
  have hR_pos : 0 < R_box := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_supp : tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Metric.closedBall 0 R_box :=
    hRf_sub.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have h_cmul_supp : ∀ (i : Fin n) (μ : Fin 4),
      tsupport (schwartzCoordMulCLM n i μ f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
        Metric.closedBall 0 R_box := by
    intro i μ
    refine (closure_minimal ?_ (isClosed_tsupport _)).trans hf_supp
    intro x hx
    rw [Function.mem_support, schwartzCoordMulCLM_apply] at hx
    exact subset_tsupport _ (Function.mem_support.mpr fun h0 => hx (by rw [h0, mul_zero]))
  let ρ₁ : ℝ := mzCrossRadius (2 * n) 1 1
  have hρ₁_pos : 0 < ρ₁ := mzCrossRadius_pos (2 * n) zero_lt_one zero_lt_one
  let T₀ : ℝ := 16 * (8 * (R_box + 2)) / ρ₁ + 1
  have hT₀_nn : 0 ≤ T₀ := by dsimp [T₀]; positivity
  let F_lhs : ℂ → ℂ := fun s =>
    osComplexRayIntegral hOS D_mt n α (schwartzBoostZGenCLM n f) s +
      Complex.I * s *
        osComplexRayIntegral hOS D_mt n α (schwartzBoostShiftZCLM n f) s
  let F_rhs : ℂ → ℂ := fun s =>
    ∑ β : Fin n → ι,
      ((2 : ℂ)⁻¹ * dRepDiag R n α β) *
        osComplexRayIntegral hOS D_mt n β f s
  have hF_lhs_diff : DifferentiableOn ℂ F_lhs { s : ℂ | 0 < s.re } :=
    (differentiableOn_osComplexRayIntegral hOS D_mt n α
      (schwartzBoostZGenCLM n f)).add
      (((differentiable_const Complex.I).mul differentiable_id).differentiableOn.mul
        (differentiableOn_osComplexRayIntegral hOS D_mt n α
          (schwartzBoostShiftZCLM n f)))
  have hF_rhs_diff : DifferentiableOn ℂ F_rhs { s : ℂ | 0 < s.re } :=
    DifferentiableOn.fun_sum fun β _ => (differentiableOn_const _).mul
      (differentiableOn_osComplexRayIntegral hOS D_mt n β f)
  have h_real_gt : ∀ t : ℝ, T₀ < t → F_lhs (t : ℂ) = F_rhs (t : ℂ) := by
    intro t ht_gt
    have ht_pos : 0 < t := lt_of_le_of_lt hT₀_nn ht_gt
    have hr_pos : 0 < t / 16 := by positivity
    have h_rho_big : 8 * (R_box + 2) < mzCrossRadius (2 * n) (t / 16) (t / 16) := by
      rw [mzCrossRadius_scale (2 * n) hr_pos]
      have h1 : 16 * (8 * (R_box + 2)) / ρ₁ < t := by dsimp [T₀] at ht_gt; linarith
      have h2 : 16 * (8 * (R_box + 2)) < t * ρ₁ := (div_lt_iff₀ hρ₁_pos).mp h1
      dsimp [ρ₁] at h2
      linarith
    obtain ⟨C_d, dB0, dB3, hCd_nn, hdB0, hdB3, h_ward_pt⟩ :=
      osMultiTimeBoundaryH_boost_pointwise hOS D_mt hn α hR_pos ht_pos h_rho_big
    obtain ⟨C_n, M_n, hCn, h_os_bd⟩ := D_mt.growth_bound n
    let B_α : (Fin n → Fin 4 → ℝ) → ℂ :=
      fun x => osMultiTimeBoundaryH hOS D_mt n α x t
    have hB_cont : Continuous B_α :=
      continuous_osMultiTimeTubeH_zIm hOS D_mt n α
        (smul_osUnitTimeDir_mem_osTimeOrderedR n ht_pos)
    let M_B : ℝ := C_n * (osTimeGapFactor n (osTimeZIm n 0 (t • osUnitTimeDir n)) *
      (2 * (1 + ‖t • osUnitTimeDir n‖)) ^ (n - 1)) ^ M_n
    have hMB_nn : 0 ≤ M_B := by
      have hgnn := osTimeGapFactor_nonneg
        (osTimeZIm_mem_osTimeOrderedC 0 (smul_osUnitTimeDir_mem_osTimeOrderedR n ht_pos))
      dsimp [M_B]; positivity
    have hB_bd : ∀ x : Fin n → Fin 4 → ℝ, ‖B_α x‖ ≤ M_B * (1 + ‖x‖) ^ ((n - 1) * M_n) := by
      intro x
      have h_mem := osTimeZIm_mem_osTimeOrderedC x (smul_osUnitTimeDir_mem_osTimeOrderedR n ht_pos)
      have h1 := norm_osMultiTimeTubeH_le hOS D_mt h_os_bd α (fun i => spatialPart (x i)) h_mem
      have h2 := osTimePolyFactor_le_of_ball x (t • osUnitTimeDir n) le_rfl h_mem (by simp)
      rw [add_zero, osTimeGapFactor_osTimeZIm_eq n x (t • osUnitTimeDir n)] at h2
      have hp := pow_le_pow_left₀ (osTimePolyFactor_nonneg h_mem) h2 M_n
      rw [mul_pow, ← pow_mul] at hp
      calc ‖B_α x‖
          ≤ C_n * (osTimePolyFactor n (osTimeZIm n x (t • osUnitTimeDir n))) ^ M_n := h1
        _ ≤ C_n * ((osTimeGapFactor n (osTimeZIm n 0 (t • osUnitTimeDir n)) *
              (2 * (1 + ‖t • osUnitTimeDir n‖)) ^ (n - 1)) ^ M_n *
              (1 + ‖x‖) ^ ((n - 1) * M_n)) := mul_le_mul_of_nonneg_left hp hCn
        _ = M_B * (1 + ‖x‖) ^ ((n - 1) * M_n) := by dsimp [M_B]; ring
    have hv_single_norm : ∀ (i : Fin n) (μ : Fin 4),
        ‖minkSingleVec n i μ‖ ≤ 1 := by
      intro i μ
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ν => ?_
      by_cases hji : j = i
      · subst hji
        by_cases hνμ : ν = μ
        · subst hνμ; simp
        · simp [hνμ]
      · simp [hji]
    have h_ibp0 : ∀ i : Fin n,
        (∫ x, (if ‖x‖ ≤ R_box then dB0 i x else 0) * schwartzCoordMulCLM n i 3 f x) =
          -∫ x, B_α x *
            (schwartzCoordMulCLM n i 3
              (schwartzDirDerivCLM n (minkSingleVec n i 0) f)) x := by
      intro i
      rw [integral_dirDeriv_compact_schwartz_eq hB_cont hMB_nn hB_bd
        (minkSingleVec n i 0) (hv_single_norm i 0) hR_pos hCd_nn (hdB0 i)
        (schwartzCoordMulCLM n i 3 f) (h_cmul_supp i 3)]
      rw [schwartzDirDerivCLM_coordMul_diff_axis n i (by decide : (0 : Fin 4) ≠ 3) f]
    have h_ibp3 : ∀ i : Fin n,
        (∫ x, (if ‖x‖ ≤ R_box then dB3 i x else 0) * schwartzCoordMulCLM n i 0 f x) =
          -∫ x, B_α x *
            (schwartzCoordMulCLM n i 0
              (schwartzDirDerivCLM n (minkSingleVec n i 3) f)) x := by
      intro i
      rw [integral_dirDeriv_compact_schwartz_eq hB_cont hMB_nn hB_bd
        (minkSingleVec n i 3) (hv_single_norm i 3) hR_pos hCd_nn (hdB3 i)
        (schwartzCoordMulCLM n i 0 f) (h_cmul_supp i 0)]
      rw [schwartzDirDerivCLM_coordMul_diff_axis n i (by decide : (3 : Fin 4) ≠ 0) f]
    have h_ibp_shift : ∀ i : Fin n,
        (∫ x, (if ‖x‖ ≤ R_box then dB3 i x else 0) * f x) =
          -∫ x, B_α x * schwartzDirDerivCLM n (minkSingleVec n i 3) f x :=
      fun i => integral_dirDeriv_compact_schwartz_eq hB_cont hMB_nn hB_bd
        (minkSingleVec n i 3) (hv_single_norm i 3) hR_pos hCd_nn (hdB3 i) f hf_supp
    have h_meas_dB : ∀ (dB : (Fin n → Fin 4 → ℝ) → ℂ) (v : Fin n → Fin 4 → ℝ),
        (∀ x, ‖x‖ ≤ R_box + 1 → HasDerivAt (fun u : ℝ => B_α (x + u • v)) (dB x) 0) →
        AEStronglyMeasurable (fun x => if ‖x‖ ≤ R_box then dB x else 0) volume := by
      intro dB v h_der
      let eps_q : ℕ → ℝ := fun k => (1 / 4 : ℝ) / ((k : ℝ) + 1)
      have heps_pos : ∀ k, 0 < eps_q k := fun k => by dsimp [eps_q]; positivity
      have heps_tend : Tendsto eps_q atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [eps_q, div_eq_mul_inv] using h1.const_mul (1 / 4 : ℝ)
      have h_closed : MeasurableSet {x : Fin n → Fin 4 → ℝ | ‖x‖ ≤ R_box} :=
        (isClosed_le continuous_norm continuous_const).measurableSet
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun k x => Set.indicator {y | ‖y‖ ≤ R_box}
          (fun y => ((eps_q k)⁻¹ : ℝ) • (B_α (y + eps_q k • v) - B_α y)) x)
        (fun k => (by fun_prop :
          Continuous (fun y => ((eps_q k)⁻¹ : ℝ) •
            (B_α (y + eps_q k • v) - B_α y))).aestronglyMeasurable.indicator h_closed)
        (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : ‖x‖ ≤ R_box
      · have hx_mem : x ∈ {y : Fin n → Fin 4 → ℝ | ‖y‖ ≤ R_box} := hx
        simp only [hx, ↓reduceIte, Set.indicator_of_mem hx_mem]
        have hd0 := h_der x (by linarith)
        have hc_nhds : Tendsto eps_q atTop (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within eps_q heps_tend
            (Filter.Eventually.of_forall fun k => (heps_pos k).ne')
        exact (hd0.tendsto_slope_zero.comp hc_nhds).congr (fun k => by
          dsimp [Function.comp_def]; simp)
      · have hx_nmem : x ∉ {y : Fin n → Fin 4 → ℝ | ‖y‖ ≤ R_box} := hx
        simp only [hx, ↓reduceIte, Set.indicator_of_notMem hx_nmem]
        exact tendsto_const_nhds
    have h_int_dB0 : ∀ i : Fin n, Integrable
        (fun x => (if ‖x‖ ≤ R_box then dB0 i x else 0) * schwartzCoordMulCLM n i 3 f x) volume := by
      intro i
      refine ((schwartzCoordMulCLM n i 3 f).integrable.norm.const_mul C_d).mono'
        ((h_meas_dB (dB0 i) _ (fun x hx => (hdB0 i x hx).1)).mul
          (schwartzCoordMulCLM n i 3 f).continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      by_cases hx : ‖x‖ ≤ R_box
      · simp only [hx, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (hdB0 i x (by linarith)).2 (norm_nonneg _)
      · simp only [hx, ↓reduceIte, norm_zero, zero_mul]
        exact mul_nonneg hCd_nn (norm_nonneg _)
    have h_int_dB3_0 : ∀ i : Fin n, Integrable
        (fun x => (if ‖x‖ ≤ R_box then dB3 i x else 0) * schwartzCoordMulCLM n i 0 f x) volume := by
      intro i
      refine ((schwartzCoordMulCLM n i 0 f).integrable.norm.const_mul C_d).mono'
        ((h_meas_dB (dB3 i) _ (fun x hx => (hdB3 i x hx).1)).mul
          (schwartzCoordMulCLM n i 0 f).continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      by_cases hx : ‖x‖ ≤ R_box
      · simp only [hx, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (hdB3 i x (by linarith)).2 (norm_nonneg _)
      · simp only [hx, ↓reduceIte, norm_zero, zero_mul]
        exact mul_nonneg hCd_nn (norm_nonneg _)
    have h_int_dB3_f : ∀ i : Fin n, Integrable
        (fun x => (Complex.I * (i.val : ℂ) * (t : ℂ)) *
          ((if ‖x‖ ≤ R_box then dB3 i x else 0) * f x)) volume := by
      intro i
      refine Integrable.const_mul ?_ _
      refine (f.integrable.norm.const_mul C_d).mono'
        ((h_meas_dB (dB3 i) _ (fun x hx => (hdB3 i x hx).1)).mul
          f.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      by_cases hx : ‖x‖ ≤ R_box
      · simp only [hx, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (hdB3 i x (by linarith)).2 (norm_nonneg _)
      · simp only [hx, ↓reduceIte, norm_zero, zero_mul]
        exact mul_nonneg hCd_nn (norm_nonneg _)
    have h_pt_full : ∀ x : Fin n → Fin 4 → ℝ,
        (∑ i : Fin n,
          ((if ‖x‖ ≤ R_box then dB0 i x else 0) * schwartzCoordMulCLM n i 3 f x +
            (if ‖x‖ ≤ R_box then dB3 i x else 0) * schwartzCoordMulCLM n i 0 f x +
            (Complex.I * (i.val : ℂ) * (t : ℂ)) *
              ((if ‖x‖ ≤ R_box then dB3 i x else 0) * f x))) =
        ∑ β : Fin n → ι,
          ((2 : ℂ)⁻¹ * dRepDiag R n α β) *
            (osMultiTimeBoundaryH hOS D_mt n β x t * f x) := by
      intro x
      by_cases hx : ‖x‖ ≤ R_box
      · simp only [hx, ↓reduceIte, schwartzCoordMulCLM_apply]
        have hw := congrArg (fun z => z * f x) (h_ward_pt x hx)
        rw [Finset.sum_mul, Finset.sum_mul] at hw
        refine (Finset.sum_congr rfl fun i _ => by ring).trans
          (hw.trans (Finset.sum_congr rfl fun β _ => by ring))
      · have hfx : f x = 0 := by
          by_contra hne
          have hm := hf_supp (subset_tsupport _ (Function.mem_support.mpr hne))
          rw [Metric.mem_closedBall, dist_zero_right] at hm
          exact hx hm
        simp [hx, hfx, schwartzCoordMulCLM_apply]
    have h_int_eq := congrArg (fun u : (Fin n → Fin 4 → ℝ) → ℂ => ∫ x, u x) (funext h_pt_full)
    have h_int_sum_i : ∀ i : Fin n, Integrable (fun x =>
        (if ‖x‖ ≤ R_box then dB0 i x else 0) * schwartzCoordMulCLM n i 3 f x +
          (if ‖x‖ ≤ R_box then dB3 i x else 0) * schwartzCoordMulCLM n i 0 f x +
          (Complex.I * (i.val : ℂ) * (t : ℂ)) *
            ((if ‖x‖ ≤ R_box then dB3 i x else 0) * f x)) volume :=
      fun i => ((h_int_dB0 i).add (h_int_dB3_0 i)).add (h_int_dB3_f i)
    have h_int_rhs_β : ∀ β : Fin n → ι, Integrable (fun x =>
        ((2 : ℂ)⁻¹ * dRepDiag R n α β) *
          (osMultiTimeBoundaryH hOS D_mt n β x t * f x)) volume :=
      fun β => (integrable_osMultiTimeTubeH_mul_schwartz hOS D_mt β
        (smul_osUnitTimeDir_mem_osTimeOrderedR n ht_pos) f).const_mul _
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => h_int_sum_i i),
      MeasureTheory.integral_finsetSum Finset.univ (fun β _ => h_int_rhs_β β)] at h_int_eq
    have h_lhs_sum :
        (∑ i : Fin n, ∫ x,
          ((if ‖x‖ ≤ R_box then dB0 i x else 0) * schwartzCoordMulCLM n i 3 f x +
            (if ‖x‖ ≤ R_box then dB3 i x else 0) * schwartzCoordMulCLM n i 0 f x +
            (Complex.I * (i.val : ℂ) * (t : ℂ)) *
              ((if ‖x‖ ≤ R_box then dB3 i x else 0) * f x))) =
        F_lhs (t : ℂ) := by
      let S_t := osTimeRayIntegralCLM hOS D_mt α
        (smul_osUnitTimeDir_mem_osTimeOrderedR n ht_pos)
      have hS_apply : ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
          (∫ x, B_α x * g x) = S_t g := fun _ => rfl
      have h_each : ∀ i : Fin n,
          (∫ x, ((if ‖x‖ ≤ R_box then dB0 i x else 0) * schwartzCoordMulCLM n i 3 f x +
            (if ‖x‖ ≤ R_box then dB3 i x else 0) * schwartzCoordMulCLM n i 0 f x +
            (Complex.I * (i.val : ℂ) * (t : ℂ)) *
              ((if ‖x‖ ≤ R_box then dB3 i x else 0) * f x))) =
          (-S_t (schwartzCoordMulCLM n i 3
              (schwartzDirDerivCLM n (minkSingleVec n i 0) f)) -
            S_t (schwartzCoordMulCLM n i 0
              (schwartzDirDerivCLM n (minkSingleVec n i 3) f))) +
          (Complex.I * (t : ℂ)) *
            (-((i.val : ℂ) * S_t (schwartzDirDerivCLM n (minkSingleVec n i 3) f))) := by
        intro i
        have h_int_01 : Integrable (fun x =>
            (if ‖x‖ ≤ R_box then dB0 i x else 0) * schwartzCoordMulCLM n i 3 f x +
              (if ‖x‖ ≤ R_box then dB3 i x else 0) * schwartzCoordMulCLM n i 0 f x) volume :=
          (h_int_dB0 i).add (h_int_dB3_0 i)
        rw [MeasureTheory.integral_add h_int_01 (h_int_dB3_f i),
            MeasureTheory.integral_add (h_int_dB0 i) (h_int_dB3_0 i),
            MeasureTheory.integral_const_mul, h_ibp0 i, h_ibp3 i, h_ibp_shift i,
            hS_apply, hS_apply, hS_apply]
        ring
      simp_rw [h_each]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h_zgen : S_t (schwartzBoostZGenCLM n f) =
          ∑ i : Fin n,
            (-S_t (schwartzCoordMulCLM n i 3
                (schwartzDirDerivCLM n (minkSingleVec n i 0) f)) -
              S_t (schwartzCoordMulCLM n i 0
                (schwartzDirDerivCLM n (minkSingleVec n i 3) f))) := by
        dsimp [schwartzBoostZGenCLM]
        rw [_root_.neg_apply, map_neg, _root_.sum_apply, map_sum,
            ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [_root_.add_apply, map_add]
        dsimp [ContinuousLinearMap.comp_apply]
        ring
      have h_shgen : S_t (schwartzBoostShiftZCLM n f) =
          ∑ i : Fin n,
            -((i.val : ℂ) * S_t (schwartzDirDerivCLM n (minkSingleVec n i 3) f)) := by
        dsimp [schwartzBoostShiftZCLM]
        rw [_root_.neg_apply, map_neg, _root_.sum_apply, map_sum,
            ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [_root_.smul_apply, map_smul, smul_eq_mul]
      dsimp [F_lhs]
      rw [osComplexRayIntegral_ofReal, osComplexRayIntegral_ofReal]
      change _ = S_t (schwartzBoostZGenCLM n f) +
        Complex.I * (t : ℂ) * S_t (schwartzBoostShiftZCLM n f)
      rw [h_zgen, h_shgen]
    have h_rhs_sum :
        (∑ β : Fin n → ι, ∫ x,
          ((2 : ℂ)⁻¹ * dRepDiag R n α β) *
            (osMultiTimeBoundaryH hOS D_mt n β x t * f x)) =
        F_rhs (t : ℂ) := by
      dsimp [F_rhs]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [MeasureTheory.integral_const_mul, osComplexRayIntegral_ofReal]
    rwa [h_lhs_sum, h_rhs_sum] at h_int_eq
  have h_all_pos : ∀ t : ℝ, 0 < t → F_lhs (t : ℂ) = F_rhs (t : ℂ) := by
    intro t ht
    exact eq_on_re_pos_of_real_gt_eq hT₀_nn hF_lhs_diff hF_rhs_diff h_real_gt (t : ℂ)
      (by simpa using ht)
  have h_ev_pos : (fun t : ℝ => F_lhs (t : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)] fun t : ℝ => F_rhs (t : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact h_all_pos t ht
  have h_lim_lhs : Tendsto (fun t : ℝ => F_lhs (t : ℂ)) (𝓝[>] 0)
      (𝓝 (osReconstructedVal hOS D_mt n α (schwartzBoostZGenCLM n f))) := by
    have h1 := tendsto_osReconstructedVal hOS D_mt n α (schwartzBoostZGenCLM n f)
    have h2 := tendsto_osReconstructedVal hOS D_mt n α (schwartzBoostShiftZCLM n f)
    have ht0 : Tendsto (fun t : ℝ => Complex.I * (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using hc.const_mul Complex.I
    have h_sum := h1.add (ht0.mul h2)
    simp only [zero_mul, add_zero] at h_sum
    refine h_sum.congr fun t => ?_
    dsimp [F_lhs]
    rw [osComplexRayIntegral_ofReal, osComplexRayIntegral_ofReal]
  have h_lim_rhs : Tendsto (fun t : ℝ => F_rhs (t : ℂ)) (𝓝[>] 0)
      (𝓝 (∑ β : Fin n → ι,
        ((2 : ℂ)⁻¹ * dRepDiag R n α β) *
          osReconstructedVal hOS D_mt n β f)) := by
    have h_sum : Tendsto
        (fun t : ℝ => ∑ β : Fin n → ι,
          ((2 : ℂ)⁻¹ * dRepDiag R n α β) *
            ∫ x, osMultiTimeBoundaryH hOS D_mt n β x t * f x)
        (𝓝[>] 0)
        (𝓝 (∑ β : Fin n → ι,
          ((2 : ℂ)⁻¹ * dRepDiag R n α β) *
            osReconstructedVal hOS D_mt n β f)) :=
      tendsto_finsetSum Finset.univ fun β _ =>
        (tendsto_osReconstructedVal hOS D_mt n β f).const_mul _
    refine h_sum.congr fun t => ?_
    dsimp [F_rhs]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [osComplexRayIntegral_ofReal]
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique h_lim_lhs (h_lim_rhs.congr' h_ev_pos.symm)

theorem osReconstructed_diagBoost_covariant
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (χ : ℝ) :
    IsWightmanLorentzCovariant R (osReconstructedWightmanFamily_of_data hOS D_mt)
      (diagExpSL2C ((χ / 2 : ℝ) : ℂ)) := by
  let A_χ := diagExpSL2C ((χ / 2 : ℝ) : ℂ)
  intro n f α
  rcases lt_or_ge n 2 with hn_lt | hn_ge
  · interval_cases n
    · have hf_eq : schwartzLorentzCLM 0 A_χ⁻¹ f = f := by
        ext x
        have hx : (fun i : Fin 0 => (lorentzOfSL2C A_χ⁻¹).mulVec (x i)) = x :=
          Subsingleton.elim _ _
        change f (fun i : Fin 0 => (lorentzOfSL2C A_χ⁻¹).mulVec (x i)) = f x
        rw [hx]
      rw [hf_eq, Finset.univ_unique, Finset.sum_singleton]
      have hα_eq : (default : Fin 0 → ι) = α := Subsingleton.elim _ _
      have h_prod : (∏ i : Fin 0, R.rep A_χ (α i) ((default : Fin 0 → ι) i)) = 1 :=
        Finset.prod_eq_one fun i _ => Fin.elim0 i
      rw [h_prod, one_mul, hα_eq]
    · have h_bdy_const : ∀ (γ : Fin 1 → ι) (x : Fin 1 → Fin 4 → ℝ) (t : ℝ),
          osMultiTimeBoundaryH hOS D_mt 1 γ x t = 𝒮 1 γ 0 := by
        intro γ x t
        dsimp [osMultiTimeBoundaryH, osMultiTimeTubeH]
        have h_sp : (fun i : Fin 1 => spatialPart (x i)) =
            fun i : Fin 1 => spatialPart ((0 : Fin 1 → Fin 4 → ℝ) i) + spatialPart (x 0) := by
          ext i j
          fin_cases i
          simp [spatialPart]
        have h_tau : osTauOfTimeZ 1 (osTimeZIm 1 x (t • osUnitTimeDir 1)) =
            fun k : Fin (1 - 1) =>
              (((0 : Fin 1 → Fin 4 → ℝ) ⟨k.val + 1, by omega⟩ 0 -
                (0 : Fin 1 → Fin 4 → ℝ) ⟨k.val, by omega⟩ 0 : ℝ) : ℂ) := by
          ext k
          exact Fin.elim0 k
        rw [h_sp, D_mt.spatial_shift, h_tau]
        exact D_mt.real_eq_schwinger 1 γ 0 (fun _ hi => by omega)
      have h_val_1 : ∀ (γ : Fin 1 → ι) (g : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ),
          osReconstructedWightmanFamily_of_data hOS D_mt 1 γ g =
            𝒮 1 γ 0 * ∫ x : Fin 1 → Fin 4 → ℝ, g x := by
        intro γ g
        have h_lim := tendsto_osReconstructedVal hOS D_mt 1 γ g
        have h_const : (fun t : ℝ => ∫ x, osMultiTimeBoundaryH hOS D_mt 1 γ x t * g x) =
            fun _ => 𝒮 1 γ 0 * ∫ x, g x := by
          ext t
          simp_rw [h_bdy_const γ _ t]
          exact MeasureTheory.integral_const_mul _ _
        rw [h_const] at h_lim
        have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
        exact tendsto_nhds_unique h_lim tendsto_const_nhds
      rw [h_val_1 α (schwartzLorentzCLM 1 A_χ⁻¹ f)]
      simp_rw [h_val_1 _ f]
      have h_int : (∫ x : Fin 1 → Fin 4 → ℝ, (schwartzLorentzCLM 1 A_χ⁻¹ f) x) =
          ∫ x : Fin 1 → Fin 4 → ℝ, f x :=
        integral_comp_lorentzActLM 1 A_χ⁻¹ f
      rw [h_int]
      have h_cov1 := congrFun (osOnePoint_sl2c_covariant hOS A_χ (sl2c_conj A_χ)) α
      dsimp [Matrix.mulVec, dotProduct, repTensorHom] at h_cov1
      calc 𝒮 1 α 0 * ∫ x, f x
          = (∑ β : Fin 1 → ι, (∏ i : Fin 1, R.rep A_χ (α i) (β i)) * 𝒮 1 β 0) * ∫ x, f x := by
              rw [← h_cov1]
              rfl
        _ = ∑ β : Fin 1 → ι,
              (∏ i : Fin 1, R.rep A_χ (α i) (β i)) * (𝒮 1 β 0 * ∫ x, f x) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  · have h_comp_case : ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
        HasCompactSupport (g : (Fin n → Fin 4 → ℝ) → ℂ) →
        ∀ β₀ : Fin n → ι,
          osReconstructedWightmanFamily_of_data hOS D_mt n β₀
              (schwartzLorentzCLM n A_χ⁻¹ g) =
            ∑ β : Fin n → ι,
              (∏ i : Fin n, R.rep A_χ (β₀ i) (β i)) *
                osReconstructedWightmanFamily_of_data hOS D_mt n β g := by
      intro g hg_comp β₀
      let G_fn : (Fin n → ι) → ℝ → ℂ := fun δ r =>
        ∑ γ : Fin n → ι,
          repDiagEntry R n δ γ ((-r / 2 : ℝ) : ℂ) *
            osReconstructedVal hOS D_mt n γ
              (schwartzLorentzCLM n (diagExpSL2C ((r / 2 : ℝ) : ℂ))⁻¹ g)
      have hG_deriv0 : ∀ (δ : Fin n → ι) (r₀ : ℝ), HasDerivAt (G_fn δ) 0 r₀ := by
        intro δ r₀
        let g_r₀ := schwartzLorentzCLM n (diagExpSL2C ((r₀ / 2 : ℝ) : ℂ))⁻¹ g
        have hg_r₀_comp : HasCompactSupport (g_r₀ : (Fin n → Fin 4 → ℝ) → ℂ) := by
          let e_lor : (Fin n → Fin 4 → ℝ) ≃ₜ (Fin n → Fin 4 → ℝ) :=
            (lorentzEquiv n (diagExpSL2C ((r₀ / 2 : ℝ) : ℂ))⁻¹).toHomeomorph
          exact hg_comp.comp_homeomorph e_lor
        let Φ_in : (Fin n → ι) → ℝ → ℂ := fun ε_idx h =>
          ∑ γ : Fin n → ι,
            repDiagEntry R n ε_idx γ ((-h / 2 : ℝ) : ℂ) *
              osReconstructedVal hOS D_mt n γ
                (schwartzLorentzCLM n (diagExpSL2C ((h / 2 : ℝ) : ℂ))⁻¹ g_r₀)
        have hG_shift : ∀ h : ℝ, G_fn δ (r₀ + h) =
            ∑ ε_idx : Fin n → ι,
              repDiagEntry R n δ ε_idx ((-r₀ / 2 : ℝ) : ℂ) * Φ_in ε_idx h := by
          intro h
          dsimp [G_fn, Φ_in]
          have h_neg_add : ((-(r₀ + h) / 2 : ℝ) : ℂ) =
              ((-r₀ / 2 : ℝ) : ℂ) + ((-h / 2 : ℝ) : ℂ) := by push_cast; ring
          have h_pos_add : diagExpSL2C (((r₀ + h) / 2 : ℝ) : ℂ) =
              diagExpSL2C ((h / 2 : ℝ) : ℂ) * diagExpSL2C ((r₀ / 2 : ℝ) : ℂ) := by
            rw [← diagExpSL2C_add]
            congr 1
            push_cast
            ring
          have h_lor_eq : schwartzLorentzCLM n (diagExpSL2C (((r₀ + h) / 2 : ℝ) : ℂ))⁻¹ g =
              schwartzLorentzCLM n (diagExpSL2C ((h / 2 : ℝ) : ℂ))⁻¹ g_r₀ := by
            rw [h_pos_add, schwartzLorentzCLM_mul_inv]
          simp_rw [h_neg_add, repDiagEntry_add, h_lor_eq, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ε_idx _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun γ _ => mul_assoc _ _ _
        have hΦ_deriv0 : ∀ ε_idx : Fin n → ι, HasDerivAt (Φ_in ε_idx) 0 0 := by
          intro ε_idx
          have h_each : ∀ γ ∈ (Finset.univ : Finset (Fin n → ι)),
              HasDerivAt
                (fun h : ℝ => repDiagEntry R n ε_idx γ ((-h / 2 : ℝ) : ℂ) *
                  osReconstructedVal hOS D_mt n γ
                    (schwartzLorentzCLM n (diagExpSL2C ((h / 2 : ℝ) : ℂ))⁻¹ g_r₀))
                ((-((2 : ℂ)⁻¹ * dRepDiag R n ε_idx γ)) *
                  osReconstructedVal hOS D_mt n γ g_r₀ +
                  (if ε_idx = γ then 1 else 0) *
                    osReconstructedVal hOS D_mt n γ
                      (schwartzBoostZGenCLM n g_r₀)) 0 := by
            intro γ _
            have hd1 := hasDerivAt_repDiagEntry_neg_real_half R n ε_idx γ
            have hd2 := hasDerivAt_osReconstructed_diagBoost_zero hOS D_mt γ
              g_r₀ hg_r₀_comp
            have h_prod := hd1.mul hd2
            have hr0 : repDiagEntry R n ε_idx γ (((-0 / 2 : ℝ) : ℂ)) =
                if ε_idx = γ then 1 else 0 := by
              have hz : ((-0 / 2 : ℝ) : ℂ) = 0 := by norm_num
              rw [hz, repDiagEntry_zero]
            have hg0 : schwartzLorentzCLM n (diagExpSL2C (((0 : ℝ) / 2 : ℝ) : ℂ))⁻¹ g_r₀ =
                g_r₀ := by
              have hz : (((0 : ℝ) / 2 : ℝ) : ℂ) = 0 := by norm_num
              rw [hz, diagExpSL2C_zero, inv_one]
              ext x
              simp [schwartzLorentzCLM_apply, lorentzOfSL2C_one]
            rwa [hr0, hg0] at h_prod
          have hd_sum := HasDerivAt.fun_sum h_each
          have h_sum_zero :
              (∑ γ : Fin n → ι,
                ((-((2 : ℂ)⁻¹ * dRepDiag R n ε_idx γ)) *
                  osReconstructedVal hOS D_mt n γ g_r₀ +
                  (if ε_idx = γ then 1 else 0) *
                    osReconstructedVal hOS D_mt n γ
                      (schwartzBoostZGenCLM n g_r₀))) = 0 := by
            rw [Finset.sum_add_distrib]
            have h_ite : (∑ γ : Fin n → ι, (if ε_idx = γ then (1 : ℂ) else 0) *
                osReconstructedVal hOS D_mt n γ (schwartzBoostZGenCLM n g_r₀)) =
                osReconstructedVal hOS D_mt n ε_idx
                  (schwartzBoostZGenCLM n g_r₀) := by
              simp
            rw [h_ite, osReconstructed_infinitesimal_diagBoost_compact hOS D_mt
              hn_ge ε_idx g_r₀ hg_r₀_comp, ← Finset.sum_add_distrib]
            exact Finset.sum_eq_zero fun γ _ => by ring
          rwa [h_sum_zero] at hd_sum
        have hd_comb : HasDerivAt (fun h : ℝ => G_fn δ (r₀ + h)) 0 0 := by
          rw [funext hG_shift]
          have hd := HasDerivAt.fun_sum fun ε_idx (_ : ε_idx ∈ Finset.univ) =>
            (hΦ_deriv0 ε_idx).const_mul (repDiagEntry R n δ ε_idx ((-r₀ / 2 : ℝ) : ℂ))
          simpa using hd
        have hd_in : HasDerivAt (fun r : ℝ => r - r₀) 1 r₀ := by
          simpa using (hasDerivAt_id r₀).sub_const r₀
        have hd_res := hd_comb.scomp_of_eq r₀ hd_in (sub_self r₀).symm
        have h_fn : ((fun h : ℝ => G_fn δ (r₀ + h)) ∘ (fun r : ℝ => r - r₀)) = G_fn δ := by
          ext r; dsimp [Function.comp_def]; rw [add_sub_cancel]
        rwa [h_fn, smul_zero] at hd_res
      have hG_const : ∀ δ : Fin n → ι,
          G_fn δ χ = osReconstructedVal hOS D_mt n δ g := by
        intro δ
        have h_c := is_const_of_deriv_eq_zero (fun r => (hG_deriv0 δ r).differentiableAt)
          (fun r => (hG_deriv0 δ r).deriv) χ 0
        have hG0 : G_fn δ 0 = osReconstructedVal hOS D_mt n δ g := by
          dsimp [G_fn]
          have hz : ((-0 / 2 : ℝ) : ℂ) = 0 := by norm_num
          have hz' : (((0 : ℝ) / 2 : ℝ) : ℂ) = 0 := by norm_num
          have hg0 : schwartzLorentzCLM n (diagExpSL2C (((0 : ℝ) / 2 : ℝ) : ℂ))⁻¹ g = g := by
            rw [hz', diagExpSL2C_zero, inv_one]
            ext x
            simp [schwartzLorentzCLM_apply, lorentzOfSL2C_one]
          simp_rw [hz, repDiagEntry_zero, hg0]
          simp
        exact h_c.trans hG0
      have h_invert :
          (∑ δ : Fin n → ι, repDiagEntry R n β₀ δ ((χ / 2 : ℝ) : ℂ) * G_fn δ χ) =
            osReconstructedVal hOS D_mt n β₀ (schwartzLorentzCLM n A_χ⁻¹ g) := by
        dsimp [G_fn, A_χ]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have h_collapse : ∀ γ : Fin n → ι,
            (∑ δ : Fin n → ι,
              repDiagEntry R n β₀ δ ((χ / 2 : ℝ) : ℂ) *
                (repDiagEntry R n δ γ ((-χ / 2 : ℝ) : ℂ) *
                  osReconstructedVal hOS D_mt n γ
                    (schwartzLorentzCLM n (diagExpSL2C ((χ / 2 : ℝ) : ℂ))⁻¹ g))) =
            (if β₀ = γ then (1 : ℂ) else 0) *
              osReconstructedVal hOS D_mt n γ
                (schwartzLorentzCLM n (diagExpSL2C ((χ / 2 : ℝ) : ℂ))⁻¹ g) := by
          intro γ
          calc _ = (∑ δ : Fin n → ι,
                repDiagEntry R n β₀ δ ((χ / 2 : ℝ) : ℂ) *
                  repDiagEntry R n δ γ ((-χ / 2 : ℝ) : ℂ)) *
                osReconstructedVal hOS D_mt n γ
                  (schwartzLorentzCLM n (diagExpSL2C ((χ / 2 : ℝ) : ℂ))⁻¹ g) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
            _ = repDiagEntry R n β₀ γ (((χ / 2 : ℝ) : ℂ) + ((-χ / 2 : ℝ) : ℂ)) *
                  osReconstructedVal hOS D_mt n γ
                    (schwartzLorentzCLM n (diagExpSL2C ((χ / 2 : ℝ) : ℂ))⁻¹ g) := by
                rw [← repDiagEntry_add]
            _ = (if β₀ = γ then (1 : ℂ) else 0) *
                  osReconstructedVal hOS D_mt n γ
                    (schwartzLorentzCLM n (diagExpSL2C ((χ / 2 : ℝ) : ℂ))⁻¹ g) := by
                have hz : ((χ / 2 : ℝ) : ℂ) + ((-χ / 2 : ℝ) : ℂ) = 0 := by push_cast; ring
                rw [hz, repDiagEntry_zero]
        simp_rw [h_collapse]
        simp
      change osReconstructedVal hOS D_mt n β₀ (schwartzLorentzCLM n A_χ⁻¹ g) =
        ∑ β : Fin n → ι,
          (∏ i : Fin n, R.rep A_χ (β₀ i) (β i)) *
            osReconstructedVal hOS D_mt n β g
      rw [← h_invert]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [hG_const δ, repDiagEntry_real_eq_rep]
    let W := osReconstructedWightmanFamily_of_data hOS D_mt
    have h_lhs_lim : Tendsto
        (fun k : ℕ => W n α (schwartzLorentzCLM n A_χ⁻¹ (schwartzCutoffSeq n f k)))
        atTop (𝓝 (W n α (schwartzLorentzCLM n A_χ⁻¹ f))) :=
      ((W n α).continuous.comp (schwartzLorentzCLM n A_χ⁻¹).continuous).tendsto f |>.comp
        (schwartzCutoffSeq_tendsto n f)
    have h_rhs_lim : Tendsto
        (fun k : ℕ => ∑ β : Fin n → ι,
          (∏ i : Fin n, R.rep A_χ (α i) (β i)) * W n β (schwartzCutoffSeq n f k))
        atTop (𝓝 (∑ β : Fin n → ι, (∏ i : Fin n, R.rep A_χ (α i) (β i)) * W n β f)) :=
      tendsto_finsetSum Finset.univ fun β _ =>
        (((W n β).continuous.tendsto f).comp (schwartzCutoffSeq_tendsto n f)).const_mul _
    have h_seq_eq : (fun k : ℕ => W n α (schwartzLorentzCLM n A_χ⁻¹ (schwartzCutoffSeq n f k))) =
        fun k : ℕ => ∑ β : Fin n → ι,
          (∏ i : Fin n, R.rep A_χ (α i) (β i)) * W n β (schwartzCutoffSeq n f k) :=
      funext fun k => h_comp_case (schwartzCutoffSeq n f k)
        (schwartzCutoffSeq_hasCompactSupport n f k) α
    exact tendsto_nhds_unique h_lhs_lim (h_seq_eq ▸ h_rhs_lim)

theorem osReconstructed_poincareCovariant_of_data
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) (D_mt : OSMultiTimeData hOS) :
    PoincareCovariant R (osReconstructedWightmanFamily_of_data hOS D_mt) :=
  poincareCovariant_of_translation_su2_and_diagBoost R
    (osReconstructedWightmanFamily_of_data hOS D_mt)
    (osReconstructed_translationInvariant hOS D_mt)
    (osReconstructed_su2_covariant hOS D_mt)
    (osReconstructed_diagBoost_covariant hOS D_mt)

theorem osReconstructed_spectrumCondition_of_data
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) (D_mt : OSMultiTimeData hOS) :
    SpectrumCondition (osReconstructedWightmanFamily_of_data hOS D_mt) :=
  osReconstructed_spectrumCondition_of_poincare hOS D_mt
    (osReconstructed_poincareCovariant_of_data hOS D_mt)

noncomputable def osReconstructedTubeExtensionData_of_data
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) (D_mt : OSMultiTimeData hOS) :
    OSTubeExtensionData R 𝒮 :=
  osReconstructedTubeExtensionData_of_poincare hOS D_mt
    (osReconstructed_poincareCovariant_of_data hOS D_mt)

theorem osReconstructedTubeExtensionData_of_data_W_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) (D_mt : OSMultiTimeData hOS) :
    (osReconstructedTubeExtensionData_of_data hOS D_mt).W =
      osReconstructedWightmanFamily_of_data hOS D_mt :=
  osReconstructedTubeExtensionData_of_poincare_W_eq hOS D_mt
    (osReconstructed_poincareCovariant_of_data hOS D_mt)

theorem os_wightman_reconstruction_of_data
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (D_mt : OSMultiTimeData hOS)
    (hdiag : OSDiagonalKernelBounded S 𝒮) :
    let T := osReconstructedTubeExtensionData_of_data hOS D_mt
    let P := T.toForwardConeOSReconstructedWightmanOfDiagonalBounded hOS hdiag
    let A := T.toWightmanAxiomsOfDiagonalBounded hOS hdiag
    let U := T.osToWightmanUnitaryEquivOfDiagonalBounded hOS hdiag
    A.WData.W = osReconstructedWightmanFamily_of_data hOS D_mt ∧
    (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare R P.poincare) a (U Ψ)) ∧
    ((∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ β : Fin 2 → ι, osReconstructedWightmanFamily_of_data hOS D_mt 2 β ≠ 0) →
        η = ε) ∧
      (∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
          x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) → η = ε)) ∧
    ((η = 1 ∨ η = -1) →
      LocalCommutativity η (osReconstructedWightmanFamily_of_data hOS D_mt) →
      FullEuclidOSAxioms R S η P.permutedSchwinger ∧
      ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ orderedEuclidN n → P.permutedSchwinger n α x = 𝒮 n α x) := by
  intro T P A U
  have hW : T.W = osReconstructedWightmanFamily_of_data hOS D_mt :=
    osReconstructedTubeExtensionData_of_data_W_eq hOS D_mt
  obtain ⟨h1, h2, h3, h4, ⟨h5a, h5b⟩, h6⟩ :=
    os_to_wightman_synthesis_of_diagonalBounded hOS hdiag T
  refine ⟨h1.trans hW, h2, h3, h4, ⟨fun hε h_nd => h5a hε (hW.symm ▸ h_nd), h5b⟩,
    fun hη hloc => h6 hη (hW.symm ▸ hloc)⟩

theorem os_full_wightman_reconstruction_of_data
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (D_mt : OSMultiTimeData hOS)
    (hnorm : OSVacuumNormalized 𝒮) :
    let T := osReconstructedTubeExtensionData_of_data hOS D_mt
    let P := T.toForwardConeOSReconstructedWightman hOS hcluster
    let G := T.toGeneralWightmanAxiomsWithUniqueVacuum hOS hcluster hnorm
    let U := T.osToWightmanUnitaryEquiv hOS hcluster
    G.WData.W = osReconstructedWightmanFamily_of_data hOS D_mt ∧
    (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare R P.poincare) a (U Ψ)) ∧
    ((∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ β : Fin 2 → ι, osReconstructedWightmanFamily_of_data hOS D_mt 2 β ≠ 0) →
        η = ε) ∧
      (∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
          x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) → η = ε)) ∧
    ((η = 1 ∨ η = -1) →
      LocalCommutativity η (osReconstructedWightmanFamily_of_data hOS D_mt) →
      FullEuclidOSAxioms R S η P.permutedSchwinger ∧
      ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ orderedEuclidN n → P.permutedSchwinger n α x = 𝒮 n α x) := by
  intro T P G U
  have hW : T.W = osReconstructedWightmanFamily_of_data hOS D_mt :=
    osReconstructedTubeExtensionData_of_data_W_eq hOS D_mt
  obtain ⟨h1, h2, h3, h4, ⟨h5a, h5b⟩, h6⟩ :=
    os_to_wightman_full_synthesis hOS hcluster hnorm T
  refine ⟨h1.trans hW, h2, h3, h4, ⟨fun hε h_nd => h5a hε (hW.symm ▸ h_nd), h5b⟩,
    fun hη hloc => h6 hη (hW.symm ▸ hloc)⟩

noncomputable def osReconstructedWightmanFamily
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    WightmanFamily ι :=
  osReconstructedWightmanFamily_of_data hOS (osMultiTimeData_of_damped hOS hcluster hdamped)

theorem osReconstructed_poincareCovariant
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    PoincareCovariant R (osReconstructedWightmanFamily hOS hcluster hdamped) :=
  osReconstructed_poincareCovariant_of_data hOS (osMultiTimeData_of_damped hOS hcluster hdamped)

theorem osReconstructed_spectrumCondition
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    SpectrumCondition (osReconstructedWightmanFamily hOS hcluster hdamped) :=
  osReconstructed_spectrumCondition_of_data hOS (osMultiTimeData_of_damped hOS hcluster hdamped)

noncomputable def osReconstructedTubeExtensionData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    OSTubeExtensionData R 𝒮 :=
  osReconstructedTubeExtensionData_of_data hOS (osMultiTimeData_of_damped hOS hcluster hdamped)

theorem osReconstructedTubeExtensionData_W_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData) :
    (osReconstructedTubeExtensionData hOS hcluster hdamped).W =
      osReconstructedWightmanFamily hOS hcluster hdamped :=
  osReconstructedTubeExtensionData_of_data_W_eq hOS (osMultiTimeData_of_damped hOS hcluster hdamped)

theorem os_full_wightman_reconstruction
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (hnorm : OSVacuumNormalized 𝒮) :
    let T := osReconstructedTubeExtensionData hOS hcluster hdamped
    let P := T.toForwardConeOSReconstructedWightman hOS hcluster
    let G := T.toGeneralWightmanAxiomsWithUniqueVacuum hOS hcluster hnorm
    let U := T.osToWightmanUnitaryEquiv hOS hcluster
    G.WData.W = osReconstructedWightmanFamily hOS hcluster hdamped ∧
    (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare R P.poincare) a (U Ψ)) ∧
    ((∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ β : Fin 2 → ι, osReconstructedWightmanFamily hOS hcluster hdamped 2 β ≠ 0) →
        η = ε) ∧
      (∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
          x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) → η = ε)) ∧
    ((η = 1 ∨ η = -1) →
      LocalCommutativity η (osReconstructedWightmanFamily hOS hcluster hdamped) →
      FullEuclidOSAxioms R S η P.permutedSchwinger ∧
      ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ orderedEuclidN n → P.permutedSchwinger n α x = 𝒮 n α x) :=
  os_full_wightman_reconstruction_of_data hOS hcluster
    (osMultiTimeData_of_damped hOS hcluster hdamped) hnorm

noncomputable def osReconstructedWightmanFamily_of_linearGrowth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    WightmanFamily ι :=
  osReconstructedWightmanFamily_of_data hOS (osMultiTimeData_of_linearGrowth hOS hlg)

theorem osReconstructed_poincareCovariant_of_linearGrowth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    PoincareCovariant R (osReconstructedWightmanFamily_of_linearGrowth hOS hlg) :=
  osReconstructed_poincareCovariant_of_data hOS
    (osMultiTimeData_of_linearGrowth hOS hlg)

theorem osReconstructed_spectrumCondition_of_linearGrowth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    SpectrumCondition (osReconstructedWightmanFamily_of_linearGrowth hOS hlg) :=
  osReconstructed_spectrumCondition_of_data hOS
    (osMultiTimeData_of_linearGrowth hOS hlg)

noncomputable def osReconstructedTubeExtensionData_of_linearGrowth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    OSTubeExtensionData R 𝒮 :=
  osReconstructedTubeExtensionData_of_data hOS
    (osMultiTimeData_of_linearGrowth hOS hlg)

theorem osReconstructedTubeExtensionData_of_linearGrowth_W_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    (osReconstructedTubeExtensionData_of_linearGrowth hOS hlg).W =
      osReconstructedWightmanFamily_of_linearGrowth hOS hlg :=
  osReconstructedTubeExtensionData_of_data_W_eq hOS
    (osMultiTimeData_of_linearGrowth hOS hlg)

theorem os_wightman_reconstruction_of_linearGrowth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    let hdiag := osDiagonalKernelBounded_of_linearGrowth S hlg
    let T := osReconstructedTubeExtensionData_of_linearGrowth hOS hlg
    let P := T.toForwardConeOSReconstructedWightmanOfDiagonalBounded hOS hdiag
    let A := T.toWightmanAxiomsOfDiagonalBounded hOS hdiag
    let U := T.osToWightmanUnitaryEquivOfDiagonalBounded hOS hdiag
    A.WData.W = osReconstructedWightmanFamily_of_linearGrowth hOS hlg ∧
    (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare R P.poincare) a (U Ψ)) ∧
    ((∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ β : Fin 2 → ι,
          osReconstructedWightmanFamily_of_linearGrowth hOS hlg 2 β ≠ 0) →
        η = ε) ∧
      (∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
          x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) → η = ε)) ∧
    ((η = 1 ∨ η = -1) →
      LocalCommutativity η (osReconstructedWightmanFamily_of_linearGrowth hOS hlg) →
      FullEuclidOSAxioms R S η P.permutedSchwinger ∧
      ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ orderedEuclidN n → P.permutedSchwinger n α x = 𝒮 n α x) :=
  os_wightman_reconstruction_of_data hOS
    (osMultiTimeData_of_linearGrowth hOS hlg)
    (osDiagonalKernelBounded_of_linearGrowth S hlg)

theorem os_full_wightman_reconstruction_of_linearGrowth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hlg : OSLinearGrowthCondition 𝒮)
    (hnorm : OSVacuumNormalized 𝒮) :
    let T := osReconstructedTubeExtensionData_of_linearGrowth hOS hlg
    let P := T.toForwardConeOSReconstructedWightman hOS hcluster
    let G := T.toGeneralWightmanAxiomsWithUniqueVacuum hOS hcluster hnorm
    let U := T.osToWightmanUnitaryEquiv hOS hcluster
    G.WData.W = osReconstructedWightmanFamily_of_linearGrowth hOS hlg ∧
    (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare R P.poincare) a (U Ψ)) ∧
    ((∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ β : Fin 2 → ι,
          osReconstructedWightmanFamily_of_linearGrowth hOS hlg 2 β ≠ 0) →
        η = ε) ∧
      (∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
          x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) → η = ε)) ∧
    ((η = 1 ∨ η = -1) →
      LocalCommutativity η (osReconstructedWightmanFamily_of_linearGrowth hOS hlg) →
      FullEuclidOSAxioms R S η P.permutedSchwinger ∧
      ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ orderedEuclidN n → P.permutedSchwinger n α x = 𝒮 n α x) :=
  os_full_wightman_reconstruction_of_data hOS hcluster
    (osMultiTimeData_of_linearGrowth hOS hlg) hnorm

noncomputable def momentOSTubeExtensionData (c : ℕ → ℂ) :
    OSTubeExtensionData trivialRep (momentS (ι := Unit) c) where
  H := momentH c
  analytic n α := (momentTubeExtension (ι := Unit) c).analytic n α
  growth n _ := ⟨‖c n‖, 0, 0, norm_nonneg _, fun _ _ => by simp [momentH]⟩
  schwinger_eq _ _ _ _ := rfl
  tube_covariant := momentTubeCovariant c

@[simp]
theorem momentOSTubeExtensionData_W (c : ℕ → ℂ) :
    (momentOSTubeExtensionData c).W = momentW (ι := Unit) c :=
  wightman_eq_of_tubeExtension_eq (momentOSTubeExtensionData c).E
    (momentTubeExtension (ι := Unit) c) (fun _ _ _ _ => rfl)

omit [Fintype ι] [DecidableEq ι] in
theorem momentLocalCommutativity (c : ℕ → ℂ) :
    LocalCommutativity 1 (momentW (ι := ι) c) := by
  intro n i hi α f f' _ hf'
  rw [one_mul, momentW_apply, momentW_apply]
  congr 1
  let σ : Equiv.Perm (Fin n) := Equiv.swap i ⟨i.val + 1, hi⟩
  have h_eq : (fun x : Fin n → Fin 4 → ℝ => f x) =
      fun x => f' (permCoordCLE n σ x) := by
    ext x
    exact (hf' x).symm
  rw [h_eq]
  exact integral_comp_of_involutive_cle n (permCoordCLE n σ)
    (fun x => by ext j μ; simp [permCoordCLE, σ]) f'

theorem not_osTimeClusterDecomposition_z2FreeOSData :
    ¬ OSTimeClusterDecomposition z2FreeOSData := by
  intro hcl
  have h1 := hcl (osBaseConfig 1) (osBaseConfig 1)
  have h_fn : (fun τ : ℝ => osKernel trivialStarStructure z2FreeOSData.𝒮 (osBaseConfig 1)
      (osConfigTimeShift (max τ 0) (le_max_right τ 0) (osBaseConfig 1))) =
      fun _ => (1 : ℂ) := by
    ext τ
    change osKernel trivialStarStructure (momentS z2FreeCoeff) (osBaseConfig 1)
      (osConfigTimeShift (max τ 0) (le_max_right τ 0) (osBaseConfig 1)) = 1
    rw [osKernel_trivialStarStructure_momentS]
    exact z2FreeCoeff_two
  have h_vac : osKernel trivialStarStructure z2FreeOSData.𝒮 (osBaseConfig 1)
      (osVacuumConfig Unit) = 0 := by
    change osKernel trivialStarStructure (momentS z2FreeCoeff) (osBaseConfig 1)
      (osVacuumConfig Unit) = 0
    rw [osKernel_trivialStarStructure_momentS]
    exact z2FreeCoeff_one
  rw [h_fn, h_vac, zero_mul] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

theorem z2FreeOSLinearGrowthCondition : OSLinearGrowthCondition z2FreeS := by
  refine ⟨1, 1, 0, zero_le_one, le_rfl, fun n α x _ => ?_⟩
  change ‖z2FreeCoeff n‖ ≤ _
  rw [z2FreeCoeff_eq_ite]
  split_ifs <;> simp

theorem z2Free_osReconstructedWightmanFamily_of_linearGrowth_eq :
    osReconstructedWightmanFamily_of_linearGrowth
      z2FreeOSReconstructedWightman.osAxioms z2FreeOSLinearGrowthCondition = z2FreeW := by
  let T₁ := osReconstructedTubeExtensionData_of_linearGrowth
    z2FreeOSReconstructedWightman.osAxioms z2FreeOSLinearGrowthCondition
  let T₂ := momentOSTubeExtensionData z2FreeCoeff
  unfold z2FreeW
  rw [← osReconstructedTubeExtensionData_of_linearGrowth_W_eq,
      ← momentOSTubeExtensionData_W z2FreeCoeff]
  refine wightman_eq_of_tubeExtension_eq T₁.E T₂.E fun n α z hz => ?_
  have hx₀ : euclidOrderedBasePoint n ∈ orderedEuclidN n :=
    euclidOrderedBasePoint_mem_orderedEuclidN n
  have h_ev : ∀ᶠ x in 𝓝 (euclidOrderedBasePoint n),
      T₁.E.H n α (wickEmbedN n x) = T₂.E.H n α (wickEmbedN n x) := by
    filter_upwards [(isOpen_orderedEuclidN n).mem_nhds hx₀] with x hx
    rw [OSTubeExtensionData.E_H, OSTubeExtensionData.E_H, ← T₁.schwinger_eq n α x hx]
    rfl
  exact analyticOn_forward_tube_eq_of_eventuallyEq_wickEmbedN n
    (T₁.E.analytic n α) (T₂.E.analytic n α) hx₀ h_ev hz

theorem z2Free_pure_os_wightman_reconstruction_of_linearGrowth :
    let hOS := z2FreeOSReconstructedWightman.osAxioms
    let hlg := z2FreeOSLinearGrowthCondition
    let hdiag := osDiagonalKernelBounded_of_linearGrowth trivialStarStructure hlg
    let T := osReconstructedTubeExtensionData_of_linearGrowth hOS hlg
    let P := T.toForwardConeOSReconstructedWightmanOfDiagonalBounded hOS hdiag
    let A := T.toWightmanAxiomsOfDiagonalBounded hOS hdiag
    let U := T.osToWightmanUnitaryEquivOfDiagonalBounded hOS hdiag
    ¬ OSTimeClusterDecomposition hOS.toReflectionPositiveData ∧
    A.WData.W = z2FreeW ∧
    (∀ (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → z2FreeS n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare trivialRep P.poincare) a (U Ψ)) ∧
    FullEuclidOSAxioms trivialRep trivialStarStructure 1 P.permutedSchwinger ∧
    (∀ (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → P.permutedSchwinger n α x = z2FreeS n α x) := by
  have hsyn := os_wightman_reconstruction_of_linearGrowth
    z2FreeOSReconstructedWightman.osAxioms z2FreeOSLinearGrowthCondition
  have hW := z2Free_osReconstructedWightmanFamily_of_linearGrowth_eq
  have hloc : LocalCommutativity 1
      (osReconstructedWightmanFamily_of_linearGrowth
        z2FreeOSReconstructedWightman.osAxioms z2FreeOSLinearGrowthCondition) := by
    rw [hW]
    exact momentLocalCommutativity z2FreeCoeff
  rcases hsyn with ⟨hA, hschw, hvac, htr, _, hfull⟩
  rcases hfull (Or.inl rfl) hloc with ⟨hFE, hperm⟩
  exact ⟨not_osTimeClusterDecomposition_z2FreeOSData, hA.trans hW, hschw, hvac, htr, hFE, hperm⟩

end

noncomputable section Phase2LocalityConverse

lemma permInversions_adjacent_swap {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    permInversions (Equiv.swap i ⟨i.val + 1, hi⟩) = 1 := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap i ⟨i.val + 1, hi⟩
  have hinv : σ ⟨i.val + 1, hi⟩ < σ i := by
    dsimp [σ]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left, Fin.lt_def]
    exact Nat.lt_succ_self i.val
  have h1 := permInversions_mul_adjacent_swap σ i hi hinv
  change permInversions σ = permInversions (σ * σ) + 1 at h1
  rw [Equiv.swap_mul_self, permInversions_one] at h1
  exact h1

def complexBoostMatRing {K : Type*} [CommRing K]
    (C S a b d : K) : Matrix (Fin 4) (Fin 4) K := !![
  C, S * a, S * b, S * d;
  S * a, 1 + (C - 1) * a ^ 2, (C - 1) * a * b, (C - 1) * a * d;
  S * b, (C - 1) * b * a, 1 + (C - 1) * b ^ 2, (C - 1) * b * d;
  S * d, (C - 1) * d * a, (C - 1) * d * b, 1 + (C - 1) * d ^ 2
]

private lemma complexBoostMatRing_transpose {K : Type*} [CommRing K]
    (C S a b d : K) :
    (complexBoostMatRing C S a b d)ᵀ = complexBoostMatRing C S a b d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexBoostMatRing] <;> ring

private lemma complexBoostMatRing_mul_inv {K : Type*} [CommRing K]
    {C S a b d : K} (hCS : C ^ 2 - S ^ 2 = 1) (hu : a ^ 2 + b ^ 2 + d ^ 2 = 1) :
    complexBoostMatRing C S a b d * complexBoostMatRing C (-S) a b d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [Matrix.mul_apply, complexBoostMatRing, Fin.sum_univ_four]
  · linear_combination hCS - S ^ 2 * hu
  · linear_combination S * a * (C - 1) * hu
  · linear_combination S * b * (C - 1) * hu
  · linear_combination S * d * (C - 1) * hu
  · linear_combination -(S * a * (C - 1)) * hu
  · linear_combination a ^ 2 * hCS + (C - 1) ^ 2 * a ^ 2 * hu
  · linear_combination a * b * hCS + (C - 1) ^ 2 * a * b * hu
  · linear_combination a * d * hCS + (C - 1) ^ 2 * a * d * hu
  · linear_combination -(S * b * (C - 1)) * hu
  · linear_combination a * b * hCS + (C - 1) ^ 2 * a * b * hu
  · linear_combination b ^ 2 * hCS + (C - 1) ^ 2 * b ^ 2 * hu
  · linear_combination b * d * hCS + (C - 1) ^ 2 * b * d * hu
  · linear_combination -(S * d * (C - 1)) * hu
  · linear_combination a * d * hCS + (C - 1) ^ 2 * a * d * hu
  · linear_combination b * d * hCS + (C - 1) ^ 2 * b * d * hu
  · linear_combination d ^ 2 * hCS + (C - 1) ^ 2 * d ^ 2 * hu

private lemma complexBoostMatRing_inv_mul {K : Type*} [CommRing K]
    {C S a b d : K} (hCS : C ^ 2 - S ^ 2 = 1) (hu : a ^ 2 + b ^ 2 + d ^ 2 = 1) :
    complexBoostMatRing C (-S) a b d * complexBoostMatRing C S a b d = 1 := by
  have hCS' : C ^ 2 - (-S) ^ 2 = 1 := by rw [neg_sq]; exact hCS
  simpa using complexBoostMatRing_mul_inv hCS' hu

private lemma complexBoostMatRing_eta_comm {K : Type*} [CommRing K]
    (C S a b d : K) :
    let eta : Matrix (Fin 4) (Fin 4) K := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
    complexBoostMatRing C S a b d * eta = eta * complexBoostMatRing C (-S) a b d := by
  intro eta
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, complexBoostMatRing, eta, Fin.sum_univ_four]

private lemma complexBoostMatRing_lorentz {K : Type*} [CommRing K]
    {C S a b d : K} (hCS : C ^ 2 - S ^ 2 = 1) (hu : a ^ 2 + b ^ 2 + d ^ 2 = 1) :
    let eta : Matrix (Fin 4) (Fin 4) K := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
    (complexBoostMatRing C S a b d)ᵀ * eta * complexBoostMatRing C S a b d = eta := by
  intro eta
  rw [complexBoostMatRing_transpose, complexBoostMatRing_eta_comm, Matrix.mul_assoc,
    complexBoostMatRing_inv_mul hCS hu, Matrix.mul_one]

private lemma complexBoostMatRing_det {K : Type*} [CommRing K]
    (C S a b d : K) :
    (complexBoostMatRing C S a b d).det = C + (C ^ 2 - C - S ^ 2) * (a ^ 2 + b ^ 2 + d ^ 2) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, complexBoostMatRing]
  ring

private lemma complexBoostMatRing_mulVec {K : Type*} [CommRing K]
    (C S a b d : K) (z : Fin 4 → K) :
    let σ_e : K := a * z 1 + b * z 2 + d * z 3
    (complexBoostMatRing C S a b d).mulVec z =
      ![C * z 0 + S * σ_e,
        z 1 + (S * z 0 + (C - 1) * σ_e) * a,
        z 2 + (S * z 0 + (C - 1) * σ_e) * b,
        z 3 + (S * z 0 + (C - 1) * σ_e) * d] := by
  intro σ_e
  ext k
  fin_cases k <;> (
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, complexBoostMatRing, σ_e]
    ring
  )

def complexBoostMatCS (c s e₁ e₂ e₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  complexBoostMatRing (c : ℂ) (Complex.I * (s : ℂ)) (e₁ : ℂ) (e₂ : ℂ) (e₃ : ℂ)

private lemma complexBoostCS_ident {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (c : ℂ) ^ 2 - (Complex.I * (s : ℂ)) ^ 2 = 1 := by
  rw [mul_pow, Complex.I_sq]
  have h1c : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  linear_combination h1c

def complexBoostCS {c s e₁ e₂ e₃ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (he : e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 = 1) : SpecialSpecialComplexLorentzGroup :=
  have heC : (e₁ : ℂ) ^ 2 + (e₂ : ℂ) ^ 2 + (e₃ : ℂ) ^ 2 = 1 := by exact_mod_cast he
  have hCS := complexBoostCS_ident hcs
  ⟨⟨complexBoostMatCS c s e₁ e₂ e₃,
    complexBoostMatRing (c : ℂ) (-(Complex.I * (s : ℂ))) (e₁ : ℂ) (e₂ : ℂ) (e₃ : ℂ),
    complexBoostMatRing_mul_inv hCS heC,
    complexBoostMatRing_inv_mul hCS heC⟩,
   ⟨by
      have h_eta : minkowskiMetric =
          !![(1 : ℂ), 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [h_eta]
      exact complexBoostMatRing_lorentz hCS heC,
    by
      dsimp [complexBoostMatCS]
      rw [complexBoostMatRing_det, heC]
      linear_combination hCS⟩⟩

lemma complexBoostCS_temporal_mem_forward_light_cone
    {c s e₁ e₂ e₃ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (he : e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 = 1)
    (w : Fin 4 → ℂ) (hw1 : (w 1).im = 0) (hw2 : (w 2).im = 0) (hw3 : (w 3).im = 0)
    (h_ineq : |s| * |(w 0).re| <
      -(c * (w 0).im) - s * (e₁ * (w 1).re + e₂ * (w 2).re + e₃ * (w 3).re)) :
    (fun μ => -(((complexBoostCS hcs he).val.val.mulVec w) μ).im) ∈ forward_light_cone := by
  let σ_r : ℝ := e₁ * (w 1).re + e₂ * (w 2).re + e₃ * (w 3).re
  have h_mv := complexBoostMatRing_mulVec (c : ℂ) (Complex.I * (s : ℂ))
    (e₁ : ℂ) (e₂ : ℂ) (e₃ : ℂ) w
  dsimp only at h_mv
  have h_vec : (fun μ => -(((complexBoostCS hcs he).val.val.mulVec w) μ).im) =
      ![-(c * (w 0).im) - s * σ_r,
        -(s * (w 0).re * e₁),
        -(s * (w 0).re * e₂),
        -(s * (w 0).re * e₃)] := by
    change (fun μ => -(((complexBoostMatCS c s e₁ e₂ e₃).mulVec w) μ).im) = _
    dsimp only [complexBoostMatCS]
    rw [h_mv]
    ext μ
    fin_cases μ
    · simp [σ_r, hw1, hw2, hw3, Complex.mul_re, Complex.mul_im]
      ring
    · simp [σ_r, hw1, hw2, hw3, Complex.mul_re, Complex.mul_im]
    · simp [σ_r, hw1, hw2, hw3, Complex.mul_re, Complex.mul_im]
    · simp [σ_r, hw1, hw2, hw3, Complex.mul_re, Complex.mul_im]
  rw [h_vec]
  have h_lhs_nn : 0 ≤ |s| * |(w 0).re| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hV0_pos : 0 < -(c * (w 0).im) - s * σ_r :=
    lt_of_le_of_lt h_lhs_nn h_ineq
  refine ⟨hV0_pos, ?_⟩
  rw [minkowskiInner_explicit]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h_sp : (-(s * (w 0).re * e₁)) * (-(s * (w 0).re * e₁)) +
      (-(s * (w 0).re * e₂)) * (-(s * (w 0).re * e₂)) +
      (-(s * (w 0).re * e₃)) * (-(s * (w 0).re * e₃)) =
      (|s| * |(w 0).re|) ^ 2 := by
    rw [← abs_mul, sq_abs]
    calc (-(s * (w 0).re * e₁)) * (-(s * (w 0).re * e₁)) +
          (-(s * (w 0).re * e₂)) * (-(s * (w 0).re * e₂)) +
          (-(s * (w 0).re * e₃)) * (-(s * (w 0).re * e₃))
        = (e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2) * (s * (w 0).re) ^ 2 := by ring
      _ = 1 * (s * (w 0).re) ^ 2 := by rw [he]
      _ = (s * (w 0).re) ^ 2 := one_mul _
  have h_sq_lt : (|s| * |(w 0).re|) ^ 2 <
      (-(c * (w 0).im) - s * σ_r) ^ 2 :=
    pow_lt_pow_left₀ h_ineq h_lhs_nn two_ne_zero
  linarith

def adjCoincVec (n : ℕ) (i : Fin n) : Fin n → Fin 4 → ℝ :=
  fun k μ => if μ = 0 then (if k.val ≤ i.val then (k.val : ℝ) else ((k.val - 1 : ℕ) : ℝ)) else 0

def adjBaseVec (n : ℕ) : Fin n → Fin 4 → ℝ :=
  fun k μ => if μ = 0 then (k.val : ℝ) else 0

lemma adjCoincVec_comp_swap {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    adjCoincVec n i ∘ Equiv.swap i ⟨i.val + 1, hi⟩ = adjCoincVec n i := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  ext k μ
  dsimp only [Function.comp_apply, adjCoincVec]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [↓reduceIte]
    by_cases hki : k = i
    · subst hki
      rw [Equiv.swap_apply_left]
      have h1 : ¬ (k.val + 1) ≤ k.val := by omega
      rw [ite_eq_right h1, ite_eq_left le_rfl]
      simp
    · by_cases hkj : k = j
      · subst hkj
        rw [Equiv.swap_apply_right]
        have h1 : ¬ (i.val + 1) ≤ i.val := by omega
        rw [ite_eq_left le_rfl, ite_eq_right h1]
        dsimp [j]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  · simp [hμ]

lemma adjCoincVec_diff {n : ℕ} (i k : Fin n) (hk : k.val + 1 < n) :
    adjCoincVec n i ⟨k.val + 1, hk⟩ 0 - adjCoincVec n i k 0 = if k = i then 0 else 1 := by
  dsimp [adjCoincVec]
  by_cases hki : k = i
  · subst hki
    have h1 : ¬ k.val + 1 ≤ k.val := by omega
    rw [ite_eq_right h1, ite_eq_left le_rfl, ite_eq_left rfl, sub_self]
  · rw [ite_eq_right hki]
    have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
    by_cases hlt : k.val < i.val
    · have h1 : k.val + 1 ≤ i.val := by omega
      have h2 : k.val ≤ i.val := by omega
      rw [ite_eq_left h1, ite_eq_left h2]
      push_cast
      ring
    · have h1 : ¬ k.val + 1 ≤ i.val := by omega
      have h2 : ¬ k.val ≤ i.val := by omega
      have h3 : k.val - 1 + 1 = k.val := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
      have hcast : (k.val : ℝ) = ((k.val - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast h3.symm
      linarith

lemma adjBaseVec_diff {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) :
    adjBaseVec n ⟨k.val + 1, hk⟩ 0 - adjBaseVec n k 0 = 1 := by
  dsimp [adjBaseVec]
  push_cast
  ring

lemma adjBaseVec_swap_diff_at {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    let σ := Equiv.swap i ⟨i.val + 1, hi⟩
    (adjBaseVec n ∘ σ) ⟨i.val + 1, hi⟩ 0 - (adjBaseVec n ∘ σ) i 0 = -1 := by
  intro σ
  dsimp [σ, adjBaseVec]
  rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
  push_cast
  ring

lemma adjBaseVec_swap_diff_abs_le_two {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (k : Fin n) (hk : k.val + 1 < n) :
    let σ := Equiv.swap i ⟨i.val + 1, hi⟩
    |(adjBaseVec n ∘ σ) ⟨k.val + 1, hk⟩ 0 - (adjBaseVec n ∘ σ) k 0| ≤ 2 := by
  intro σ
  let j : Fin n := ⟨i.val + 1, hi⟩
  let k' : Fin n := ⟨k.val + 1, hk⟩
  have h_val : ∀ a : Fin n,
      (σ a).val =
        if a.val = i.val then i.val + 1 else if a.val = i.val + 1 then i.val else a.val := by
    intro a
    by_cases hai : a = i
    · subst hai
      simp [σ]
    · have hne1 : a.val ≠ i.val := fun h => hai (Fin.ext h)
      rw [ite_eq_right hne1]
      by_cases haj : a = j
      · subst haj
        dsimp [σ, j]
        rw [Equiv.swap_apply_right, ite_eq_left rfl]
      · have hne2 : a.val ≠ i.val + 1 := fun h => haj (Fin.ext h)
        rw [ite_eq_right hne2, Equiv.swap_apply_of_ne_of_ne hai haj]
  have h_int : (-2 : ℤ) ≤ ((σ k').val : ℤ) - ((σ k).val : ℤ) ∧
      ((σ k').val : ℤ) - ((σ k).val : ℤ) ≤ 2 := by
    have hk'v : k'.val = k.val + 1 := rfl
    rw [h_val k', h_val k, hk'v]
    split_ifs <;> omega
  have h_real : (-2 : ℝ) ≤ ((σ k').val : ℝ) - ((σ k).val : ℝ) ∧
      ((σ k').val : ℝ) - ((σ k).val : ℝ) ≤ 2 := by
    exact_mod_cast h_int
  change |((σ k').val : ℝ) - ((σ k).val : ℝ)| ≤ 2
  exact abs_le.mpr h_real

lemma pos_shift_mem_forwardTubeConeFlat {n : ℕ} (i : Fin n)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    spacetimeFlatCLE n (t • adjCoincVec n i + s • adjBaseVec n) ∈ forwardTubeConeFlat n := by
  let y := t • adjCoincVec n i + s • adjBaseVec n
  have hz : (fun k μ => (y k μ : ℂ) * Complex.I) ∈ forward_tube_n n := by
    intro k hk
    have h_im : (fun μ => -((((y k μ : ℂ) * Complex.I) -
        ((y ⟨k.val + 1, hk⟩ μ : ℂ) * Complex.I)).im)) =
        fun μ => if μ = 0 then (if k = i then s else t + s) else 0 := by
      ext μ
      by_cases hμ : μ = 0
      · subst hμ
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, ↓reduceIte]
        have hd1 := adjCoincVec_diff i k hk
        have hd2 := adjBaseVec_diff k hk
        dsimp [y]
        have h_lin : -(t * adjCoincVec n i k 0 + s * adjBaseVec n k 0 -
            (t * adjCoincVec n i ⟨k.val + 1, hk⟩ 0 + s * adjBaseVec n ⟨k.val + 1, hk⟩ 0)) =
            t * (adjCoincVec n i ⟨k.val + 1, hk⟩ 0 - adjCoincVec n i k 0) +
              s * (adjBaseVec n ⟨k.val + 1, hk⟩ 0 - adjBaseVec n k 0) := by ring
        rw [h_lin, hd1, hd2]
        by_cases hki : k = i <;> simp [hki]
      · simp [y, adjCoincVec, adjBaseVec, hμ]
    change (fun μ => -((((y k μ : ℂ) * Complex.I) -
      ((y ⟨k.val + 1, hk⟩ μ : ℂ) * Complex.I)).im)) ∈ forward_light_cone
    rw [h_im]
    have hpos : 0 < (if k = i then s else t + s) := by split_ifs <;> linarith
    refine ⟨by simpa using hpos, ?_⟩
    rw [minkowskiInner_explicit]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, sub_zero]
    exact mul_pos hpos hpos
  have htd := (mem_tubeDomain_forwardTubeConeFlat_iff n (fun k μ => (y k μ : ℂ) * Complex.I)).mpr hz
  have him : (fun p => (spacetimeFlatCLE_C n (fun k μ => (y k μ : ℂ) * Complex.I) p).im) =
      spacetimeFlatCLE n y := by
    ext p
    simp [spacetimeFlatCLE_C, spacetimeFlatLinearEquivC, spacetimeFlatCLE, spacetimeFlatLinearEquiv]
  exact him ▸ htd

lemma neg_shift_swap_mem_forwardTubeConeFlat {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    {t u : ℝ} (hu : 0 < u) (hut : 3 * u < t) :
    let σ := Equiv.swap i ⟨i.val + 1, hi⟩
    spacetimeFlatCLE n ((t • adjCoincVec n i - u • adjBaseVec n) ∘ σ) ∈ forwardTubeConeFlat n := by
  intro σ
  let y := (t • adjCoincVec n i - u • adjBaseVec n) ∘ σ
  have hz : (fun k μ => (y k μ : ℂ) * Complex.I) ∈ forward_tube_n n := by
    intro k hk
    have h_w_swap : (adjCoincVec n i ∘ σ) = adjCoincVec n i := adjCoincVec_comp_swap i hi
    let c_k : ℝ := y ⟨k.val + 1, hk⟩ 0 - y k 0
    have hc_pos : 0 < c_k := by
      dsimp [c_k, y]
      have hw : adjCoincVec n i (σ ⟨k.val + 1, hk⟩) 0 - adjCoincVec n i (σ k) 0 =
          if k = i then 0 else 1 := by
        have h1 := congrFun (congrFun h_w_swap ⟨k.val + 1, hk⟩) 0
        have h2 := congrFun (congrFun h_w_swap k) 0
        dsimp only [Function.comp_apply] at h1 h2
        rw [h1, h2, adjCoincVec_diff]
      by_cases hki : k = i
      · subst hki
        have hk_eq : (⟨k.val + 1, hk⟩ : Fin n) = ⟨k.val + 1, hi⟩ := rfl
        rw [hk_eq] at hw ⊢
        rw [ite_eq_left rfl] at hw
        have hd_at := adjBaseVec_swap_diff_at k hi
        dsimp only [σ, Function.comp_apply] at hd_at hw ⊢
        have h_lin : t * adjCoincVec n k ((Equiv.swap k ⟨k.val + 1, hi⟩) ⟨k.val + 1, hi⟩) 0 -
            u * adjBaseVec n ((Equiv.swap k ⟨k.val + 1, hi⟩) ⟨k.val + 1, hi⟩) 0 -
            (t * adjCoincVec n k ((Equiv.swap k ⟨k.val + 1, hi⟩) k) 0 -
              u * adjBaseVec n ((Equiv.swap k ⟨k.val + 1, hi⟩) k) 0) =
            t * (adjCoincVec n k ((Equiv.swap k ⟨k.val + 1, hi⟩) ⟨k.val + 1, hi⟩) 0 -
              adjCoincVec n k ((Equiv.swap k ⟨k.val + 1, hi⟩) k) 0) -
            u * (adjBaseVec n ((Equiv.swap k ⟨k.val + 1, hi⟩) ⟨k.val + 1, hi⟩) 0 -
              adjBaseVec n ((Equiv.swap k ⟨k.val + 1, hi⟩) k) 0) := by ring
        rw [h_lin, hw, hd_at]
        linarith
      · have hd_bd := (abs_le.mp (adjBaseVec_swap_diff_abs_le_two i hi k hk)).2
        dsimp only [σ, Function.comp_apply] at hd_bd hw ⊢
        rw [ite_eq_right hki] at hw
        have hu_le : u * (adjBaseVec n ((Equiv.swap i ⟨i.val + 1, hi⟩) ⟨k.val + 1, hk⟩) 0 -
            adjBaseVec n ((Equiv.swap i ⟨i.val + 1, hi⟩) k) 0) ≤ u * 2 :=
          mul_le_mul_of_nonneg_left hd_bd hu.le
        have h_lin : t * adjCoincVec n i ((Equiv.swap i ⟨i.val + 1, hi⟩) ⟨k.val + 1, hk⟩) 0 -
            u * adjBaseVec n ((Equiv.swap i ⟨i.val + 1, hi⟩) ⟨k.val + 1, hk⟩) 0 -
            (t * adjCoincVec n i ((Equiv.swap i ⟨i.val + 1, hi⟩) k) 0 -
              u * adjBaseVec n ((Equiv.swap i ⟨i.val + 1, hi⟩) k) 0) =
            t * (adjCoincVec n i ((Equiv.swap i ⟨i.val + 1, hi⟩) ⟨k.val + 1, hk⟩) 0 -
              adjCoincVec n i ((Equiv.swap i ⟨i.val + 1, hi⟩) k) 0) -
            u * (adjBaseVec n ((Equiv.swap i ⟨i.val + 1, hi⟩) ⟨k.val + 1, hk⟩) 0 -
              adjBaseVec n ((Equiv.swap i ⟨i.val + 1, hi⟩) k) 0) := by ring
        rw [h_lin, hw]
        linarith
    have h_im : (fun μ => -((((y k μ : ℂ) * Complex.I) -
        ((y ⟨k.val + 1, hk⟩ μ : ℂ) * Complex.I)).im)) =
        fun μ => if μ = 0 then c_k else 0 := by
      ext μ
      by_cases hμ : μ = 0
      · subst hμ
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, ↓reduceIte, c_k]
        ring
      · simp [y, adjCoincVec, adjBaseVec, hμ]
    change (fun μ => -((((y k μ : ℂ) * Complex.I) -
      ((y ⟨k.val + 1, hk⟩ μ : ℂ) * Complex.I)).im)) ∈ forward_light_cone
    rw [h_im]
    refine ⟨by simpa using hc_pos, ?_⟩
    rw [minkowskiInner_explicit]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, sub_zero]
    exact mul_pos hc_pos hc_pos
  have htd := (mem_tubeDomain_forwardTubeConeFlat_iff n (fun k μ => (y k μ : ℂ) * Complex.I)).mpr hz
  have him : (fun p => (spacetimeFlatCLE_C n (fun k μ => (y k μ : ℂ) * Complex.I) p).im) =
      spacetimeFlatCLE n y := by
    ext p
    simp [spacetimeFlatCLE_C, spacetimeFlatLinearEquivC, spacetimeFlatCLE, spacetimeFlatLinearEquiv]
  exact him ▸ htd

lemma tsupport_schwartzCutoffSeq_subset (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (k : ℕ) :
    tsupport (schwartzCutoffSeq n f k : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
      tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) := by
  refine closure_mono fun x hx h0 => hx ?_
  rw [schwartzCutoffSeq_apply, h0, mul_zero]

lemma isOpen_adjSpacelikeSet {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    IsOpen { x : Fin n → Fin 4 → ℝ | is_spacelike (x i - x ⟨i.val + 1, hi⟩) } := by
  have h_eq : { x : Fin n → Fin 4 → ℝ | is_spacelike (x i - x ⟨i.val + 1, hi⟩) } =
      { x | (x i 0 - x ⟨i.val + 1, hi⟩ 0) ^ 2 -
          (x i 1 - x ⟨i.val + 1, hi⟩ 1) ^ 2 -
          (x i 2 - x ⟨i.val + 1, hi⟩ 2) ^ 2 -
          (x i 3 - x ⟨i.val + 1, hi⟩ 3) ^ 2 < 0 } := by
    ext x
    simp only [Set.mem_ofPred_eq, is_spacelike, minkowskiInner_explicit, Pi.sub_apply, sq]
  rw [h_eq]
  refine isOpen_lt ?_ continuous_const
  fun_prop

def zRectAdj {n : ℕ} (i : Fin n) (x : Fin n → Fin 4 → ℝ) (t₀ s : ℝ) (ζ : ℂ) :
    Fin n → Fin 4 → ℂ :=
  fun k μ =>
    if μ = 0 then
      ζ * (x k 0 : ℂ) + ((t₀ • adjCoincVec n i + s • adjBaseVec n) k 0 : ℂ) * Complex.I
    else
      (x k μ : ℂ)

private lemma cs_unit_three {e₁ e₂ e₃ a₁ a₂ a₃ : ℝ} (he : e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 = 1) :
    (-(e₁ * a₁ + e₂ * a₂ + e₃ * a₃)) ^ 2 ≤ a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 := by
  have h_id : (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * (e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2) -
      (-(e₁ * a₁ + e₂ * a₂ + e₃ * a₃)) ^ 2 =
      (a₁ * e₂ - a₂ * e₁) ^ 2 + (a₂ * e₃ - a₃ * e₂) ^ 2 + (a₃ * e₁ - a₁ * e₃) ^ 2 := by
    ring
  rw [he, mul_one] at h_id
  linarith [sq_nonneg (a₁ * e₂ - a₂ * e₁), sq_nonneg (a₂ * e₃ - a₃ * e₂),
    sq_nonneg (a₃ * e₁ - a₁ * e₃)]

private lemma exists_unit_dir_spacelike (d₀ : Fin 4 → ℝ) (hd₀ : is_spacelike d₀) :
    ∃ (r μ_gap e₁ e₂ e₃ : ℝ), 0 < r ∧ 0 < μ_gap ∧ μ_gap = r - |d₀ 0| ∧
      e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 = 1 ∧ |e₁| ≤ 1 ∧ |e₂| ≤ 1 ∧ |e₃| ≤ 1 ∧
      -(e₁ * d₀ 1 + e₂ * d₀ 2 + e₃ * d₀ 3) = r := by
  have hd₀_sl : d₀ 0 ^ 2 < d₀ 1 ^ 2 + d₀ 2 ^ 2 + d₀ 3 ^ 2 := by
    have h := hd₀
    rw [is_spacelike, minkowskiInner_explicit] at h
    linarith [h]
  obtain ⟨S_sq, hS_def⟩ : ∃ S_sq : ℝ, S_sq = d₀ 1 ^ 2 + d₀ 2 ^ 2 + d₀ 3 ^ 2 := ⟨_, rfl⟩
  have hS_pos : 0 < S_sq := lt_of_le_of_lt (sq_nonneg (d₀ 0)) (hS_def ▸ hd₀_sl)
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = Real.sqrt S_sq := ⟨_, rfl⟩
  have hr_pos : 0 < r := hr_def ▸ Real.sqrt_pos.mpr hS_pos
  have hr_sq : r ^ 2 = S_sq := by rw [hr_def]; exact Real.sq_sqrt hS_pos.le
  have hd₀0_lt_r : |d₀ 0| < r := by
    have hsq : |d₀ 0| ^ 2 < r ^ 2 := by rw [sq_abs, hr_sq, hS_def]; exact hd₀_sl
    by_contra h_ge
    have hr_le : r ≤ |d₀ 0| := le_of_not_gt h_ge
    have h_le_sq : r ^ 2 ≤ |d₀ 0| ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le 2
    linarith
  obtain ⟨e₁, he₁_def⟩ : ∃ e₁ : ℝ, e₁ = -d₀ 1 / r := ⟨_, rfl⟩
  obtain ⟨e₂, he₂_def⟩ : ∃ e₂ : ℝ, e₂ = -d₀ 2 / r := ⟨_, rfl⟩
  obtain ⟨e₃, he₃_def⟩ : ∃ e₃ : ℝ, e₃ = -d₀ 3 / r := ⟨_, rfl⟩
  have he : e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 = 1 := by
    rw [he₁_def, he₂_def, he₃_def]
    field_simp [hr_pos.ne']
    rw [hr_sq, hS_def]
  have he_abs : ∀ (a b d : ℝ), a ^ 2 + b ^ 2 + d ^ 2 = 1 → |a| ≤ 1 := by
    intro a b d h1
    have hsq : |a| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg b, sq_nonneg d]
    by_contra hgt
    have hlt : (1 : ℝ) < |a| := lt_of_not_ge hgt
    have hgt_sq : (1 : ℝ) ^ 2 < |a| ^ 2 := pow_lt_pow_left₀ hlt zero_le_one two_ne_zero
    linarith
  have he₁_abs : |e₁| ≤ 1 := he_abs e₁ e₂ e₃ he
  have he₂_abs : |e₂| ≤ 1 := he_abs e₂ e₁ e₃ (by linear_combination he)
  have he₃_abs : |e₃| ≤ 1 := he_abs e₃ e₁ e₂ (by linear_combination he)
  have he_dot : -(e₁ * d₀ 1 + e₂ * d₀ 2 + e₃ * d₀ 3) = r := by
    rw [he₁_def, he₂_def, he₃_def]
    field_simp [hr_pos.ne']
    rw [hr_sq, hS_def]
    ring
  exact ⟨r, r - |d₀ 0|, e₁, e₂, e₃, hr_pos, by linarith, rfl,
    he, he₁_abs, he₂_abs, he₃_abs, he_dot⟩

private lemma exists_boost_cs_params {M₀ μ_gap δ₀ t₀ : ℝ}
    (hM₀ : 1 ≤ M₀) (hμ : 0 < μ_gap)
    (hδ₀_gap : δ₀ ≤ μ_gap / (1056 * M₀)) (ht₀ : 0 < t₀) (ht₀_le : t₀ ≤ 1) :
    ∃ (c_q s_q : ℝ), 0 < c_q ∧ 0 < s_q ∧ c_q ^ 2 + s_q ^ 2 = 1 ∧
      s_q * M₀ < (1 / 24) * (c_q * t₀) ∧ δ₀ * (c_q * t₀) ≤ (1 / 32) * μ_gap * s_q := by
  have hM₀_pos : 0 < M₀ := by linarith
  obtain ⟨D_q, hDq_def⟩ : ∃ D_q : ℝ, D_q = 64 * M₀ + 2 * t₀ := ⟨_, rfl⟩
  have hDq_pos : 0 < D_q := by rw [hDq_def]; positivity
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = t₀ / D_q := ⟨_, rfl⟩
  have hq_pos : 0 < q := hq_def ▸ div_pos ht₀ hDq_pos
  have hq_mul : q * D_q = t₀ := by rw [hq_def]; exact div_mul_cancel₀ t₀ hDq_pos.ne'
  have hq_lt_half : q < 1 / 2 := by
    rw [hq_def, div_lt_iff₀ hDq_pos, hDq_def]
    linarith
  have hq_sq_lt : q ^ 2 < 1 / 4 := by
    have h1 := pow_lt_pow_left₀ hq_lt_half hq_pos.le two_ne_zero
    norm_num at h1
    exact h1
  obtain ⟨D_cs, hDcs_def⟩ : ∃ D_cs : ℝ, D_cs = 1 + q ^ 2 := ⟨_, rfl⟩
  have hDcs_pos : 0 < D_cs := by rw [hDcs_def]; positivity
  obtain ⟨c_q, hcq_def⟩ : ∃ c_q : ℝ, c_q = (1 - q ^ 2) / D_cs := ⟨_, rfl⟩
  obtain ⟨s_q, hsq_def⟩ : ∃ s_q : ℝ, s_q = 2 * q / D_cs := ⟨_, rfl⟩
  have hcq_pos : 0 < c_q := hcq_def ▸ div_pos (by linarith) hDcs_pos
  have hsq_pos : 0 < s_q := hsq_def ▸ div_pos (by positivity) hDcs_pos
  have hcs_pos : c_q ^ 2 + s_q ^ 2 = 1 := by
    rw [hcq_def, hsq_def, hDcs_def]
    field_simp [(by rw [← hDcs_def]; exact hDcs_pos.ne' : 1 + q ^ 2 ≠ 0)]
    ring
  have hsqM_lt : s_q * M₀ < (1 / 24) * (c_q * t₀) := by
    have h64 : q * (64 * M₀) ≤ q * D_q :=
      mul_le_mul_of_nonneg_left (by rw [hDq_def]; linarith) hq_pos.le
    have h2qM : (2 * q) * M₀ ≤ t₀ / 32 := by linarith
    have h34 : (3 / 4 : ℝ) * t₀ < (1 - q ^ 2) * t₀ :=
      mul_lt_mul_of_pos_right (by linarith) ht₀
    have h_num : (2 * q) * M₀ < (1 / 24) * ((1 - q ^ 2) * t₀) := by linarith
    have hl : s_q * M₀ = ((2 * q) * M₀) / D_cs := by rw [hsq_def]; ring
    have hr : (1 / 24) * (c_q * t₀) = ((1 / 24) * ((1 - q ^ 2) * t₀)) / D_cs := by
      rw [hcq_def]; ring
    rw [hl, hr]
    exact div_lt_div_of_pos_right h_num hDcs_pos
  have hcq_le_33 : c_q * t₀ ≤ 33 * M₀ * s_q := by
    have hDq_le : q * D_q ≤ q * (66 * M₀) :=
      mul_le_mul_of_nonneg_left (by rw [hDq_def]; linarith) hq_pos.le
    have h1_le : (1 - q ^ 2) * t₀ ≤ 1 * t₀ :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg q]) ht₀.le
    have h_num : (1 - q ^ 2) * t₀ ≤ 33 * M₀ * (2 * q) := by linarith
    have hl : c_q * t₀ = ((1 - q ^ 2) * t₀) / D_cs := by rw [hcq_def]; ring
    have hr : 33 * M₀ * s_q = (33 * M₀ * (2 * q)) / D_cs := by rw [hsq_def]; ring
    rw [hl, hr]
    exact div_le_div_of_nonneg_right h_num hDcs_pos.le
  have hδ_cq_le : δ₀ * (c_q * t₀) ≤ (1 / 32) * μ_gap * s_q := by
    have h1 : δ₀ * (c_q * t₀) ≤ (μ_gap / (1056 * M₀)) * (33 * M₀ * s_q) :=
      mul_le_mul hδ₀_gap hcq_le_33 (mul_pos hcq_pos ht₀).le (by positivity)
    have h2 : (μ_gap / (1056 * M₀)) * (33 * M₀ * s_q) = (1 / 32) * μ_gap * s_q := by
      field_simp [hM₀_pos.ne']
      ring
    linarith
  exact ⟨c_q, s_q, hcq_pos, hsq_pos, hcs_pos, hsqM_lt, hδ_cq_le⟩

private lemma zRectAdj_swap_fwd_of_params {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    {x : Fin n → Fin 4 → ℝ} {r μ_gap e₁ e₂ e₃ M₀ δ₀ t₀ s c_q s_q : ℝ} {ζ : ℂ}
    (hμ_pos : 0 < μ_gap) (hδ₀_pos : 0 < δ₀) (ht₀ : 0 < t₀)
    (hcq_pos : 0 < c_q) (hsq_pos : 0 < s_q)
    (hcs_neg : c_q ^ 2 + (-s_q) ^ 2 = 1) (he : e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 = 1)
    (hsqM_lt : s_q * M₀ < (1 / 24) * (c_q * t₀))
    (hδ_cq_le : δ₀ * (c_q * t₀) ≤ (1 / 32) * μ_gap * s_q)
    (h_δt_le : δ₀ * t₀ ≤ (1 / 8) * t₀)
    (hs : |s| < δ₀ * t₀) (hζ_re32 : |ζ.re| ≤ 3 / 2)
    (h_sp_bd : r - 3 * μ_gap / 8 <
      -(e₁ * (x i 1 - x ⟨i.val + 1, hi⟩ 1) + e₂ * (x i 2 - x ⟨i.val + 1, hi⟩ 2) +
        e₃ * (x i 3 - x ⟨i.val + 1, hi⟩ 3)))
    (h_all_bd : ∀ a b : Fin n, ∀ μ : Fin 4, |x a μ - x b μ| < M₀)
    (h_sp_abs : ∀ a b : Fin n,
      |e₁ * (x a 1 - x b 1) + e₂ * (x a 2 - x b 2) + e₃ * (x a 3 - x b 3)| ≤ 3 * M₀)
    (h_im_prod : ∀ a b : Fin n, |ζ.im * (x a 0 - x b 0)| < δ₀ * t₀ / 2)
    (h_re_d0 : |ζ.re * (x i 0 - x ⟨i.val + 1, hi⟩ 0)| < r - 3 * μ_gap / 4) :
    complexBoostCS hcs_neg he • (zRectAdj i x t₀ s ζ ∘ Equiv.swap i ⟨i.val + 1, hi⟩) ∈
      forward_tube_n n := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  let Z := zRectAdj i x t₀ s ζ
  intro k hk
  let k' : Fin n := ⟨k.val + 1, hk⟩
  let w : Fin 4 → ℂ := (Z ∘ σ) k - (Z ∘ σ) k'
  have h_smul : (complexBoostCS hcs_neg he • (Z ∘ σ)) k -
      (complexBoostCS hcs_neg he • (Z ∘ σ)) k' =
      (complexBoostCS hcs_neg he).val.val.mulVec w :=
    (smul_sub_lorentz (complexBoostCS hcs_neg he) ((Z ∘ σ) k) ((Z ∘ σ) k')).symm
  change (fun μ => -(((complexBoostCS hcs_neg he • (Z ∘ σ)) k -
    (complexBoostCS hcs_neg he • (Z ∘ σ)) k') μ).im) ∈ forward_light_cone
  rw [h_smul]
  have hw1_im : (w 1).im = 0 := by simp [w, Z, zRectAdj]
  have hw2_im : (w 2).im = 0 := by simp [w, Z, zRectAdj]
  have hw3_im : (w 3).im = 0 := by simp [w, Z, zRectAdj]
  have hw1_re : (w 1).re = x (σ k) 1 - x (σ k') 1 := by simp [w, Z, zRectAdj]
  have hw2_re : (w 2).re = x (σ k) 2 - x (σ k') 2 := by simp [w, Z, zRectAdj]
  have hw3_re : (w 3).re = x (σ k) 3 - x (σ k') 3 := by simp [w, Z, zRectAdj]
  have hw0_re : (w 0).re = ζ.re * (x (σ k) 0 - x (σ k') 0) := by
    simp [w, Z, zRectAdj, Complex.mul_re]
    ring
  have h_w_swap : adjCoincVec n i ∘ σ = adjCoincVec n i := adjCoincVec_comp_swap i hi
  have hw_coinc : adjCoincVec n i (σ k') 0 - adjCoincVec n i (σ k) 0 =
      if k = i then 0 else 1 := by
    have h1 := congrFun (congrFun h_w_swap k') 0
    have h2 := congrFun (congrFun h_w_swap k) 0
    dsimp only [Function.comp_apply] at h1 h2
    rw [h1, h2, adjCoincVec_diff i k hk]
  have hw0_im : -(w 0).im = -ζ.im * (x (σ k) 0 - x (σ k') 0) +
      t₀ * (adjCoincVec n i (σ k') 0 - adjCoincVec n i (σ k) 0) +
      s * (adjBaseVec n (σ k') 0 - adjBaseVec n (σ k) 0) := by
    simp [w, Z, zRectAdj, Complex.mul_im]
    ring
  refine complexBoostCS_temporal_mem_forward_light_cone hcs_neg he w hw1_im hw2_im hw3_im ?_
  rw [abs_neg, abs_of_pos hsq_pos, hw0_re, hw1_re, hw2_re, hw3_re]
  have h_neg_c : -(c_q * (w 0).im) = c_q * (-(w 0).im) := by ring
  rw [h_neg_c, hw0_im, hw_coinc]
  by_cases hki : k = i
  · subst hki
    have hk'_eq : k' = j := rfl
    rw [ite_eq_left rfl, hk'_eq]
    have hσi : σ k = j := Equiv.swap_apply_left k j
    have hσj : σ j = k := Equiv.swap_apply_right k j
    rw [hσi, hσj]
    have hd_base : adjBaseVec n k 0 - adjBaseVec n j 0 = -1 := by
      have hb := adjBaseVec_diff k hi
      dsimp [j]
      linarith
    rw [hd_base]
    have him_abs := (abs_lt.mp (h_im_prod j k)).2
    have hs_abs := (abs_lt.mp hs).2
    have h_im_low : -((3 / 2 : ℝ) * (δ₀ * t₀)) < -ζ.im * (x j 0 - x k 0) + t₀ * 0 + s * (-1) := by
      linarith
    have hc_mul := mul_lt_mul_of_pos_left h_im_low hcq_pos
    have hc_eq : c_q * (-((3 / 2 : ℝ) * (δ₀ * t₀))) = -((3 / 2 : ℝ) * (δ₀ * (c_q * t₀))) := by
      ring
    rw [hc_eq] at hc_mul
    have h_c_low : -((3 / 64 : ℝ) * (μ_gap * s_q)) <
        c_q * (-ζ.im * (x j 0 - x k 0) + t₀ * 0 + s * (-1)) := by
      linarith [hδ_cq_le]
    have h_re_jk : |ζ.re * (x j 0 - x k 0)| < r - 3 * μ_gap / 4 := by
      have h_eq_abs : |ζ.re * (x j 0 - x k 0)| = |ζ.re * (x k 0 - x j 0)| := by
        rw [← abs_neg]
        congr 1
        ring
      rwa [h_eq_abs]
    have h_lhs_lt : s_q * |ζ.re * (x j 0 - x k 0)| < s_q * (r - 3 * μ_gap / 4) :=
      mul_lt_mul_of_pos_left h_re_jk hsq_pos
    have h_sp_mul : s_q * (r - 3 * μ_gap / 8) <
        s_q * (-(e₁ * (x k 1 - x j 1) + e₂ * (x k 2 - x j 2) + e₃ * (x k 3 - x j 3))) :=
      mul_lt_mul_of_pos_left h_sp_bd hsq_pos
    have h_μsq_pos : 0 < μ_gap * s_q := mul_pos hμ_pos hsq_pos
    have h_alg : - (-s_q) * (e₁ * (x j 1 - x k 1) + e₂ * (x j 2 - x k 2) +
        e₃ * (x j 3 - x k 3)) =
        s_q * (-(e₁ * (x k 1 - x j 1) + e₂ * (x k 2 - x j 2) + e₃ * (x k 3 - x j 3))) := by
      ring
    have h_alg2 : s_q * (r - 3 * μ_gap / 8) - s_q * (r - 3 * μ_gap / 4) =
        (3 / 8 : ℝ) * (μ_gap * s_q) := by ring
    linarith
  · rw [ite_eq_right hki]
    have him_abs := (abs_lt.mp (h_im_prod (σ k) (σ k'))).2
    have h_u_bd := adjBaseVec_swap_diff_abs_le_two i hi k hk
    dsimp only [σ, Function.comp_apply] at h_u_bd
    have hs_u : |s * (adjBaseVec n (σ k') 0 - adjBaseVec n (σ k) 0)| ≤ 2 * (δ₀ * t₀) := by
      rw [abs_mul]
      have h1 := mul_le_mul hs.le h_u_bd (abs_nonneg _) (mul_pos hδ₀_pos ht₀).le
      linarith
    have hs_u_low := (abs_le.mp hs_u).1
    have h_im_low : (11 / 16 : ℝ) * t₀ <
        -ζ.im * (x (σ k) 0 - x (σ k') 0) + t₀ * 1 +
          s * (adjBaseVec n (σ k') 0 - adjBaseVec n (σ k) 0) := by
      linarith
    have hc_mul := mul_lt_mul_of_pos_left h_im_low hcq_pos
    have hc_eq : c_q * ((11 / 16 : ℝ) * t₀) = (11 / 16 : ℝ) * (c_q * t₀) := by ring
    rw [hc_eq] at hc_mul
    have h_re_bd : |ζ.re * (x (σ k) 0 - x (σ k') 0)| ≤ (3 / 2) * M₀ := by
      rw [abs_mul]
      exact mul_le_mul hζ_re32 (h_all_bd (σ k) (σ k') 0).le (abs_nonneg _) (by norm_num)
    have h_sre : s_q * |ζ.re * (x (σ k) 0 - x (σ k') 0)| ≤ (3 / 2) * (s_q * M₀) := by
      have hm := mul_le_mul_of_nonneg_left h_re_bd hsq_pos.le
      linarith
    have h_sp_neg := neg_abs_le (e₁ * (x (σ k) 1 - x (σ k') 1) +
      e₂ * (x (σ k) 2 - x (σ k') 2) + e₃ * (x (σ k) 3 - x (σ k') 3))
    have h_sp_k := h_sp_abs (σ k) (σ k')
    have h_ssp : - (-s_q) * (e₁ * (x (σ k) 1 - x (σ k') 1) +
        e₂ * (x (σ k) 2 - x (σ k') 2) + e₃ * (x (σ k) 3 - x (σ k') 3)) ≥
        -(3 * (s_q * M₀)) := by
      have h_eq_s : - (-s_q) * (e₁ * (x (σ k) 1 - x (σ k') 1) +
          e₂ * (x (σ k) 2 - x (σ k') 2) + e₃ * (x (σ k) 3 - x (σ k') 3)) =
          s_q * (e₁ * (x (σ k) 1 - x (σ k') 1) +
            e₂ * (x (σ k) 2 - x (σ k') 2) + e₃ * (x (σ k) 3 - x (σ k') 3)) := by ring
      have hm := mul_le_mul_of_nonneg_left
        ((neg_le_neg h_sp_k).trans h_sp_neg) hsq_pos.le
      linarith
    have h_ct_pos : 0 < c_q * t₀ := mul_pos hcq_pos ht₀
    linarith [hsqM_lt]

lemma exists_adjSpacelike_ball_rect_mem_extended_tube {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    {x₀ : Fin n → Fin 4 → ℝ} (hx₀ : is_spacelike (x₀ i - x₀ ⟨i.val + 1, hi⟩)) :
    ∃ (ρ δ₀ : ℝ), 0 < ρ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 8 ∧
      Metric.ball x₀ ρ ⊆ { x | is_spacelike (x i - x ⟨i.val + 1, hi⟩) } ∧
      ∀ {x : Fin n → Fin 4 → ℝ}, x ∈ Metric.ball x₀ ρ →
        ∀ {t₀ s : ℝ}, 0 < t₀ → t₀ ≤ 1 → |s| < δ₀ * t₀ →
          ∃ (a_rect b_rect : ℝ), 1 < a_rect ∧ 0 < b_rect ∧
            ∀ (ζ : ℂ), |ζ.re| < a_rect → |ζ.im| < b_rect →
              zRectAdj i x t₀ s ζ ∈ extended_tube_n n ∧
              (zRectAdj i x t₀ s ζ ∘ Equiv.swap i ⟨i.val + 1, hi⟩) ∈ extended_tube_n n := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  obtain ⟨r, μ_gap, e₁, e₂, e₃, hr_pos, hμ_pos, hμ_def,
    he, he₁_abs, he₂_abs, he₃_abs, he_dot_d₀⟩ :=
    exists_unit_dir_spacelike (x₀ i - x₀ j) hx₀
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = μ_gap / 16 := ⟨_, rfl⟩
  have hρ_pos : 0 < ρ := by rw [hρ_def]; positivity
  obtain ⟨M₀, hM₀_def⟩ : ∃ M₀ : ℝ, M₀ = 2 * (‖x₀‖ + ρ) + 1 := ⟨_, rfl⟩
  have hM₀_ge1 : 1 ≤ M₀ := by
    have hnn := norm_nonneg x₀
    rw [hM₀_def]
    linarith
  have hM₀_pos : 0 < M₀ := by linarith
  obtain ⟨δ₀, hδ₀_def⟩ : ∃ δ₀ : ℝ, δ₀ = min (1 / 8) (μ_gap / (1056 * M₀)) := ⟨_, rfl⟩
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀_def]; exact lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 8 := hδ₀_def ▸ min_le_left _ _
  have hδ₀_gap : δ₀ ≤ μ_gap / (1056 * M₀) := hδ₀_def ▸ min_le_right _ _
  have h_ball_props : ∀ {x : Fin n → Fin 4 → ℝ}, x ∈ Metric.ball x₀ ρ →
      (|x i 0 - x j 0| < r - 7 * μ_gap / 8) ∧
      (r - 3 * μ_gap / 8 < -(e₁ * (x i 1 - x j 1) + e₂ * (x i 2 - x j 2) +
        e₃ * (x i 3 - x j 3))) ∧
      (∀ a b : Fin n, ∀ μ : Fin 4, |x a μ - x b μ| < M₀) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h_coord_diff : ∀ k : Fin n, ∀ μ : Fin 4, |x k μ - x₀ k μ| < ρ := by
      intro k μ
      have h1 : ‖(x - x₀) k μ‖ ≤ ‖x - x₀‖ :=
        (norm_le_pi_norm ((x - x₀) k) μ).trans (norm_le_pi_norm (x - x₀) k)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans_lt hx
    have h_d_diff : ∀ μ : Fin 4, |(x i μ - x j μ) - (x₀ i μ - x₀ j μ)| < μ_gap / 8 := by
      intro μ
      have h_eq : (x i μ - x j μ) - (x₀ i μ - x₀ j μ) =
          (x i μ - x₀ i μ) - (x j μ - x₀ j μ) := by ring
      rw [h_eq]
      have h1 := abs_sub (x i μ - x₀ i μ) (x j μ - x₀ j μ)
      have hi_bd := h_coord_diff i μ
      have hj_bd := h_coord_diff j μ
      linarith [hρ_def]
    have hd0_bd : |x i 0 - x j 0| < r - 7 * μ_gap / 8 := by
      have h1 := abs_add_le (x₀ i 0 - x₀ j 0) ((x i 0 - x j 0) - (x₀ i 0 - x₀ j 0))
      have h_sum : (x₀ i 0 - x₀ j 0) + ((x i 0 - x j 0) - (x₀ i 0 - x₀ j 0)) =
          x i 0 - x j 0 := by ring
      rw [h_sum] at h1
      have h_d0_eq : (x₀ i - x₀ j) 0 = x₀ i 0 - x₀ j 0 := rfl
      rw [h_d0_eq] at hμ_def
      linarith [h_d_diff 0, hμ_def]
    have h_sp_bd : r - 3 * μ_gap / 8 <
        -(e₁ * (x i 1 - x j 1) + e₂ * (x i 2 - x j 2) + e₃ * (x i 3 - x j 3)) := by
      let δ₁ := (x i 1 - x j 1) - (x₀ i 1 - x₀ j 1)
      let δ₂ := (x i 2 - x j 2) - (x₀ i 2 - x₀ j 2)
      let δ₃ := (x i 3 - x j 3) - (x₀ i 3 - x₀ j 3)
      have h_id : -(e₁ * (x i 1 - x j 1) + e₂ * (x i 2 - x j 2) + e₃ * (x i 3 - x j 3)) =
          r - (e₁ * δ₁ + e₂ * δ₂ + e₃ * δ₃) := by
        dsimp [δ₁, δ₂, δ₃]
        have hd1 : (x₀ i - x₀ j) 1 = x₀ i 1 - x₀ j 1 := rfl
        have hd2 : (x₀ i - x₀ j) 2 = x₀ i 2 - x₀ j 2 := rfl
        have hd3 : (x₀ i - x₀ j) 3 = x₀ i 3 - x₀ j 3 := rfl
        rw [hd1, hd2, hd3] at he_dot_d₀
        linear_combination he_dot_d₀
      have h_a1 : |e₁ * δ₁| ≤ |δ₁| := by
        rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right he₁_abs (abs_nonneg δ₁)
      have h_a2 : |e₂ * δ₂| ≤ |δ₂| := by
        rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right he₂_abs (abs_nonneg δ₂)
      have h_a3 : |e₃ * δ₃| ≤ |δ₃| := by
        rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right he₃_abs (abs_nonneg δ₃)
      have h_tri : |e₁ * δ₁ + e₂ * δ₂ + e₃ * δ₃| ≤ |e₁ * δ₁| + |e₂ * δ₂| + |e₃ * δ₃| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h_le := le_abs_self (e₁ * δ₁ + e₂ * δ₂ + e₃ * δ₃)
      have hd1_lt : |δ₁| < μ_gap / 8 := h_d_diff 1
      have hd2_lt : |δ₂| < μ_gap / 8 := h_d_diff 2
      have hd3_lt : |δ₃| < μ_gap / 8 := h_d_diff 3
      linarith
    have h_all_bd : ∀ a b : Fin n, ∀ μ : Fin 4, |x a μ - x b μ| < M₀ := by
      intro a b μ
      have hx_norm : ‖x‖ < ‖x₀‖ + ρ := by
        calc ‖x‖ = ‖x₀ + (x - x₀)‖ := congrArg norm (by abel)
          _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
          _ < ‖x₀‖ + ρ := by linarith
      have ha : |x a μ| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (x a) μ).trans (norm_le_pi_norm x a)
      have hb : |x b μ| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (x b) μ).trans (norm_le_pi_norm x b)
      have h_sub := abs_sub (x a μ) (x b μ)
      linarith [hM₀_def]
    exact ⟨hd0_bd, h_sp_bd, h_all_bd⟩
  have hB_sub : Metric.ball x₀ ρ ⊆ { x | is_spacelike (x i - x j) } := by
    intro x hx
    obtain ⟨hd0_bd, h_sp_bd, _⟩ := h_ball_props hx
    obtain ⟨σ_d, hσ_def⟩ :
        ∃ σ_d : ℝ, σ_d = -(e₁ * (x i 1 - x j 1) + e₂ * (x i 2 - x j 2) +
          e₃ * (x i 3 - x j 3)) := ⟨_, rfl⟩
    rw [← hσ_def] at h_sp_bd
    have h_lt : |x i 0 - x j 0| < σ_d := by linarith
    have h_sq_lt : (x i 0 - x j 0) ^ 2 < σ_d ^ 2 := by
      rw [← sq_abs (x i 0 - x j 0)]
      exact pow_lt_pow_left₀ h_lt (abs_nonneg _) two_ne_zero
    have h_cs : σ_d ^ 2 ≤ (x i 1 - x j 1) ^ 2 + (x i 2 - x j 2) ^ 2 + (x i 3 - x j 3) ^ 2 := by
      rw [hσ_def]
      exact cs_unit_three he
    rw [Set.mem_ofPred_eq, is_spacelike, minkowskiInner_explicit]
    simp only [Pi.sub_apply, sq] at h_sq_lt h_cs ⊢
    linarith
  refine ⟨ρ, δ₀, hρ_pos, hδ₀_pos, hδ₀_le, hB_sub, ?_⟩
  intro x hx t₀ s ht₀ ht₀_le hs
  obtain ⟨hd0_bd, h_sp_bd, h_all_bd⟩ := h_ball_props hx
  obtain ⟨a_rect, ha_def⟩ : ∃ a_rect : ℝ, a_rect = 1 + min (1 / 2) (μ_gap / (8 * M₀)) := ⟨_, rfl⟩
  obtain ⟨b_rect, hb_def⟩ : ∃ b_rect : ℝ, b_rect = δ₀ * t₀ / (2 * M₀) := ⟨_, rfl⟩
  have ha_gt1 : 1 < a_rect := by
    have h_min : 0 < min (1 / 2) (μ_gap / (8 * M₀)) := lt_min (by norm_num) (by positivity)
    linarith [ha_def]
  have ha_le_32 : a_rect ≤ 3 / 2 := by
    have h1 : min (1 / 2) (μ_gap / (8 * M₀)) ≤ 1 / 2 := min_le_left _ _
    linarith [ha_def]
  have ha_le_gap : a_rect ≤ 1 + μ_gap / (8 * M₀) := by
    have h1 : min (1 / 2) (μ_gap / (8 * M₀)) ≤ μ_gap / (8 * M₀) := min_le_right _ _
    linarith [ha_def]
  have hb_pos : 0 < b_rect := by rw [hb_def]; positivity
  obtain ⟨c_q, s_q, hcq_pos, hsq_pos, hcs_pos, hsqM_lt, hδ_cq_le⟩ :=
    exists_boost_cs_params hM₀_ge1 hμ_pos hδ₀_gap ht₀ ht₀_le
  have hcs_neg : c_q ^ 2 + (-s_q) ^ 2 = 1 := by rw [neg_sq]; exact hcs_pos
  have h_sp_abs : ∀ a b : Fin n,
      |e₁ * (x a 1 - x b 1) + e₂ * (x a 2 - x b 2) + e₃ * (x a 3 - x b 3)| ≤ 3 * M₀ := by
    intro a b
    have h1 : |e₁ * (x a 1 - x b 1)| ≤ M₀ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right he₁_abs (abs_nonneg _)).trans
        (by linarith [h_all_bd a b 1])
    have h2 : |e₂ * (x a 2 - x b 2)| ≤ M₀ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right he₂_abs (abs_nonneg _)).trans
        (by linarith [h_all_bd a b 2])
    have h3 : |e₃ * (x a 3 - x b 3)| ≤ M₀ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right he₃_abs (abs_nonneg _)).trans
        (by linarith [h_all_bd a b 3])
    have h_tri := (abs_add_le (e₁ * (x a 1 - x b 1) + e₂ * (x a 2 - x b 2))
      (e₃ * (x a 3 - x b 3))).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  refine ⟨a_rect, b_rect, ha_gt1, hb_pos, ?_⟩
  intro ζ hζ_re hζ_im
  let Z := zRectAdj i x t₀ s ζ
  have h_im_prod : ∀ a b : Fin n, |ζ.im * (x a 0 - x b 0)| < δ₀ * t₀ / 2 := by
    intro a b
    rw [abs_mul]
    have h1 : |ζ.im| * |x a 0 - x b 0| < b_rect * M₀ :=
      mul_lt_mul_of_nonneg_of_pos' hζ_im.le (h_all_bd a b 0) (abs_nonneg _) hb_pos
    have h2 : b_rect * M₀ = δ₀ * t₀ / 2 := by
      rw [hb_def]
      field_simp [hM₀_pos.ne']
    linarith
  have h_re_d0 : |ζ.re * (x i 0 - x j 0)| < r - 3 * μ_gap / 4 := by
    rw [abs_mul]
    have hd0_M : |x i 0 - x j 0| < M₀ := h_all_bd i j 0
    by_cases hre1 : |ζ.re| ≤ 1
    · have h1 : |ζ.re| * |x i 0 - x j 0| ≤ 1 * |x i 0 - x j 0| :=
        mul_le_mul_of_nonneg_right hre1 (abs_nonneg _)
      linarith
    · have h_sub_pos : 0 < |ζ.re| - 1 := by linarith
      have h_sub_le : |ζ.re| - 1 ≤ μ_gap / (8 * M₀) := by linarith
      have h_prod : (|ζ.re| - 1) * |x i 0 - x j 0| ≤ (μ_gap / (8 * M₀)) * M₀ :=
        mul_le_mul h_sub_le hd0_M.le (abs_nonneg _) (by positivity)
      have h_simp : (μ_gap / (8 * M₀)) * M₀ = μ_gap / 8 := by field_simp [hM₀_pos.ne']
      have h_id : |ζ.re| * |x i 0 - x j 0| =
          |x i 0 - x j 0| + (|ζ.re| - 1) * |x i 0 - x j 0| := by ring
      linarith
  have h_δt_le : δ₀ * t₀ ≤ (1 / 8) * t₀ := mul_le_mul_of_nonneg_right hδ₀_le ht₀.le
  have hZ_fwd : complexBoostCS hcs_pos he • Z ∈ forward_tube_n n := by
    intro k hk
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let w : Fin 4 → ℂ := Z k - Z k'
    have h_smul : (complexBoostCS hcs_pos he • Z) k - (complexBoostCS hcs_pos he • Z) k' =
        (complexBoostCS hcs_pos he).val.val.mulVec w :=
      (smul_sub_lorentz (complexBoostCS hcs_pos he) (Z k) (Z k')).symm
    change (fun μ => -(((complexBoostCS hcs_pos he • Z) k -
      (complexBoostCS hcs_pos he • Z) k') μ).im) ∈ forward_light_cone
    rw [h_smul]
    have hw1_im : (w 1).im = 0 := by simp [w, Z, zRectAdj]
    have hw2_im : (w 2).im = 0 := by simp [w, Z, zRectAdj]
    have hw3_im : (w 3).im = 0 := by simp [w, Z, zRectAdj]
    have hw1_re : (w 1).re = x k 1 - x k' 1 := by simp [w, Z, zRectAdj]
    have hw2_re : (w 2).re = x k 2 - x k' 2 := by simp [w, Z, zRectAdj]
    have hw3_re : (w 3).re = x k 3 - x k' 3 := by simp [w, Z, zRectAdj]
    have hw0_re : (w 0).re = ζ.re * (x k 0 - x k' 0) := by
      simp [w, Z, zRectAdj, Complex.mul_re]
      ring
    have hw0_im : -(w 0).im = -ζ.im * (x k 0 - x k' 0) +
        t₀ * (adjCoincVec n i k' 0 - adjCoincVec n i k 0) +
        s * (adjBaseVec n k' 0 - adjBaseVec n k 0) := by
      simp [w, Z, zRectAdj, Complex.mul_im]
      ring
    refine complexBoostCS_temporal_mem_forward_light_cone hcs_pos he w hw1_im hw2_im hw3_im ?_
    rw [abs_of_pos hsq_pos, hw0_re, hw1_re, hw2_re, hw3_re]
    have h_neg_c : -(c_q * (w 0).im) = c_q * (-(w 0).im) := by ring
    rw [h_neg_c, hw0_im, adjCoincVec_diff i k hk, adjBaseVec_diff k hk]
    by_cases hki : k = i
    · subst hki
      have hk'_eq : k' = j := rfl
      rw [ite_eq_left rfl, hk'_eq]
      have him_abs := (abs_lt.mp (h_im_prod k j)).2
      have hs_abs := (abs_lt.mp hs).1
      have h_im_low : -((3 / 2 : ℝ) * (δ₀ * t₀)) < -ζ.im * (x k 0 - x j 0) + t₀ * 0 + s * 1 := by
        linarith
      have hc_mul := mul_lt_mul_of_pos_left h_im_low hcq_pos
      have hc_eq : c_q * (-((3 / 2 : ℝ) * (δ₀ * t₀))) = -((3 / 2 : ℝ) * (δ₀ * (c_q * t₀))) := by
        ring
      rw [hc_eq] at hc_mul
      have h_c_low : -((3 / 64 : ℝ) * (μ_gap * s_q)) <
          c_q * (-ζ.im * (x k 0 - x j 0) + t₀ * 0 + s * 1) := by
        linarith [hδ_cq_le]
      have h_lhs_lt : s_q * |ζ.re * (x k 0 - x j 0)| < s_q * (r - 3 * μ_gap / 4) :=
        mul_lt_mul_of_pos_left h_re_d0 hsq_pos
      have h_sp_mul : s_q * (r - 3 * μ_gap / 8) <
          s_q * (-(e₁ * (x k 1 - x j 1) + e₂ * (x k 2 - x j 2) + e₃ * (x k 3 - x j 3))) :=
        mul_lt_mul_of_pos_left h_sp_bd hsq_pos
      have h_μsq_pos : 0 < μ_gap * s_q := mul_pos hμ_pos hsq_pos
      have h_alg : - s_q * (e₁ * (x k 1 - x j 1) + e₂ * (x k 2 - x j 2) + e₃ * (x k 3 - x j 3)) =
          s_q * (-(e₁ * (x k 1 - x j 1) + e₂ * (x k 2 - x j 2) + e₃ * (x k 3 - x j 3))) := by
        ring
      have h_alg2 : s_q * (r - 3 * μ_gap / 8) - s_q * (r - 3 * μ_gap / 4) =
          (3 / 8 : ℝ) * (μ_gap * s_q) := by ring
      linarith
    · rw [ite_eq_right hki]
      have him_abs := (abs_lt.mp (h_im_prod k k')).2
      have hs_abs := (abs_lt.mp hs).1
      have h_im_low : (13 / 16 : ℝ) * t₀ < -ζ.im * (x k 0 - x k' 0) + t₀ * 1 + s * 1 := by
        linarith
      have hc_mul := mul_lt_mul_of_pos_left h_im_low hcq_pos
      have hc_eq : c_q * ((13 / 16 : ℝ) * t₀) = (13 / 16 : ℝ) * (c_q * t₀) := by ring
      rw [hc_eq] at hc_mul
      have h_re_bd : |ζ.re * (x k 0 - x k' 0)| ≤ (3 / 2) * M₀ := by
        rw [abs_mul]
        have h1 : |ζ.re| ≤ 3 / 2 := by linarith
        exact mul_le_mul h1 (h_all_bd k k' 0).le (abs_nonneg _) (by norm_num)
      have h_sre : s_q * |ζ.re * (x k 0 - x k' 0)| ≤ (3 / 2) * (s_q * M₀) := by
        have hm := mul_le_mul_of_nonneg_left h_re_bd hsq_pos.le
        linarith
      have h_sp_le := le_abs_self (e₁ * (x k 1 - x k' 1) + e₂ * (x k 2 - x k' 2) +
        e₃ * (x k 3 - x k' 3))
      have h_sp_k := h_sp_abs k k'
      have h_ssp : s_q * (e₁ * (x k 1 - x k' 1) + e₂ * (x k 2 - x k' 2) +
          e₃ * (x k 3 - x k' 3)) ≤ 3 * (s_q * M₀) := by
        have hm := mul_le_mul_of_nonneg_left (h_sp_le.trans h_sp_k) hsq_pos.le
        linarith
      have h_ct_pos : 0 < c_q * t₀ := mul_pos hcq_pos ht₀
      linarith [hsqM_lt]
  have hZ_swap_fwd : complexBoostCS hcs_neg he • (Z ∘ σ) ∈ forward_tube_n n :=
    zRectAdj_swap_fwd_of_params i hi hμ_pos hδ₀_pos ht₀ hcq_pos hsq_pos hcs_neg he
      hsqM_lt hδ_cq_le h_δt_le hs (by linarith) h_sp_bd h_all_bd h_sp_abs h_im_prod h_re_d0
  exact ⟨Set.mem_iUnion.mpr ⟨(complexBoostCS hcs_pos he)⁻¹, _, hZ_fwd, inv_smul_smul _ Z⟩,
    Set.mem_iUnion.mpr ⟨(complexBoostCS hcs_neg he)⁻¹, _, hZ_swap_fwd, inv_smul_smul _ (Z ∘ σ)⟩⟩

end Phase2LocalityConverse


end QFT
