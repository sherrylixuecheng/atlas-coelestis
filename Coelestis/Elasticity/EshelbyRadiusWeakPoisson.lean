import LiebThirring.Analysis.FundamentalSolutionIntegrability
import LiebThirring.Analysis.FundamentalSolutionRegularization

/-!
# EA-14 · Weak Laplacian of the Euclidean radius kernel

For compactly supported twice continuously differentiable tests in three
Euclidean dimensions, the weak Laplacian of the distance to any fixed
pole is twice the inverse distance. A smooth radius regularization and
dominated convergence pass the Laplacian identity across the pole.
This kernel occurs in the scalar-potential representation of the elastic
inclusion of Eshelby (1957), DOI 10.1098/rspa.1957.0133, cited as background.
The statement concerns the kernel needed for the nonscalar route.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter InnerProductSpace Laplacian LiebThirring MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

private noncomputable def smoothRadius (ε : ℝ) (x : Position) : ℝ := Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

private noncomputable def smoothRadiusLaplacian (ε : ℝ) (x : Position) : ℝ :=
  (3 - ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) / smoothRadius ε x

private theorem smoothRadius_contDiff (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ 2 (smoothRadius ε) := by
  unfold smoothRadius
  exact ((contDiff_norm_sq ℝ).add contDiff_const).sqrt (fun x => (norm_sq_add_sq_pos hε x).ne')

private theorem laplacian_smoothRadius (ε : ℝ) (hε : 0 < ε) (x : Position) :
    Δ (smoothRadius ε) x = smoothRadiusLaplacian ε x := by
  have hRadius : smoothRadius ε = fun z : Position => (‖z‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) :=
    funext fun z => Real.sqrt_eq_rpow _
  rw [hRadius, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [hessian_norm_sq_add_sq_rpow hε, real_inner_self_eq_norm_sq,
    OrthonormalBasis.norm_eq_one, one_pow, mul_one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, (stdOrthonormalBasis ℝ Position).sum_sq_inner_left]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hDim : Module.finrank ℝ Position = 3 := by simp [Position]
  rw [hDim]
  let q := ‖x‖ ^ 2 + ε ^ 2
  have hq : 0 < q := norm_sq_add_sq_pos hε x
  have hHalf : q ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt q)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow]
  have hThree : q ^ ((1 / 2 : ℝ) - 2) = (q * Real.sqrt q)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 2 = -(1 + 1 / 2) by norm_num,
      Real.rpow_neg hq.le, Real.rpow_add hq, Real.rpow_one, ← Real.sqrt_eq_rpow]
  change 4 * (1 / 2 : ℝ) * (1 / 2 - 1) * q ^ ((1 / 2 : ℝ) - 2) * ‖x‖ ^ 2 +
      (3 : ℝ) * (2 * (1 / 2 : ℝ) * q ^ ((1 / 2 : ℝ) - 1)) =
    (3 - ‖x‖ ^ 2 / q) / Real.sqrt q
  rw [hHalf, hThree]
  field_simp [hq.ne', (Real.sqrt_pos.2 hq).ne']
  ring

private theorem laplacian_smoothRadius_sub (ε : ℝ) (hε : 0 < ε) (x y : Position) :
    Δ (fun z => smoothRadius ε (z - y)) x = smoothRadiusLaplacian ε (x - y) := by
  have he : (fun z => smoothRadius ε (z - y)) = (fun z => smoothRadius ε (y - z)) := by
    funext z
    simp only [smoothRadius, norm_sub_rev]
  rw [he, laplacian_reflect (smoothRadius_contDiff ε hε) y x, laplacian_smoothRadius ε hε]
  simp only [smoothRadiusLaplacian, smoothRadius, norm_sub_rev]

private theorem smoothRadiusLaplacian_bound (ε : ℝ) (hε : 0 < ε) {x : Position} (hx : x ≠ 0) :
    0 ≤ smoothRadiusLaplacian ε x ∧ smoothRadiusLaplacian ε x ≤ 3 * ‖x‖⁻¹ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hq := norm_sq_add_sq_pos hε x
  have hRatio0 : 0 ≤ ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) := div_nonneg (sq_nonneg _) hq.le
  have hRatio1 : ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤ 1 :=
    (div_le_one hq).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hNum : 0 ≤ 3 - ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) := by linarith
  have hR : ‖x‖ ≤ smoothRadius ε x := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨div_nonneg hNum (hr.le.trans hR), ?_⟩
  calc
    _ ≤ 3 / smoothRadius ε x := div_le_div_of_nonneg_right (by linarith) (hr.le.trans hR)
    _ ≤ 3 * ‖x‖⁻¹ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) hr hR

private theorem tendsto_smoothRadius_pairing (y : Position) {φ : Position → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ x, smoothRadius ε (x - y) * Δ φ x) (𝓝[>] 0)
      (𝓝 (∫ x, ‖x - y‖ * Δ φ x)) := by
  have hLap := continuous_laplacian_position hφ
  have hLapc := hasCompactSupport_laplacian_position hφc
  apply tendsto_integral_filter_of_dominated_convergence (fun x => (‖x - y‖ + 1) * ‖Δ φ x‖)
  · filter_upwards with ε
    exact ((show Continuous (fun x : Position => smoothRadius ε (x - y)) by
      unfold smoothRadius; fun_prop).mul hLap).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with ε (hε : 0 < ε) (hε' : ε < 1)
    filter_upwards with x
    have hεSq : ε ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ hε.le zero_le_one).mpr hε'.le
    have hR : smoothRadius ε (x - y) ≤ ‖x - y‖ + 1 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [norm_nonneg (x - y)]⟩
    have hNonneg : 0 ≤ smoothRadius ε (x - y) := Real.sqrt_nonneg _
    rw [norm_mul, Real.norm_of_nonneg hNonneg]
    exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  · have hBound : Continuous (fun x : Position => (‖x - y‖ + 1) * ‖Δ φ x‖) := by
      exact ((continuous_id.sub continuous_const).norm.add continuous_const).mul hLap.norm
    exact hBound.integrable_of_hasCompactSupport hLapc.norm.mul_left
  · filter_upwards with x
    have hC : Continuous (fun ε : ℝ => smoothRadius ε (x - y)) := by
      unfold smoothRadius
      fun_prop
    have hR : Tendsto (fun ε => smoothRadius ε (x - y)) (𝓝[>] 0) (𝓝 ‖x - y‖) := by
      simpa [smoothRadius, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg (x - y))] using
        (hC.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact hR.mul tendsto_const_nhds

private theorem tendsto_smoothRadiusLaplacian_pairing (y : Position) {φ : Position → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ x, smoothRadiusLaplacian ε (x - y) * φ x) (𝓝[>] 0)
      (𝓝 (∫ x, (2 * ‖x - y‖⁻¹) * φ x)) := by
  have hPole := (volume : Measure Position).ae_ne y
  apply tendsto_integral_filter_of_dominated_convergence (fun x => 3 * ‖‖x - y‖⁻¹ * φ x‖)
  · filter_upwards with ε
    exact (show Measurable (fun x => smoothRadiusLaplacian ε (x - y) * φ x) by
      unfold smoothRadiusLaplacian smoothRadius
      fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [hPole] with x hx
    obtain ⟨hL0, hL⟩ := smoothRadiusLaplacian_bound ε hε (sub_ne_zero.mpr hx)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hL0,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  · exact ((locallyIntegrable_inv_norm_sub y).integrable_smul_right_of_hasCompactSupport hφ hφc).norm.const_mul 3
  · filter_upwards [hPole] with x hx
    let r := ‖x - y‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hC : Continuous (fun ε : ℝ => r ^ 2 + ε ^ 2) := by fun_prop
    have hQ : Tendsto (fun ε => r ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (r ^ 2)) := by
      simpa using (hC.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hS : Tendsto (fun ε => Real.sqrt (r ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 r) := by
      simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hr] using hQ.sqrt
    have hRatio : Tendsto (fun ε => r ^ 2 / (r ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have hRaw : Tendsto (fun ε : ℝ => r ^ 2 / (r ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 (r ^ 2 / r ^ 2)) :=
        (tendsto_const_nhds (x := r ^ 2)).div hQ (pow_ne_zero 2 hr.ne')
      rwa [div_self (pow_ne_zero 2 hr.ne')] at hRaw
    have hLap : Tendsto (fun ε : ℝ => (3 - r ^ 2 / (r ^ 2 + ε ^ 2)) / Real.sqrt (r ^ 2 + ε ^ 2))
        (𝓝[>] 0) (𝓝 ((3 - 1) / r)) :=
      ((tendsto_const_nhds (x := (3 : ℝ))).sub hRatio).div hS hr.ne'
    have hLap' : Tendsto (fun ε => smoothRadiusLaplacian ε (x - y))
        (𝓝[>] 0) (𝓝 (2 * ‖x - y‖⁻¹)) := by
      simpa only [smoothRadiusLaplacian, smoothRadius, r, div_eq_mul_inv, show (3 : ℝ) - 1 = 2 by norm_num]
        using hLap
    exact hLap'.mul tendsto_const_nhds

/-- The radius kernel pairs with the Laplacian as twice the inverse-radius kernel. -/
theorem eshelby_radius_weak_poisson (y : Position) (φ : Position → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, ‖x - y‖ * Δ φ x) = ∫ x, (2 * ‖x - y‖⁻¹) * φ x := by
  have hLeft := tendsto_smoothRadius_pairing y hφ hφc
  have hRight := tendsto_smoothRadiusLaplacian_pairing y hφ.continuous hφc
  apply tendsto_nhds_unique hLeft (hRight.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hSmooth : ContDiff ℝ 2 (fun x => smoothRadius ε (x - y)) :=
    (smoothRadius_contDiff ε hε).comp (contDiff_id.sub contDiff_const)
  rw [integral_mul_laplacian_eq_integral_laplacian_mul hSmooth hφ hφc]
  simp_rw [laplacian_smoothRadius_sub ε hε]

end Coelestis.Elasticity
