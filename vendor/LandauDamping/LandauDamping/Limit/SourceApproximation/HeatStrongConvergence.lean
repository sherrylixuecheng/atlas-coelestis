import LandauDamping.Limit.RegularizerError.HeatDiff
import LandauDamping.Base.FieldTrace.FiberSobolev.YoungConvolution
import LandauDamping.Limit.RegularizerBounded
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Strong `L²` convergence of the velocity heat regularizer -/

namespace LandauDamping
namespace Limit

open FieldTrace Geometry MeasureTheory
open scoped ENNReal Topology ContDiff

noncomputable section

variable {d : ℕ}

/-- The complex-valued normalized heat kernel has `L¹` norm exactly one. -/
theorem eLpNorm_thetaepsHeatC_one {eps : ℝ} (heps : 0 < eps) :
    eLpNorm (fun xi : EuclideanSpace ℝ (Fin d) => (thetaepsHeat eps xi : ℂ)) 1 volume = 1 := by
  have hintR := integrable_thetaepsHeat (n := d) heps
  have hintC : Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat eps xi : ℂ)) := by
    exact Complex.ofRealCLM.integrable_comp hintR
  rw [eLpNorm_one_eq_lintegral_eNorm hintC.aestronglyMeasurable]
  have henorm : ∀ xi : EuclideanSpace ℝ (Fin d),
      ‖(thetaepsHeat eps xi : ℂ)‖ₑ = ENNReal.ofReal (thetaepsHeat eps xi) := by
    intro xi
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (thetaepsHeat_nonneg heps xi)]
  rw [lintegral_congr henorm]
  rw [← ofReal_integral_eq_lintegral_ofReal hintR
    (Filter.Eventually.of_forall fun xi => thetaepsHeat_nonneg heps xi)]
  rw [integral_thetaepsHeat heps, ENNReal.ofReal_one]

/-- The normalized velocity heat convolution, before the spatial cutoff. -/
def heatConvolution (eps : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (eta : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ xi, (thetaepsHeat eps xi : ℂ) * f (eta - xi)

theorem integrable_heatConvolution {eps : ℝ} (heps : 0 < eps)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 volume)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun xi => (thetaepsHeat eps xi : ℂ) * f (eta - xi)) volume := by
  haveI : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
    ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hShift : MemLp (fun xi => f (eta - xi)) 2 volume := by
    simpa only [Function.comp_def] using
      hf.comp_measurePreserving (volume.measurePreserving_sub_left eta)
  exact memLp_one_iff_integrable.mp
    ((memLp_thetaepsHeatC heps).fun_mul hShift)

theorem memLp_heatConvolution {eps : ℝ} (heps : 0 < eps)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 volume) :
    MemLp (heatConvolution eps f) 2 volume := by
  have hK : Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat eps xi : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (integrable_thetaepsHeat heps)
  have hmp := xToEuclidean_measurePreserving d
  have hmp' : MeasurePreserving (euclideanToX (n := d))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (volume : Measure (X d)) :=
    hmp.symm (MeasurableEquiv.toLp 2 (Fin d → ℝ))
  obtain ⟨_, hmem, _⟩ := young_convolution_L2_X
    ((memLp_one_iff_integrable.mpr hK).comp_measurePreserving hmp)
    (hf.comp_measurePreserving hmp)
  have heq : (fun x : X d => ∫ xi : X d,
      (thetaepsHeat eps (xToEuclidean xi) : ℂ) * f (xToEuclidean (x - xi))) =
      (heatConvolution eps f) ∘ xToEuclidean := by
    funext x
    exact hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (fun z => (thetaepsHeat eps z : ℂ) * f (xToEuclidean x - z))
  change MemLp (fun x : X d => ∫ xi : X d,
    (thetaepsHeat eps (xToEuclidean xi) : ℂ) * f (xToEuclidean (x - xi))) 2 volume at hmem
  rw [heq] at hmem
  have hRoundTrip : (heatConvolution eps f ∘ xToEuclidean) ∘ euclideanToX =
      heatConvolution eps f := by
    funext eta
    change heatConvolution eps f (xToEuclidean (euclideanToX eta)) =
      heatConvolution eps f eta
    rw [xToEuclidean_euclideanToX]
  have hBack : MemLp ((heatConvolution eps f ∘ xToEuclidean) ∘ euclideanToX) 2 volume :=
    hmem.comp_measurePreserving hmp'
  rwa [hRoundTrip] at hBack

theorem eLpNorm_heatConvolution_le {eps : ℝ} (heps : 0 < eps)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm (heatConvolution eps f) 2 volume ≤ eLpNorm f 2 volume := by
  have hK : Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat eps xi : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (integrable_thetaepsHeat heps)
  have h : eLpNorm (heatConvolution eps f) 2 volume ≤
      eLpNorm (fun xi : EuclideanSpace ℝ (Fin d) => (thetaepsHeat eps xi : ℂ)) 1 volume
        * eLpNorm f 2 volume :=
    young_convolution_L2_E (memLp_one_iff_integrable.mpr hK) hf
  rwa [eLpNorm_thetaepsHeatC_one heps, one_mul] at h

theorem heatConvolution_sub {eps : ℝ} (heps : 0 < eps)
    {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    heatConvolution eps (f - g) = heatConvolution eps f - heatConvolution eps g := by
  funext eta
  simp only [heatConvolution, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_heatConvolution heps hf eta)
    (integrable_heatConvolution heps hg eta)

-- The imported real/complex scalar instances are definitionally equal; expose that equality
-- when elaborating the operator norm of the derivative.
set_option backward.isDefEq.respectTransparency false in
theorem eLpNorm_heatConvolution_sub_smooth_le {eps : ℝ} (heps : 0 < eps)
    (heps1 : eps ≤ 1) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    eLpNorm (heatConvolution eps g - g) 2 volume ≤
      ENNReal.ofReal (FunctionSpaces.heatMomentConst d 0 * eps) *
        eLpNorm (fun eta => ‖fderiv ℝ g eta‖) 2 volume := by
  have hK : Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat eps xi : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (integrable_thetaepsHeat heps)
  have hmass : (∫ xi : EuclideanSpace ℝ (Fin d), (thetaepsHeat eps xi : ℂ)) = 1 := by
    calc
      _ = Complex.ofRealCLM (∫ xi : EuclideanSpace ℝ (Fin d), thetaepsHeat eps xi) :=
        Complex.ofRealCLM.integral_comp_comm (integrable_thetaepsHeat heps)
      _ = 1 := by simp [integral_thetaepsHeat heps]
  have hmom : Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      ‖(thetaepsHeat eps xi : ℂ)‖ * ‖xi‖) := by
    simpa [Complex.norm_real, abs_of_nonneg (thetaepsHeat_nonneg heps _)] using
      (integrable_thetaepsHeat_jbr_mul_norm heps heps1 (q := 0) le_rfl)
  have hmomle : (∫ xi : EuclideanSpace ℝ (Fin d),
      ‖(thetaepsHeat eps xi : ℂ)‖ * ‖xi‖) ≤ FunctionSpaces.heatMomentConst d 0 * eps := by
    simpa [Complex.norm_real, abs_of_nonneg (thetaepsHeat_nonneg heps _)] using
      (integral_thetaepsHeat_jbr_mul_norm_le heps heps1 (q := 0) le_rfl)
  have hgrad : MemLp (fun eta => ‖fderiv ℝ g eta‖) 2 volume :=
    (hg.continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport
      (hgc.fderiv (𝕜 := ℝ)).norm
  exact FunctionSpaces.eLpNorm_kernel_convolution_sub_self_le hK hmass hmom hmomle
    (hg.of_le (by norm_num)) hgrad
    (integrable_heatConvolution heps (hg.continuous.memLp_of_hasCompactSupport hgc))

/-- Density comparison; only the approximating function pays for a derivative estimate. -/
theorem eLpNorm_heatConvolution_sub_compare {eps : ℝ} (heps : 0 < eps)
    {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    eLpNorm (heatConvolution eps f - f) 2 volume ≤
      eLpNorm (f - g) 2 volume + eLpNorm (heatConvolution eps g - g) 2 volume +
        eLpNorm (f - g) 2 volume := by
  have heq : heatConvolution eps f - f =
      (heatConvolution eps (f - g) + (heatConvolution eps g - g)) + (g - f) := by
    rw [heatConvolution_sub heps hf hg]
    abel
  rw [heq]
  calc
    _ ≤ eLpNorm (heatConvolution eps (f - g) + (heatConvolution eps g - g)) 2 volume +
        eLpNorm (g - f) 2 volume := eLpNorm_add_le (p := 2) (by norm_num)
    _ ≤ (eLpNorm (heatConvolution eps (f - g)) 2 volume +
        eLpNorm (heatConvolution eps g - g) 2 volume) + eLpNorm (g - f) 2 volume :=
      add_le_add (eLpNorm_add_le (p := 2) (by norm_num)) le_rfl
    _ ≤ _ := by
      rw [eLpNorm_sub_comm g f]
      exact add_le_add (add_le_add (eLpNorm_heatConvolution_le heps (hf.sub hg)) le_rfl) le_rfl

set_option backward.isDefEq.respectTransparency false in
/-- Strong heat convergence on all of `L²`, without an additional derivative assumption. -/
theorem tendsto_eLpNorm_heatConvolution_sub_self
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 volume) :
    Filter.Tendsto (fun eps => eLpNorm (heatConvolution eps f - f) 2 volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro e he
  by_cases hetop : e = ⊤
  · subst e
    exact Filter.Eventually.of_forall fun _ => le_top
  have her : 0 < e.toReal := ENNReal.toReal_pos he.ne' hetop
  let delta : ℝ := e.toReal / 4
  have hd : 0 < delta := div_pos her (by norm_num)
  obtain ⟨g, hgc, hg, hfg⟩ := hf.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hd
  have hgm : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
  have hgrad : MemLp (fun eta => ‖fderiv ℝ g eta‖) 2 volume :=
    (hg.continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport
      (hgc.fderiv (𝕜 := ℝ)).norm
  let B := eLpNorm (fun eta => ‖fderiv ℝ g eta‖) 2 volume
  let M := FunctionSpaces.heatMomentConst d 0 * B.toReal
  have hM : 0 ≤ M := mul_nonneg (FunctionSpaces.heatMomentConst_pos d 0).le
    ENNReal.toReal_nonneg
  have hr : 0 < delta / (M + 1) := div_pos hd (by linarith)
  have hnear1 : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), eps < 1 :=
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hnearr : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), eps < delta / (M + 1) :=
    (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hnear1, hnearr] with eps heps heps1 hepsr
  have heps0 : 0 < eps := heps
  have hsmall : M * eps ≤ delta := by
    have h := (le_div_iff₀ (show 0 < M + 1 by linarith)).mp hepsr.le
    nlinarith
  have hsmooth : eLpNorm (heatConvolution eps g - g) 2 volume ≤ ENNReal.ofReal delta := by
    refine (eLpNorm_heatConvolution_sub_smooth_le heps0 heps1.le hg hgc).trans ?_
    change ENNReal.ofReal (FunctionSpaces.heatMomentConst d 0 * eps) * B ≤ _
    have hB : ENNReal.ofReal B.toReal = B := ENNReal.ofReal_toReal hgrad.eLpNorm_ne_top
    rw [← hB,
      ← ENNReal.ofReal_mul (mul_nonneg (FunctionSpaces.heatMomentConst_pos d 0).le heps0.le)]
    apply ENNReal.ofReal_le_ofReal
    change FunctionSpaces.heatMomentConst d 0 * eps * B.toReal ≤ delta
    calc
      _ = M * eps := by dsimp [M]; ring
      _ ≤ delta := hsmall
  calc
    _ ≤ eLpNorm (f - g) 2 volume + eLpNorm (heatConvolution eps g - g) 2 volume +
        eLpNorm (f - g) 2 volume := eLpNorm_heatConvolution_sub_compare heps0 hf hgm
    _ ≤ ENNReal.ofReal delta + ENNReal.ofReal delta + ENNReal.ofReal delta :=
      add_le_add (add_le_add hfg hsmooth) hfg
    _ = ENNReal.ofReal (delta + delta + delta) := by
      rw [ENNReal.ofReal_add (by positivity) hd.le, ENNReal.ofReal_add hd.le hd.le]
    _ ≤ e := by
      rw [← ENNReal.ofReal_toReal hetop]
      apply ENNReal.ofReal_le_ofReal
      dsimp [delta]
      linarith

end
end Limit
end LandauDamping
