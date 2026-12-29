import Coelestis.MaterialsResponse.BlochWallCoercivitySharpness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import PDE.Spaces.Sobolev.Boundary.Trace.HalfLine.Core
import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity

/-!
# MR-22 · Nonattainment of the native Bloch-wall threshold

For a nonzero real whole-space H¹ variation orthogonal to the actual
translation mode, the quadratic energy is strictly above the optimal
threshold κ² times its squared L² mass. Equality would force the
adjoint preimages of corrected compact approximants to converge in L²
to the scaled wall image while their first derivatives converge to zero.
A uniform pointwise bound then identifies that image as zero.

The statement concerns native weak H¹ and the actual quadratic form.
-/

set_option autoImplicit false
open Filter MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Topology ENNReal

namespace Coelestis.MaterialsResponse

private noncomputable abbrev ThresholdL2 := Lp ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)

private lemma thresholdLp_sq {F : ThresholdL2} {f : ℝ → ℝ}
    (h : (F : ℝ → ℝ) =ᵐ[volume] f) :
    ‖F‖ ^ 2 = ∫ x, f x ^ 2 :=
  (Lp.norm_sq_eq_integral_sq F).trans
    (integral_congr_ae (h.mono fun _ hx => congrArg (· ^ 2) hx))

private lemma thresholdLp_sub_sq {F G : ThresholdL2} {f g : ℝ → ℝ}
    (hf : (F : ℝ → ℝ) =ᵐ[volume] f) (hg : (G : ℝ → ℝ) =ᵐ[volume] g) :
    ‖F - G‖ ^ 2 = ∫ x, (f x - g x) ^ 2 := by
  apply thresholdLp_sq
  refine (Lp.coeFn_sub F G).trans ?_
  filter_upwards [hf, hg] with x hx hy
  change F x - G x = f x - g x
  rw [hx, hy]

private lemma thresholdLp_limit_of_sq (F : ℕ → ThresholdL2) (G : ThresholdL2)
    (h : Tendsto (fun n => ‖F n - G‖ ^ 2) atTop (𝓝 0)) : Tendsto F atTop (𝓝 G) := by
  apply (tendsto_iff_norm_sub_tendsto_zero).2
  have hs := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp h
  rw [Real.sqrt_zero] at hs
  exact hs.congr fun n => Real.sqrt_sq (norm_nonneg (F n - G))

private lemma compact_wall_image_mem (θ f v : ℝ → ℝ) (α κ : ℝ)
    (hθc : Continuous θ) (hf : HasCompactSupport f)
    (hderiv : ∀ x, HasDerivAt f (v x) x) (hvc : Continuous v) :
    MemLp (fun x => α * v x - κ * Real.cos (θ x) * f x) 2 (volume : Measure ℝ) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hvs : HasCompactSupport v := by
    rw [← show deriv f = v from funext fun x => (hderiv x).deriv]
    exact hf.deriv
  have hcont : Continuous (fun x => α * v x - κ * Real.cos (θ x) * f x) :=
    (hvc.const_mul _).sub (((Real.continuous_cos.comp hθc).const_mul _).mul hfc)
  have hs : HasCompactSupport (fun x => α * v x - κ * Real.cos (θ x) * f x) := by
    change HasCompactSupport (((fun _ : ℝ => α) * v) - (fun x => κ * Real.cos (θ x)) * f)
    exact (hvs.mul_left (f := fun _ : ℝ => α)).sub (hf.mul_left (f := fun x => κ * Real.cos (θ x)))
  exact hcont.memLp_of_hasCompactSupport hs

private lemma compact_value_sq_le_sqrt_integrals (y z : ℝ → ℝ)
    (hys : HasCompactSupport y) (hzc : Continuous z) (hy : ∀ x, HasDerivAt y (z x) x) (x : ℝ) :
    y x ^ 2 ≤ 2 * Real.sqrt (∫ t, y t ^ 2) * Real.sqrt (∫ t, z t ^ 2) := by
  have hEq : deriv y = z := funext fun t => (hy t).deriv
  have hzs : HasCompactSupport z := hEq ▸ hys.deriv
  have hy1 : ContDiff ℝ 1 y := contDiff_one_iff_deriv.2
    ⟨fun t => (hy t).differentiableAt, hEq.symm ▸ hzc⟩
  let f (t : ℝ) := y (t + x)
  let g (t : ℝ) := z (t + x)
  have hshift : ContDiff ℝ 1 (fun t : ℝ => t + x) := by fun_prop
  have hf : ContDiff ℝ 1 f := hy1.comp hshift
  have hfs : HasCompactSupport f := hys.comp_homeomorph (Homeomorph.addRight x)
  have hgs : HasCompactSupport g := hzs.comp_homeomorph (Homeomorph.addRight x)
  have hgg : Continuous g := hzc.comp (continuous_id.add continuous_const)
  have hfg : deriv f = g := by
    funext t
    have h := (hy (t + x)).comp t ((hasDerivAt_id t).add_const x)
    simpa only [f, g, Function.comp_def, id_eq, mul_one] using h.deriv
  have hfInt : Integrable (fun t => f t ^ 2) := by
    apply (hf.continuous.pow 2).integrable_of_hasCompactSupport
    simp only [pow_two]
    change HasCompactSupport (f * f)
    exact hfs.mul_right
  have hgInt : Integrable (fun t => g t ^ 2) := by
    apply (hgg.pow 2).integrable_of_hasCompactSupport
    simp only [pow_two]
    change HasCompactSupport (g * g)
    exact hgs.mul_right
  have hyL : (∫ t in Ioi (0 : ℝ), f t ^ 2) ≤ ∫ t, y t ^ 2 := by
    calc
      _ ≤ ∫ t, f t ^ 2 := setIntegral_le_integral hfInt (ae_of_all _ fun t => sq_nonneg _)
      _ = _ := (measurePreserving_add_right (volume : Measure ℝ) x).integral_comp
        (Homeomorph.addRight x).measurableEmbedding (fun t => y t ^ 2)
  have hzL : (∫ t in Ioi (0 : ℝ), g t ^ 2) ≤ ∫ t, z t ^ 2 := by
    calc
      _ ≤ ∫ t, g t ^ 2 := setIntegral_le_integral hgInt (ae_of_all _ fun t => sq_nonneg _)
      _ = _ := (measurePreserving_add_right (volume : Measure ℝ) x).integral_comp
        (Homeomorph.addRight x).measurableEmbedding (fun t => z t ^ 2)
  have htrace := SobolevSpace.Trace.HalfLine.endpoint_value_sq_le_two_mul_sqrt_integrals hf hfs
  rw [hfg] at htrace
  have h0 : f 0 = y x := by simp only [f, zero_add]
  rw [h0] at htrace
  exact htrace.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hyL) (by norm_num))
    (Real.sqrt_le_sqrt hzL) (Real.sqrt_nonneg _) (by positivity))

private lemma compact_residual_limit
    (α κ : ℝ) (hα : 0 < α) (hκ : 0 < κ)
    (A : ℕ → ThresholdL2) (A₀ : ThresholdL2) (hA : Tendsto A atTop (𝓝 A₀))
    (y z : ℕ → ℝ → ℝ)
    (hys : ∀ n, HasCompactSupport (y n)) (hzc : ∀ n, Continuous (z n))
    (hy : ∀ n x, HasDerivAt (y n) (z n x) x)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hResidual : ∀ n, e n =
      (∫ x, (A n x - κ ^ 2 * y n x) ^ 2) + α ^ 2 * κ ^ 2 * (∫ x, z n x ^ 2)) :
    A₀ = 0 := by
  have hyc (n : ℕ) : Continuous (y n) :=
    continuous_iff_continuousAt.mpr fun x => (hy n x).continuousAt
  have hzs (n : ℕ) : HasCompactSupport (z n) := by
    rw [← show deriv (y n) = z n from funext fun x => (hy n x).deriv]
    exact (hys n).deriv
  have hYmem (n : ℕ) : MemLp (y n) (2 : ℝ≥0∞) (volume : Measure ℝ) :=
    (hyc n).memLp_of_hasCompactSupport (hys n)
  have hZmem (n : ℕ) : MemLp (z n) (2 : ℝ≥0∞) (volume : Measure ℝ) :=
    (hzc n).memLp_of_hasCompactSupport (hzs n)
  let Y (n : ℕ) : ThresholdL2 := (hYmem n).toLp (y n)
  let Z (n : ℕ) : ThresholdL2 := (hZmem n).toLp (z n)
  let R (n : ℕ) := A n - κ ^ 2 • Y n
  let p := α ^ 2 * κ ^ 2
  have hp : 0 < p := mul_pos (pow_pos hα _) (pow_pos hκ _)
  have hY (n : ℕ) : (Y n : ℝ → ℝ) =ᵐ[volume] y n := (hYmem n).coeFn_toLp
  have hZ (n : ℕ) : (Z n : ℝ → ℝ) =ᵐ[volume] z n := (hZmem n).coeFn_toLp
  have hScaledY (n : ℕ) : ((κ ^ 2 • Y n : ThresholdL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => κ ^ 2 * y n x := by
    filter_upwards [Lp.coeFn_smul (κ ^ 2) (Y n), hY n] with x hsmul hx
    change (κ ^ 2 • Y n : ThresholdL2) x = κ ^ 2 * y n x
    rw [hsmul, Pi.smul_apply, hx, smul_eq_mul]
  have hSum (n : ℕ) : e n = ‖R n‖ ^ 2 + p * ‖Z n‖ ^ 2 := by
    rw [hResidual n, thresholdLp_sq (hZ n)]
    change _ = ‖A n - κ ^ 2 • Y n‖ ^ 2 + p * (∫ x, z n x ^ 2)
    rw [thresholdLp_sub_sq (ae_eq_rfl : (A n : ℝ → ℝ) =ᵐ[volume] A n) (hScaledY n)]
  have hR2 : Tendsto (fun n => ‖R n‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun n => sq_nonneg _) fun n => ?_
    rw [hSum n]
    exact le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg _))
  have hZ2 : Tendsto (fun n => ‖Z n‖ ^ 2) atTop (𝓝 0) := by
    have he' := he.div_const p
    rw [zero_div] at he'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he'
      (fun n => sq_nonneg _) fun n => ?_
    apply (le_div_iff₀ hp).2
    rw [hSum n, mul_comm (‖Z n‖ ^ 2) p]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hR0 : Tendsto R atTop (𝓝 0) :=
    thresholdLp_limit_of_sq R 0 (by simpa only [sub_zero] using hR2)
  have hZ0 : Tendsto Z atTop (𝓝 0) :=
    thresholdLp_limit_of_sq Z 0 (by simpa only [sub_zero] using hZ2)
  let Y₀ : ThresholdL2 := (κ ^ 2)⁻¹ • A₀
  have hYlim : Tendsto Y atTop (𝓝 Y₀) := by
    have h := (hA.sub hR0).const_smul ((κ ^ 2)⁻¹)
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    change (κ ^ 2)⁻¹ • (A n - (A n - κ ^ 2 • Y n)) = Y n
    rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hκ.ne'), one_smul]
  have hPoint (x : ℝ) : Tendsto (fun n => y n x) atTop (𝓝 0) := by
    have hZnorm : Tendsto (fun n => ‖Z n‖) atTop (𝓝 0) := by simpa using hZ0.norm
    have hTop : Tendsto (fun n => 2 * ‖Y n‖ * ‖Z n‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hYlim.norm.const_mul 2).mul hZnorm
    have hSq : Tendsto (fun n => y n x ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop
        (fun n => sq_nonneg _) fun n => ?_
      have hh := compact_value_sq_le_sqrt_integrals (y n) (z n) (hys n) (hzc n) (hy n) x
      rw [← thresholdLp_sq (hY n), ← thresholdLp_sq (hZ n),
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hh
      exact hh
    have hh := (Real.continuous_sqrt.tendsto 0).comp hSq
    rw [Real.sqrt_zero] at hh
    have habs : Tendsto (fun n => |y n x|) atTop (𝓝 0) :=
      hh.congr fun n => Real.sqrt_sq_eq_abs _
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using habs
  have hMeasure : TendstoInMeasure volume y atTop (Y₀ : ℝ → ℝ) :=
    TendstoInMeasure.congr_left hY (tendstoInMeasure_of_tendsto_Lp hYlim)
  obtain ⟨σ, hσ, hae⟩ := hMeasure.exists_seq_tendsto_ae
  have hY₀AE : (Y₀ : ℝ → ℝ) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hae] with x hx
    exact tendsto_nhds_unique hx ((hPoint x).comp hσ.tendsto_atTop)
  have hY₀ : Y₀ = 0 := by
    apply Lp.ext
    have hZero : ((0 : ThresholdL2) : ℝ → ℝ) =ᵐ[volume] (fun _ => 0) :=
      Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)
    exact hY₀AE.trans hZero.symm
  change (κ ^ 2)⁻¹ • A₀ = 0 at hY₀
  have h := congrArg (fun Z : ThresholdL2 => κ ^ 2 • Z) hY₀
  simpa only [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hκ.ne'), one_smul, smul_zero] using h

private lemma threshold_axis_measurePreserving :
    MeasurePreserving blochWallTrialAxis volume (domainMeasure 1 Set.univ) := by
  have hAxis : (blochWallTrialAxis : ℝ → ℝ^1) =
      WithLp.toLp 2 ∘ ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    ext t
    simp [PiLp.equivOfUnique_symm_apply]
  rw [hAxis]
  simpa only [domainMeasure, Measure.restrict_univ] using
    (PiLp.volume_preserving_toLp (Fin 1)).comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

private lemma threshold_mass_pos (U : H1Space 1) (hU : U ≠ 0) :
    0 < blochWallH1Mass U := by
  let F := wkpBaseCoordinateCLM U
  let Q : ThresholdL2 :=
    Lp.compMeasurePreserving blochWallTrialAxis threshold_axis_measurePreserving F
  have hF : F ≠ 0 := by
    intro hZero
    apply hU
    apply wkpBaseCoordinateCLM_injective (n := 1) (p := (2 : ℝ≥0∞)) (r := 1) isOpen_univ
    rw [map_zero]
    exact hZero
  have hQ : ‖Q‖ = ‖F‖ := Lp.norm_compMeasurePreserving F threshold_axis_measurePreserving
  have hQae : (Q : ℝ → ℝ) =ᵐ[volume] fun x => (wkpBaseCoordinateCLM U) (blochWallTrialAxis x) :=
    Lp.coeFn_compMeasurePreserving F threshold_axis_measurePreserving
  change 0 < ∫ x, ((wkpBaseCoordinateCLM U) (blochWallTrialAxis x)) ^ 2
  rw [← thresholdLp_sq hQae, hQ]
  exact pow_pos (norm_pos_iff.mpr hF) _

/-- The whole-line Bloch-wall quadratic threshold is strict on nonzero orthogonal native H¹ data. -/
theorem blochWall_H1_threshold_nonattainment (U : H1Space 1) (α κ c : ℝ)
    (hα : 0 < α) (hκ : 0 < κ) (hU : U ≠ 0)
    (hOrth : blochWallH1Pairing U α κ c = 0) :
    κ ^ 2 * blochWallH1Mass U < blochWallH1Square U α κ c := by
  let η (x : ℝ) := (wkpBaseCoordinateCLM U) (blochWallTrialAxis x)
  let d (x : ℝ) := (wkpCoordinateCLM (singleDerivIndex (n := 1) 0) U) (blochWallTrialAxis x)
  let θ (x : ℝ) := 2 * Real.arctan (Real.exp (κ / α * (x - c)))
  let A (f v : ℝ → ℝ) (x : ℝ) := α * v x - κ * Real.cos (θ x) * f x
  have hLower : κ ^ 2 * blochWallH1Mass U ≤ blochWallH1Square U α κ c :=
    blochWall_coercive_orthogonal_H1 U α κ c hα hκ hOrth
  by_contra hStrict
  have hEq : blochWallH1Square U α κ c = κ ^ 2 * blochWallH1Mass U :=
    le_antisymm (not_lt.mp hStrict) hLower
  have hMass : 0 < blochWallH1Mass U := threshold_mass_pos U hU
  obtain ⟨hA₀, f, v, hcompact, hMlim, hApprox⟩ :=
    blochWall_H1_orthogonal_compact_approx U α κ c hα hκ hOrth
  have hθc : Continuous θ := by
    dsimp only [θ]
    fun_prop
  have hAf (n : ℕ) : MemLp (A (f n) (v n)) 2 (volume : Measure ℝ) :=
    compact_wall_image_mem θ (f n) (v n) α κ hθc
      (hcompact n).1 (hcompact n).2.2.1 (hcompact n).2.1
  let P (n : ℕ) : ThresholdL2 := (hAf n).toLp (A (f n) (v n))
  let P₀ : ThresholdL2 := hA₀.toLp (A η d)
  have hP (n : ℕ) : (P n : ℝ → ℝ) =ᵐ[volume] A (f n) (v n) := (hAf n).coeFn_toLp
  have hP₀ : (P₀ : ℝ → ℝ) =ᵐ[volume] A η d := hA₀.coeFn_toLp
  have hPlim : Tendsto P atTop (𝓝 P₀) := by
    apply thresholdLp_limit_of_sq
    exact hApprox.congr fun n => (thresholdLp_sub_sq (hP n) hP₀).symm
  have hQlim : Tendsto (fun n => ∫ x, (A (f n) (v n) x) ^ 2) atTop
      (𝓝 (blochWallH1Square U α κ c)) := by
    have h := hPlim.norm.pow 2
    rw [thresholdLp_sq hP₀] at h
    exact h.congr fun n => thresholdLp_sq (hP n)
  let e (n : ℕ) := (∫ x, (A (f n) (v n) x) ^ 2) - κ ^ 2 * (∫ x, f n x ^ 2)
  have he : Tendsto e atTop (𝓝 0) := by
    have h := hQlim.sub (hMlim.const_mul (κ ^ 2))
    change Tendsto e atTop (𝓝 (blochWallH1Square U α κ c - κ ^ 2 * blochWallH1Mass U)) at h
    rwa [hEq, sub_self] at h
  have hExist (n : ℕ) : ∃ y z : ℝ → ℝ, HasCompactSupport y ∧ Continuous z ∧
      (∀ x, HasDerivAt y (z x) x) ∧
      e n = (∫ x, (A (f n) (v n) x - κ ^ 2 * y x) ^ 2) +
        α ^ 2 * κ ^ 2 * (∫ x, z x ^ 2) :=
    blochWall_compact_adjoint_residual θ (f n) (v n) α κ c hα hκ rfl
      (hcompact n).2.2.1 (hcompact n).2.1 (hcompact n).1 (hcompact n).2.2.2
  classical
  choose y z hys hzc hy hResid using hExist
  have hResidLp (n : ℕ) : e n =
      (∫ x, (P n x - κ ^ 2 * y n x) ^ 2) + α ^ 2 * κ ^ 2 * (∫ x, z n x ^ 2) := by
    rw [hResid n]
    congr 1
    apply integral_congr_ae
    filter_upwards [hP n] with x hx
    change (A (f n) (v n) x - κ ^ 2 * y n x) ^ 2 = _
    rw [hx]
  have hPzero : P₀ = 0 :=
    compact_residual_limit α κ hα hκ P P₀ hPlim y z hys hzc hy e he hResidLp
  have hZeroQ : blochWallH1Square U α κ c = 0 := by
    change (∫ x, (A η d x) ^ 2) = 0
    simp only [← thresholdLp_sq hP₀, hPzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hpos : 0 < κ ^ 2 * blochWallH1Mass U := mul_pos (pow_pos hκ _) hMass
  exact hpos.not_ge (hZeroQ ▸ hLower)

end Coelestis.MaterialsResponse
