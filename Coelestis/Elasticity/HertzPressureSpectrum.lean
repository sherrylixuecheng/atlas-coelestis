import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Coelestis.Elasticity.HertzBoussinesqExterior
import Coelestis.Elasticity.BoussinesqPlanarKernelFourier
import Coelestis.Elasticity.BoussinesqSynthesizedTraction
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# EA-22 · The frequency decay of the square-root Hertz pressure

The transverse marginal of the disk pressure is a truncated parabola, obtained
by integrating a semicircle. Rotation to the frequency axis and Fubini reduce
the planar transform to the interval transform of that parabola. Its explicit
endpoint formula gives inverse-square decay at large angular wavenumber.
Together with boundedness at zero this makes the transform times inverse radius
integrable in the plane. No unweighted L¹ Fourier transform is asserted.
At positive depths, damped moments identify the actual differentiated stresses
and hence their direct traces for the unregularized Hertz pressure.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set MeasureTheory Filter ContinuumMechanics.Contact ContinuumMechanics.Torsion
open scoped FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace Coelestis.Elasticity

/-- Complexification of the real square-root Hertz pressure on the Euclidean plane. -/
noncomputable def hertzPlanarSpectrumLoad (p₀ a : ℝ) (x : ℂ) : ℂ :=
  Complex.ofReal (hertzPressure p₀ a (x.re, x.im))

/-- Marginal across a chord of the contact disk. -/
theorem hertz_pressure_chord_marginal (p₀ : ℝ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ y : ℝ, hertzPressure p₀ a (x, y)) =
      π * p₀ / (2 * a) * max 0 (a ^ 2 - x ^ 2) := by
  have hProfile (y : ℝ) : hertzPressure p₀ a (x, y) =
      p₀ / a * √(a ^ 2 - x ^ 2 - y ^ 2) := by
    unfold hertzPressure
    simp only [Prod.fst, Prod.snd]
    rw [show 1 - (x ^ 2 + y ^ 2) / a ^ 2 = (a ^ 2 - x ^ 2 - y ^ 2) / a ^ 2 by
      field_simp [ha.ne'] <;> ring,
      sqrt_div' _ (sq_nonneg a), sqrt_sq ha.le]
    ring
  simp_rw [hProfile]
  rw [integral_const_mul]
  by_cases hD : 0 < a ^ 2 - x ^ 2
  · rw [max_eq_right hD.le]
    let c := √(a ^ 2 - x ^ 2)
    have hc : 0 < c := sqrt_pos.mpr hD
    have hcSq : c ^ 2 = a ^ 2 - x ^ 2 := sq_sqrt hD.le
    rw [← hcSq]
    have hTrim : (∫ y : ℝ, √(c ^ 2 - y ^ 2)) = ∫ y in Ioc (-c) c, √(c ^ 2 - y ^ 2) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hAbs : c ≤ |y| := by
        by_contra! hn
        obtain ⟨hLo, hHi⟩ := abs_lt.mp hn
        exact hy ⟨hLo, hHi.le⟩
      have hSq := (sq_le_sq₀ hc.le (abs_nonneg y)).mpr hAbs
      rw [sq_abs] at hSq
      exact sqrt_eq_zero'.mpr (sub_nonpos.mpr hSq)
    rw [hTrim, ← intervalIntegral.integral_of_le (by linarith), hertz_full_semicircle c hc]
    ring
  · rw [max_eq_left (le_of_not_gt hD)]
    have hZero (y : ℝ) : √(a ^ 2 - x ^ 2 - y ^ 2) = 0 :=
      sqrt_eq_zero'.mpr (sub_nonpos.mpr ((le_of_not_gt hD).trans (sq_nonneg y)))
    simp only [hZero, integral_zero, mul_zero]

set_option maxHeartbeats 800000 in
private lemma hertz_fourier_load_integrable {p₀ a : ℝ} (hp : 0 < p₀) (ha : 0 < a) :
    Integrable (hertzPlanarSpectrumLoad p₀ a) := by
  let p (q : ℝ × ℝ) := hertzPressure p₀ a q
  have hLoad : (∫ q, p q) = 2 / 3 * π * a ^ 2 * p₀ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := disk a) (f := p)]
    · exact integral_disk_hertz p₀ ha
    · intro q hq
      have hOut : ¬ q.1 ^ 2 + q.2 ^ 2 ≤ a ^ 2 := hq
      have hNum : 1 - (q.1 ^ 2 + q.2 ^ 2) / a ^ 2 ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos ha), one_mul]
        exact (lt_of_not_ge hOut).le
      simp [p, hertzPressure, sqrt_eq_zero'.mpr hNum]
  have hpInt : Integrable p := Integrable.of_integral_ne_zero (hLoad.trans_ne (by positivity))
  have hpC : Integrable (fun q => Complex.ofReal (p q)) := by
    refine hpInt.norm.mono' (by unfold p hertzPressure; fun_prop) (ae_of_all _ fun q => ?_)
    simp [Complex.norm_real]
  exact Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hpC

private lemma hertz_fourier_rotate {p₀ a : ℝ} {ξ : ℂ} (hξ : ξ ≠ 0) :
    𝓕 (hertzPlanarSpectrumLoad p₀ a) ξ =
      𝓕 (hertzPlanarSpectrumLoad p₀ a) (‖ξ‖ : ℂ) := by
  have hNorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  let c : Circle := ⟨ξ / (‖ξ‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg ξ), div_self hNorm])⟩
  have hRot : rotation c (‖ξ‖ : ℂ) = ξ := by
    rw [rotation_apply]
    change (ξ / (‖ξ‖ : ℂ)) * (‖ξ‖ : ℂ) = ξ
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hNorm)
  have hInvariant : (hertzPlanarSpectrumLoad p₀ a) ∘ rotation c =
      hertzPlanarSpectrumLoad p₀ a := by
    funext y
    have hNormY : (rotation c y).re ^ 2 + (rotation c y).im ^ 2 = y.re ^ 2 + y.im ^ 2 := by
      have hSq := congrArg (fun r : ℝ => r ^ 2) ((rotation c).norm_map y)
      change ‖rotation c y‖ ^ 2 = ‖y‖ ^ 2 at hSq
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hSq
      simpa only [pow_two] using hSq
    simp only [Function.comp_apply, hertzPlanarSpectrumLoad, hertzPressure, hNormY]
  calc
    𝓕 (hertzPlanarSpectrumLoad p₀ a) ξ =
        𝓕 (hertzPlanarSpectrumLoad p₀ a) (rotation c (‖ξ‖ : ℂ)) := by rw [hRot]
    _ = 𝓕 ((hertzPlanarSpectrumLoad p₀ a) ∘ rotation c) (‖ξ‖ : ℂ) :=
      (Real.fourier_comp_linearIsometry (rotation c) _ _).symm
    _ = _ := by rw [hInvariant]

private lemma interval_parabola_fourier (a : ℝ) {q : ℂ} (hq : q ≠ 0) :
    (∫ x : ℝ in (-a)..a, Complex.exp (q * x) * ((a : ℂ) ^ 2 - (x : ℂ) ^ 2)) =
      Complex.exp (q * a) * (2 * a / q ^ 2 - 2 / q ^ 3) -
        Complex.exp (-(q * a)) * (-(2 * a) / q ^ 2 - 2 / q ^ 3) := by
  let A (x : ℝ) : ℂ := ((a : ℂ) ^ 2 - (x : ℂ) ^ 2) / q + 2 * x / q ^ 2 - 2 / q ^ 3
  have hD (x : ℝ) :
      HasDerivAt (fun x : ℝ => Complex.exp (q * x) * A x)
        (Complex.exp (q * x) * ((a : ℂ) ^ 2 - (x : ℂ) ^ 2)) x := by
    have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
      simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id x).ofReal_comp
    have hA := (((((hx.pow 2).const_sub ((a : ℂ) ^ 2)).div_const q).add
      ((hx.const_mul (2 : ℂ)).div_const (q ^ 2))).sub_const (2 / q ^ 3))
    have h := ((hx.const_mul q).cexp.mul hA)
    convert h using 1
    simp only [A, Pi.add_apply, Pi.pow_apply]
    norm_num
    field_simp [hq] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
    ((by fun_prop : Continuous fun x : ℝ => Complex.exp (q * x) * ((a : ℂ) ^ 2 - (x : ℂ) ^ 2)).intervalIntegrable _ _)]
  unfold A
  simp only [Complex.ofReal_neg, neg_sq, sub_self, zero_div, zero_add, mul_neg]

/-- Exact interval endpoint formula for the nonzero frequencies of the Hertz pressure. -/
theorem hertz_pressure_fourier_endpoint {p₀ a : ℝ} (hp : 0 < p₀) (ha : 0 < a)
    {ξ : ℂ} (hξ : ξ ≠ 0) :
    let q : ℂ := Complex.ofReal (-(2 * π * ‖ξ‖)) * Complex.I
    𝓕 (hertzPlanarSpectrumLoad p₀ a) ξ =
      Complex.ofReal (π * p₀ / (2 * a)) *
        (Complex.exp (q * a) * (2 * a / q ^ 2 - 2 / q ^ 3) -
          Complex.exp (-(q * a)) * (-(2 * a) / q ^ 2 - 2 / q ^ 3)) := by
  let r := ‖ξ‖
  let q : ℂ := Complex.ofReal (-(2 * π * r)) * Complex.I
  let K (y : ℝ × ℝ) := Complex.exp (q * y.1) * Complex.ofReal (hertzPressure p₀ a y)
  let C : ℂ := Complex.ofReal (π * p₀ / (2 * a))
  have hr : 0 < r := norm_pos_iff.mpr hξ
  have hkr : 0 < 2 * π * r := by positivity
  have hq : q ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hkr.ne')) Complex.I_ne_zero
  have hPhase (x : ℝ) : ‖Complex.exp (q * x)‖ = 1 := by
    simp [q, Complex.norm_exp, Complex.mul_re]
  have hKernel : Integrable (fun y : ℂ => K (Complex.measurableEquivRealProd y)) := by
    apply (hertz_fourier_load_integrable hp ha).norm.mono'
    · unfold K hertzPressure
      fun_prop
    · exact ae_of_all _ fun y => by
        simp only [K, Complex.measurableEquivRealProd_apply, norm_mul, hPhase, one_mul,
          hertzPlanarSpectrumLoad, le_refl]
  have hPair : Integrable K ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).mp hKernel
  have hTransform : 𝓕 (hertzPlanarSpectrumLoad p₀ a) ξ = ∫ y : ℝ × ℝ, K y := by
    rw [hertz_fourier_rotate hξ, Real.fourier_eq',
      ← Complex.volume_preserving_equiv_real_prod.integral_comp' K]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      have hInner : ⟪y, (r : ℂ)⟫_ℝ = y.re * r := by
        rw [real_inner_eq_re_inner ℂ]
        simp [RCLike.inner_apply, Complex.mul_re, mul_comm]
      change Complex.exp (Complex.ofReal (-2 * π * ⟪y, (r : ℂ)⟫_ℝ) * Complex.I) •
        hertzPlanarSpectrumLoad p₀ a y = _
      unfold K hertzPlanarSpectrumLoad q
      rw [hInner]
      simp only [smul_eq_mul, Complex.measurableEquivRealProd_apply]
      congr 2
      push_cast
      ring
  have hMarg (x : ℝ) : (∫ y : ℝ, K (x, y)) =
      Complex.exp (q * x) * Complex.ofReal (π * p₀ / (2 * a) * max 0 (a ^ 2 - x ^ 2)) := by
    unfold K
    simp only [Prod.fst]
    rw [integral_const_mul, integral_complex_ofReal, hertz_pressure_chord_marginal p₀ ha]
  have hTrim :
      (∫ x : ℝ, Complex.exp (q * x) * Complex.ofReal (π * p₀ / (2 * a) * max 0 (a ^ 2 - x ^ 2))) =
        ∫ x in Icc (-a) a, Complex.exp (q * x) * Complex.ofReal (π * p₀ / (2 * a) * max 0 (a ^ 2 - x ^ 2)) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hAbs : a ≤ |x| := by
      by_contra! h
      exact hx (abs_le.mp h.le)
    have hSq := (sq_le_sq₀ ha.le (abs_nonneg x)).mpr hAbs
    rw [sq_abs] at hSq
    simp [max_eq_left (sub_nonpos.mpr hSq)]
  rw [hTransform, Measure.volume_eq_prod, integral_prod _ hPair]
  simp_rw [hMarg]
  rw [hTrim]
  have hSet :
      (∫ x in Icc (-a) a, Complex.exp (q * x) * Complex.ofReal
        (π * p₀ / (2 * a) * max 0 (a ^ 2 - x ^ 2))) =
      ∫ x in Icc (-a) a, C * (Complex.exp (q * x) * ((a : ℂ) ^ 2 - (x : ℂ) ^ 2)) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hAbs := abs_le.mpr hx
    have hSq := (sq_le_sq₀ (abs_nonneg x) ha.le).mpr hAbs
    rw [sq_abs] at hSq
    dsimp only
    rw [max_eq_right (sub_nonneg.mpr hSq)]
    unfold C
    push_cast
    ring
  rw [hSet, integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    interval_parabola_fourier a hq]

/-- Absolute integrability of the actual Hertz pressure spectrum against inverse radius. -/
theorem hertz_pressure_fourier_weighted_integrable {p₀ a : ℝ} (hp : 0 < p₀) (ha : 0 < a) :
    Integrable (fun ξ : ℂ => ‖𝓕 (hertzPlanarSpectrumLoad p₀ a) ξ‖ * ‖ξ‖⁻¹) := by
  let P := 𝓕 (hertzPlanarSpectrumLoad p₀ a)
  let N := ∫ y : ℂ, ‖hertzPlanarSpectrumLoad p₀ a y‖
  let C := π * p₀ / (2 * a)
  let D := C * (4 * a / (2 * π) ^ 2 + 4 / (2 * π) ^ 3)
  let F := (Ioi (1 : ℝ)).indicator (fun r : ℝ => r ^ (-3 : ℝ))
  let K := (Metric.ball (0 : ℂ) 2).indicator (fun x : ℂ => ‖x‖⁻¹)
  have hPMeas : Measurable P := (VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ (hertz_fourier_load_integrable hp ha)).measurable
  have hNN : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  have hCNN : 0 ≤ C := by unfold C; positivity
  have hDNN : 0 ≤ D := by unfold D; positivity
  have hK : Integrable K := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    have hDim : 1 ≤ Module.finrank ℝ ℂ := by norm_num [Complex.finrank_real_complex]
    refine integrableOn_ball_of_norm_le_rpow hDim (α := 1) (C := 1)
      (by norm_num [Complex.finrank_real_complex]) ?_ (by fun_prop)
    exact ae_of_all _ fun y => by
      simp [Real.rpow_neg (norm_nonneg y), Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
  have hF : Integrable (fun ξ : ℂ => F ‖ξ‖) := by
    refine (integrable_fun_norm_addHaar (f := F) (volume : Measure ℂ)).mpr ?_
    have hTail := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one)
    have hInd : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r ^ (-2 : ℝ))) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hTail
    have hEq (t : ℝ) : t • F t = (Ioi (1 : ℝ)).indicator (fun r : ℝ => r ^ (-2 : ℝ)) t := by
      by_cases ht : t ∈ Ioi (1 : ℝ)
      · simp only [F, indicator_of_mem ht, smul_eq_mul]
        have ht0 : 0 < t := zero_lt_one.trans ht
        nth_rewrite 1 [← Real.rpow_one t]
        rw [← Real.rpow_add ht0]
        norm_num
      · simp [F, ht]
    refine (hInd.integrableOn (s := Ioi (0 : ℝ))).congr_fun ?_ measurableSet_Ioi
    intro t ht
    simpa only [Complex.finrank_real_complex, Nat.reduceSub, pow_one] using (hEq t).symm
  have hLarge (ξ : ℂ) (hr : 1 < ‖ξ‖) : ‖P ξ‖ ≤ D / ‖ξ‖ ^ 2 := by
    let r := ‖ξ‖
    let k := 2 * π * r
    let q : ℂ := Complex.ofReal (-k) * Complex.I
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hk : 0 < k := by unfold k; positivity
    have hξ : ξ ≠ 0 := norm_pos_iff.mp hr0
    have hqNorm : ‖q‖ = k := by
      unfold q
      simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
    have hPhase (x : ℝ) : ‖Complex.exp (q * x)‖ = 1 := by
      simp [q, Complex.norm_exp, Complex.mul_re]
    have hTerm₁ : ‖(2 * a : ℂ) / q ^ 2 - 2 / q ^ 3‖ ≤ 2 * a / k ^ 2 + 2 / k ^ 3 := by
      apply (norm_sub_le _ _).trans
      rw [norm_div, norm_div, norm_pow, norm_pow, hqNorm, norm_mul,
        Complex.norm_two, Complex.norm_of_nonneg ha.le]
    have hTerm₂ : ‖(-(2 * a) : ℂ) / q ^ 2 - 2 / q ^ 3‖ ≤ 2 * a / k ^ 2 + 2 / k ^ 3 := by
      apply (norm_sub_le _ _).trans
      rw [norm_div, norm_div, norm_pow, norm_pow, hqNorm, norm_neg, norm_mul,
        Complex.norm_two, Complex.norm_of_nonneg ha.le]
    have hFourier := hertz_pressure_fourier_endpoint hp ha hξ
    change P ξ = (C : ℂ) *
      (Complex.exp (q * a) * (2 * a / q ^ 2 - 2 / q ^ 3) -
        Complex.exp (-(q * a)) * (-(2 * a) / q ^ 2 - 2 / q ^ 3)) at hFourier
    rw [hFourier, norm_mul, Complex.norm_of_nonneg hCNN]
    have hInv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr.le
    calc
      _ ≤ C * ((2 * a / k ^ 2 + 2 / k ^ 3) + (2 * a / k ^ 2 + 2 / k ^ 3)) := by
        apply mul_le_mul_of_nonneg_left _ hCNN
        apply (norm_sub_le _ _).trans
        rw [show -(q * (a : ℂ)) = q * ((-a : ℝ) : ℂ) by push_cast; ring]
        simp only [norm_mul, hPhase, one_mul]
        exact add_le_add hTerm₁ hTerm₂
      _ = C * ((4 * a / (2 * π) ^ 2) / r ^ 2 + (4 / (2 * π) ^ 3) / r ^ 2 * r⁻¹) := by
        unfold k
        field_simp [pi_ne_zero, hr0.ne'] <;> ring
      _ ≤ C * ((4 * a / (2 * π) ^ 2) / r ^ 2 + (4 / (2 * π) ^ 3) / r ^ 2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_of_le_one_right (by positivity) hInv) _) hCNN
      _ = _ := by unfold D r; ring
  have hTarget : Measurable (fun ξ : ℂ => ‖P ξ‖ * ‖ξ‖⁻¹) := by fun_prop
  refine ((hK.const_mul N).add (hF.const_mul D)).mono' hTarget.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  change ‖P ξ‖ * ‖ξ‖⁻¹ ≤ N * K ξ + D * F ‖ξ‖
  by_cases hLargeR : 1 < ‖ξ‖
  · have hFAt : F ‖ξ‖ = ‖ξ‖ ^ (-3 : ℝ) := indicator_of_mem hLargeR _
    rw [hFAt, Real.rpow_neg (norm_nonneg ξ), Real.rpow_ofNat]
    calc
      _ ≤ (D / ‖ξ‖ ^ 2) * ‖ξ‖⁻¹ :=
        mul_le_mul_of_nonneg_right (hLarge ξ hLargeR) (inv_nonneg.mpr (norm_nonneg _))
      _ = D * (‖ξ‖ ^ 3)⁻¹ := by
        field_simp [(zero_lt_one.trans hLargeR).ne'] <;> ring
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hNN
        (indicator_nonneg (fun y _ => inv_nonneg.mpr (norm_nonneg y)) ξ))
  · have hNear : ξ ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (le_of_not_gt hLargeR).trans_lt (by norm_num)
    rw [show K ξ = ‖ξ‖⁻¹ from indicator_of_mem hNear _]
    exact (mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm _ ξ)
      (inv_nonneg.mpr (norm_nonneg _))).trans
      (le_add_of_nonneg_right (mul_nonneg hDNN (indicator_nonneg
        (fun y hy => Real.rpow_nonneg (show 0 ≤ y from (zero_lt_one.trans hy).le) _) _)))


private lemma mode_abs_bound (A B : ℝ) {k z : ℝ} (hk : 0 < k) (hz : 0 ≤ z) :
    |(A / k + B * z) * exp (-k * z)| ≤ (|A| + |B|) / k := by
  have hE : exp (-k * z) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hz)
  have hK : z * exp (-k * z) ≤ 1 / k := by
    apply (le_div_iff₀ hk).2
    have h := (Real.mul_exp_neg_le_exp_neg_one (k * z)).trans (exp_le_one_iff.mpr (by norm_num))
    simpa [neg_mul, mul_comm, mul_left_comm, mul_assoc] using h
  rw [abs_mul, abs_of_pos (exp_pos _)]
  calc
    _ ≤ (|A / k| + |B * z|) * exp (-k * z) :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) (exp_pos _).le
    _ = (|A| / k) * exp (-k * z) + |B| * (z * exp (-k * z)) := by
      rw [add_mul, abs_div, abs_of_pos hk, abs_mul, abs_of_nonneg hz]
      ring
    _ ≤ |A| / k + |B| * (1 / k) :=
      add_le_add (mul_le_of_le_one_right (by positivity) hE)
        (mul_le_mul_of_nonneg_left hK (abs_nonneg _))
    _ = _ := by ring

private lemma weighted_damped_synthesis {P m : ℂ → ℂ} (hP : Measurable P) (hm : Measurable m)
    (hInt : Integrable (fun ξ : ℂ => ‖P ξ‖ * ‖ξ‖⁻¹)) {C : ℝ}
    (hC : 0 ≤ C) (hBound : ∀ ξ, ξ ≠ 0 → ‖m ξ‖ ≤ C * ‖ξ‖⁻¹) :
    Integrable (fun ξ => m ξ * P ξ) ∧
      Tendsto (fun c : ℝ => ∫ ξ : ℂ, m ξ * (Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) * P ξ))
        atTop (𝓝 (∫ ξ : ℂ, m ξ * P ξ)) := by
  have hDom := hInt.const_mul C
  have hAway : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by
    simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℂ)) (0 : ℂ))
  have hMajor : ∀ᵐ ξ : ℂ ∂volume, ‖m ξ * P ξ‖ ≤ C * (‖P ξ‖ * ‖ξ‖⁻¹) := by
    filter_upwards [hAway] with ξ hξ
    rw [norm_mul]
    calc
      _ ≤ (C * ‖ξ‖⁻¹) * ‖P ξ‖ := mul_le_mul_of_nonneg_right (hBound ξ hξ) (norm_nonneg _)
      _ = _ := by ring
  refine ⟨hDom.mono' (hm.mul hP).aestronglyMeasurable hMajor, ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ : ℂ => C * (‖P ξ‖ * ‖ξ‖⁻¹))
    (Eventually.of_forall fun c => by fun_prop) ?_ hDom ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    filter_upwards [hMajor] with ξ hξ
    rw [show m ξ * (Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) * P ξ) =
      Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) * (m ξ * P ξ) by ring]
    calc
      _ ≤ ‖m ξ * P ξ‖ := by
        rw [norm_mul, Complex.norm_of_nonneg (exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hc.le))
      _ ≤ _ := hξ
  · exact ae_of_all _ fun ξ => by
      have hd : Tendsto (fun c : ℝ => -‖ξ‖ ^ 2 / c) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using
          (tendsto_inv_atTop_zero : Tendsto (fun c : ℝ => c⁻¹) atTop (𝓝 0)).const_mul (-‖ξ‖ ^ 2)
      have h := ((Complex.continuous_ofReal.tendsto (exp (0 : ℝ))).comp
        ((continuous_exp.tendsto (0 : ℝ)).comp hd)).mul_const (P ξ)
      simpa only [Function.comp_apply, exp_zero, Complex.ofReal_one, one_mul] using h.const_mul (m ξ)

/-- Both actual Hertz displacement components are absolutely synthesized at every
nonnegative depth. Their Gaussian regularizations converge to those integrals. -/
theorem hertz_pressure_vector_superposition_limit {p₀ a lam μ : ℝ}
    (hp : 0 < p₀) (ha : 0 < a) (hμ : 0 < μ) (hLamμ : 0 < lam + μ)
    (v x : ℂ) {z : ℝ} (hz : 0 ≤ z) :
    let p := fun y : ℂ => hertzPressure p₀ a (y.re, y.im)
    Integrable (boussinesqInwardSpectrum lam μ p x z) ∧
    Integrable (fun ξ : ℂ => (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) *
      (-Complex.I * Complex.ofReal (⟪v, ξ⟫_ℝ / ‖ξ‖)) * 𝓕 (hertzPlanarSpectrumLoad p₀ a) ξ *
      Complex.ofReal (boussinesqLongitudinalMode lam μ (2 * π * ‖ξ‖) 1 z)) ∧
    Tendsto (fun c : ℝ => boussinesqInwardSuperposition lam μ (hertzGaussianPressure c p) x z)
      atTop (𝓝 (boussinesqInwardSuperposition lam μ p x z)) ∧
    Tendsto (fun c : ℝ => boussinesqTangentialSuperposition lam μ (hertzGaussianPressure c p) v x z)
      atTop (𝓝 (boussinesqTangentialSuperposition lam μ p v x z)) := by
  let p := fun y : ℂ => hertzPressure p₀ a (y.re, y.im)
  let P := 𝓕 (hertzPlanarSpectrumLoad p₀ a)
  let H := fun ξ : ℂ => (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ)
  let J := fun ξ : ℂ => -Complex.I * Complex.ofReal (⟪v, ξ⟫_ℝ / ‖ξ‖)
  let w := fun ξ : ℂ => Complex.ofReal (boussinesqInwardMode lam μ (2 * π * ‖ξ‖) 1 z)
  let u := fun ξ : ℂ => Complex.ofReal (boussinesqLongitudinalMode lam μ (2 * π * ‖ξ‖) 1 z)
  let A := (lam + 2 * μ) / (2 * μ * (lam + μ))
  let B := (2 * μ)⁻¹
  let T := -(2 * (lam + μ))⁻¹
  have hpMeas : Measurable p := by unfold p hertzPressure; fun_prop
  have hpBounds (y : ℂ) : 0 ≤ p y ∧ p y ≤ p₀ := by
    have hSqrt : √(1 - (y.re ^ 2 + y.im ^ 2) / a ^ 2) ≤ 1 := by
      rw [sqrt_le_left zero_le_one]
      nlinarith [show 0 ≤ (y.re ^ 2 + y.im ^ 2) / a ^ 2 by positivity]
    exact ⟨mul_nonneg hp.le (sqrt_nonneg _), mul_le_of_le_one_right hp.le hSqrt⟩
  have hpInt : Integrable p := by
    have hNorm (y : ℂ) : ‖hertzPlanarSpectrumLoad p₀ a y‖ = p y :=
      Complex.norm_of_nonneg (hpBounds y).1
    simpa only [hNorm] using (hertz_fourier_load_integrable hp ha).norm
  have hPMeas : Measurable P := (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (hertz_fourier_load_integrable hp ha)).measurable
  have hPInt : Integrable (fun ξ : ℂ => ‖P ξ‖ * ‖ξ‖⁻¹) :=
    hertz_pressure_fourier_weighted_integrable hp ha
  have hH : Measurable H := (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_const.inner continuous_id))).measurable
  have hHUnit (ξ : ℂ) : ‖H ξ‖ = 1 := Circle.norm_coe _
  have hJ : Measurable J := by unfold J; fun_prop
  have hwMeas : Measurable w := by unfold w boussinesqInwardMode; fun_prop
  have huMeas : Measurable u := by unfold u boussinesqLongitudinalMode; fun_prop
  have hwBound (ξ : ℂ) (hξ : ξ ≠ 0) : ‖H ξ * w ξ‖ ≤ ((|A| + |B|) / (2 * π)) * ‖ξ‖⁻¹ := by
    have hr := norm_pos_iff.mpr hξ
    have hk : 0 < 2 * π * ‖ξ‖ := by positivity
    rw [norm_mul, hHUnit, one_mul, show ‖w ξ‖ = |boussinesqInwardMode lam μ (2 * π * ‖ξ‖) 1 z| by
      simp [w, Complex.norm_real, Real.norm_eq_abs]]
    have hForm : boussinesqInwardMode lam μ (2 * π * ‖ξ‖) 1 z =
        (A / (2 * π * ‖ξ‖) + B * z) * exp (-(2 * π * ‖ξ‖) * z) := by
      unfold boussinesqInwardMode A B
      field_simp [pi_ne_zero, hμ.ne', hLamμ.ne', hr.ne'] <;> ring
    rw [hForm, ← div_eq_mul_inv]
    simpa only [div_div] using mode_abs_bound A B hk hz
  have huBound (ξ : ℂ) (hξ : ξ ≠ 0) :
      ‖H ξ * J ξ * u ξ‖ ≤ (‖v‖ * ((|T| + |B|) / (2 * π))) * ‖ξ‖⁻¹ := by
    have hr := norm_pos_iff.mpr hξ
    have hk : 0 < 2 * π * ‖ξ‖ := by positivity
    have hJBound : ‖J ξ‖ ≤ ‖v‖ := by
      unfold J
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hr, div_le_iff₀ hr]
      exact abs_real_inner_le_norm _ _
    rw [norm_mul, norm_mul, hHUnit, one_mul, show ‖u ξ‖ = |boussinesqLongitudinalMode lam μ (2 * π * ‖ξ‖) 1 z| by
      simp [u, Complex.norm_real, Real.norm_eq_abs]]
    have hForm : boussinesqLongitudinalMode lam μ (2 * π * ‖ξ‖) 1 z =
        (T / (2 * π * ‖ξ‖) + B * z) * exp (-(2 * π * ‖ξ‖) * z) := by
      unfold boussinesqLongitudinalMode T B
      field_simp [pi_ne_zero, hμ.ne', hLamμ.ne', hr.ne'] <;> ring
    rw [hForm, mul_assoc ‖v‖, ← div_eq_mul_inv]
    exact mul_le_mul hJBound (by simpa only [div_div] using mode_abs_bound T B hk hz)
      (abs_nonneg _) (norm_nonneg _)
  obtain ⟨hWInt, hWLim⟩ := weighted_damped_synthesis hPMeas (hH.mul hwMeas) hPInt
    (by positivity) hwBound
  obtain ⟨hUInt, hULim⟩ := weighted_damped_synthesis hPMeas ((hH.mul hJ).mul huMeas) hPInt
    (by positivity) huBound
  have hEqW (c : ℝ) (hc : 0 < c) :
      (∫ ξ : ℂ, H ξ * w ξ * (Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) * P ξ)) =
        boussinesqInwardSuperposition lam μ (hertzGaussianPressure c p) x z := by
    unfold boussinesqInwardSuperposition boussinesqInwardSpectrum
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => by
      dsimp only
      rw [(hertz_gaussian_pressure_properties hpMeas hpInt hc hpBounds).2.2.2.2.2]
      change H ξ * w ξ * (Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) * P ξ) =
        H ξ * (Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) * P ξ) * w ξ
      ring
  have hEqU (c : ℝ) (hc : 0 < c) :
      (∫ ξ : ℂ, H ξ * J ξ * u ξ * (Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) * P ξ)) =
        boussinesqTangentialSuperposition lam μ (hertzGaussianPressure c p) v x z := by
    unfold boussinesqTangentialSuperposition
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => by
      dsimp only
      rw [(hertz_gaussian_pressure_properties hpMeas hpInt hc hpBounds).2.2.2.2.2]
      change H ξ * J ξ * u ξ * (Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) * P ξ) =
        H ξ * J ξ * (Complex.ofReal (exp (-‖ξ‖ ^ 2 / c)) * P ξ) * u ξ
      ring
  have hSpectral : P = 𝓕 (fun y => Complex.ofReal (p y)) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hEq : (fun ξ => (H * w) ξ * P ξ) = boussinesqInwardSpectrum lam μ p x z := by
      funext ξ
      change H ξ * w ξ * P ξ = H ξ * P ξ * w ξ
      ring
    exact hEq ▸ hWInt
  · simpa only [Pi.mul_apply, H, J, u, mul_right_comm] using hUInt
  · have h := hWLim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun c hc => hEqW c hc)
    simpa only [boussinesqInwardSuperposition, boussinesqInwardSpectrum, H, w, hSpectral,
      p, Pi.mul_apply, mul_right_comm] using h
  · have h := hULim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun c hc => hEqU c hc)
    simpa only [boussinesqTangentialSuperposition, H, J, u, hSpectral, p, Pi.mul_apply, mul_right_comm] using h

/-- The unregularized Hertz pressure's inward synthesis at the boundary equals
the Boussinesq disk potential with the constituent's elastic compliance. -/
theorem hertz_unregularized_surface_superposition {F R Eeff lam μ E ν : ℝ}
    (hF : 0 < F) (hR : 0 < R) (hEff : 0 < Eeff) (hμ : 0 < μ)
    (hLamμ : 0 < lam + μ) (hE : 0 < E)
    (hYoung : E = 2 * μ * (1 + ν)) (hLame : (1 - 2 * ν) * lam = 2 * μ * ν) (x : ℂ) :
    let a := contactRadius F R Eeff
    let p₀ := maxPressure F R Eeff
    let p := fun y : ℂ => hertzPressure p₀ a (y.re, y.im)
    boussinesqInwardSuperposition lam μ p x 0 =
      Complex.ofReal ((1 - ν ^ 2) / (π * E) * hertzSurfacePotential p₀ a x) := by

  let a := contactRadius F R Eeff
  let p₀ := maxPressure F R Eeff
  have ha : 0 < a := contactRadius_pos hF hR hEff
  have hp₀ : 0 < p₀ := by change 0 < 3 * F / (2 * π * a ^ 2); positivity
  exact tendsto_nhds_unique
    (hertz_pressure_vector_superposition_limit hp₀ ha hμ hLamμ 0 x le_rfl).2.2.1
    (hertz_pressure_surface_superposition_limit hF hR hEff hμ hLamμ hE hYoung hLame x)

/-- Boundary stresses of the smooth Hertz regularizations converge to zero shear and
normal Cauchy stress minus the actual Hertz pressure. The boundary is evaluated first,
before sending the regularization parameter to infinity. -/
theorem hertz_gaussian_boundary_stress_limit {p₀ a lam μ : ℝ}
    (hp : 0 < p₀) (ha : 0 < a) (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (x : ℂ) :
    let p := fun y : ℂ => hertzPressure p₀ a (y.re, y.im)
    let U := fun c => boussinesqTangentialSuperposition lam μ (hertzGaussianPressure c p)
    let W := fun c => boussinesqInwardSuperposition lam μ (hertzGaussianPressure c p)
    (∀ v : ℂ, Tendsto (fun c : ℝ => (μ : ℂ) *
        (deriv (U c v x) 0 + deriv (fun t : ℝ => W c (x + t • v) 0) 0))
      atTop (𝓝 0)) ∧
    Tendsto (fun c : ℝ => (lam : ℂ) *
        (deriv (fun t : ℝ => U c 1 (x + t • (1 : ℂ)) 0) 0 +
         deriv (fun t : ℝ => U c Complex.I (x + t • Complex.I) 0) 0) +
        ((lam + 2 * μ : ℝ) : ℂ) * deriv (W c x) 0)
      atTop (𝓝 (-Complex.ofReal (p x))) := by
  let p := fun y : ℂ => hertzPressure p₀ a (y.re, y.im)
  have hpCont : Continuous p := by unfold p hertzPressure; fun_prop
  have hpBound (y : ℂ) : 0 ≤ p y ∧ p y ≤ p₀ := by
    have hS : √(1 - (y.re ^ 2 + y.im ^ 2) / a ^ 2) ≤ 1 := by
      rw [sqrt_le_left zero_le_one]
      nlinarith [show 0 ≤ (y.re ^ 2 + y.im ^ 2) / a ^ 2 by positivity]
    exact ⟨mul_nonneg hp.le (sqrt_nonneg _), mul_le_of_le_one_right hp.le hS⟩
  have hpInt : Integrable p := by
    have hNorm (y : ℂ) : ‖hertzPlanarSpectrumLoad p₀ a y‖ = p y :=
      Complex.norm_of_nonneg (hpBound y).1
    simpa only [hNorm] using (hertz_fourier_load_integrable hp ha).norm
  have hStress (c : ℝ) (hc : 0 < c) :=
    hertz_gaussian_synthesized_traction hμ hLamμ hpCont.measurable hpInt hc hpBound x
  refine ⟨fun v => ?_, ?_⟩
  · apply (tendsto_const_nhds (x := (0 : ℂ))).congr'
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    exact ((hStress c hc).1 v).symm
  · have h := ((Complex.continuous_ofReal.tendsto (p x)).comp
      (hertz_gaussian_pressure_pointwise_limit hpCont hpInt x)).neg
    apply h.congr'
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    exact (hStress c hc).2.symm

/-- The unregularized Hertz transform has every spectral moment needed at
positive depth. The singular weight is controlled by the Hertz transform
endpoint estimate, and the remaining bounded spectrum is damped. -/
theorem hertz_pressure_damped_moments {p₀ a : ℝ} (hp : 0 < p₀) (ha : 0 < a) :
    boussinesqPressureDampedMoments (𝓕 (hertzPlanarSpectrumLoad p₀ a)) := by
  let P := 𝓕 (hertzPlanarSpectrumLoad p₀ a)
  let N := ∫ y : ℂ, ‖hertzPlanarSpectrumLoad p₀ a y‖
  have hN : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  have hPM : Measurable P := (VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ (hertz_fourier_load_integrable hp ha)).measurable
  refine ⟨hPM, fun R hR => ?_⟩
  have hPlain : Integrable (fun ξ : ℂ => exp (-R * ‖ξ‖) * ‖P ξ‖) := by
    refine ((boussinesq_planar_normal_weight_integrable hR).const_mul N).mono'
      (by fun_prop) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity), show -R * ‖ξ‖ = -(R * ‖ξ‖) by ring]
    calc
      _ ≤ exp (-(R * ‖ξ‖)) * N :=
        mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (exp_pos _).le
      _ ≤ _ := by
        nlinarith only [mul_nonneg (mul_nonneg hN (mul_nonneg hR.le (norm_nonneg ξ))) (exp_pos (-(R * ‖ξ‖))).le]
  have hPole : Integrable (fun ξ : ℂ => exp (-R * ‖ξ‖) * (‖P ξ‖ * ‖ξ‖⁻¹)) := by
    refine (hertz_pressure_fourier_weighted_integrable hp ha).mono'
      (by fun_prop) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) (norm_nonneg _)))
  convert hPlain.add hPole using 1
  funext ξ
  simp only [Pi.add_apply]
  ring

/-- Actual pointwise traction traces for the unregularized square-root Hertz
pressure. The depth derivatives are taken in the positive-depth synthesized
field before taking the boundary limit. -/
theorem hertz_unregularized_traction_trace {p₀ a lam μ : ℝ}
    (hp : 0 < p₀) (ha : 0 < a) (hμ : 0 < μ) (hLamμ : 0 < lam + μ) (v x : ℂ) :
    let p := fun y : ℂ => hertzPressure p₀ a (y.re, y.im)
    let U := boussinesqTangentialSuperposition lam μ p
    let W := boussinesqInwardSuperposition lam μ p
    Tendsto (fun z : ℝ => (μ : ℂ) * (boussinesqLineDerivative 0 1 (U v) x z +
      boussinesqLineDerivative v 0 W x z)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun z : ℝ => (lam : ℂ) * (boussinesqLineDerivative 1 0 (U 1) x z +
      boussinesqLineDerivative Complex.I 0 (U Complex.I) x z) +
      ((lam + 2 * μ : ℝ) : ℂ) * boussinesqLineDerivative 0 1 W x z)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.ofReal (p x))) := by
  let p := fun y : ℂ => hertzPressure p₀ a (y.re, y.im)
  have hpCont : Continuous p := by unfold p hertzPressure; fun_prop
  have hBounds (y : ℂ) : 0 ≤ p y ∧ p y ≤ p₀ := by
    have hSqrt : √(1 - (y.re ^ 2 + y.im ^ 2) / a ^ 2) ≤ 1 := by
      rw [sqrt_le_left zero_le_one]
      nlinarith [show 0 ≤ (y.re ^ 2 + y.im ^ 2) / a ^ 2 by positivity]
    exact ⟨mul_nonneg hp.le (sqrt_nonneg _), mul_le_of_le_one_right hp.le hSqrt⟩
  have hpInt : Integrable p := by
    have hNorm (y : ℂ) : ‖hertzPlanarSpectrumLoad p₀ a y‖ = p y :=
      Complex.norm_of_nonneg (hBounds y).1
    simpa only [hNorm] using (hertz_fourier_load_integrable hp ha).norm
  have hP := hertz_pressure_damped_moments hp ha
  have hShear := boussinesq_shear_traction_multiplier_trace hpCont hpInt hp.le
    (fun y => (abs_of_nonneg (hBounds y).1).trans_le (hBounds y).2) v x
  have hNormal := (boussinesq_normal_traction_multiplier_trace hpCont hpInt hBounds x).neg
  refine ⟨hShear.congr' ?_, hNormal.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact ((boussinesq_synthesized_interior_traction hμ hLamμ p hP x hz).1 v).symm
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (boussinesq_synthesized_interior_traction hμ hLamμ p hP x hz).2.symm

end Coelestis.Elasticity
