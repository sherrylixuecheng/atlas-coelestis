import Mathlib
import Coelestis.Spectroscopy.DipoleAutocorrelation

/-!
# SP-13 · Kubo motional narrowing and the slow-modulation limit

For exponential covariance use the Gaussian dephasing envelope exp(−half variance).
Slow modulation measures time in units 1/Δ, with a = Δτ ≥ 1. Fast modulation
measures it in units 1/(Δ²τ), with b = (Δτ)² ∈ (0,1]. The SP-17 kernel
then has parameters (1,a) and (1/√b,b) respectively. Compare covariances
on each finite interval, then dominate both envelopes by exp(1−t) to pass
to positive-time Fourier integrals at fixed dimensionless angular frequency.
The absorptive part is the real part. The stochastic Gaussian assumption
and the dipole response law are inputs, not derived from stationarity.
The slow- and fast-modulation limits use different time units, so their
spectral widths are not compared in a single dimensionless unit.
-/

open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false
namespace Coelestis.Spectroscopy

noncomputable def kuboSlowPhase (a t : ℝ) : ℝ :=
  a ^ 2 * (Real.exp (-t / a) + t / a - 1)

noncomputable def kuboFastPhase (b t : ℝ) : ℝ :=
  t - b * (1 - Real.exp (-t / b))

noncomputable def kuboResponse (p : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (↑(-ω * t) * Complex.I) * ↑(Real.exp (-p t))

theorem kuboFastPhase_eq_integral {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (∫ s in 0..t, (t - s) * ((1 / Real.sqrt b) ^ 2 * Real.exp (-s / b))) =
      kuboFastPhase b t := by
  have hscale : (1 / Real.sqrt b) ^ 2 * b ^ 2 = b := by
    rw [div_pow, Real.sq_sqrt hb.le, one_pow]
    field_simp
  calc
    _ = b * (Real.exp (-t / b) + t / b - 1) := by
      rw [exponentialCovariance_phaseHalfVariance _ hb ht, hscale]
    _ = kuboFastPhase b t := by
      unfold kuboFastPhase
      rw [mul_sub, mul_add, mul_one, mul_div_cancel₀ _ hb.ne']
      ring

private theorem slowIntegral {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    kuboSlowPhase a t = ∫ s in 0..t, (t - s) * Real.exp (-s / a) := by
  simpa [kuboSlowPhase] using (exponentialCovariance_phaseHalfVariance 1 ha ht).symm

private theorem weightedIntegral_mono {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ s ∈ Icc 0 t, f s ≤ g s) :
    (∫ s in 0..t, (t - s) * f s) ≤ ∫ s in 0..t, (t - s) * g s := by
  have hw : Continuous (fun s : ℝ => t - s) := continuous_const.sub continuous_id
  apply intervalIntegral.integral_mono_on ht ((hw.mul hf).intervalIntegrable _ _)
    ((hw.mul hg).intervalIntegrable _ _)
  exact fun s hs => mul_le_mul_of_nonneg_left (h s hs) (sub_nonneg.mpr hs.2)

theorem kuboSlowPhase_bounds {a t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) :
    t - 1 ≤ kuboSlowPhase a t ∧
    Real.exp (-t / a) * (t ^ 2 / 2) ≤ kuboSlowPhase a t ∧
    kuboSlowPhase a t ≤ t ^ 2 / 2 := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  let cov (c s : ℝ) := Real.exp (-s / c)
  have hc (c : ℝ) : Continuous (cov c) := by dsimp [cov]; fun_prop
  have harea : (∫ s in (0 : ℝ)..t, (t - s) * (1 : ℝ)) = t ^ 2 / 2 := by
    simp only [mul_one]
    have hprim (s : ℝ) : HasDerivAt (fun x : ℝ => t * x - x ^ 2 / 2) (t - s) s := by
      convert ((hasDerivAt_id s).const_mul t).sub (((hasDerivAt_id s).pow 2).div_const 2)
        using 1
      · funext x
        rfl
      · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hprim s)
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    ring
  constructor
  · calc
      t - 1 ≤ kuboSlowPhase 1 t := by
        simpa [kuboSlowPhase, add_sub_assoc] using
          (le_add_of_nonneg_left (Real.exp_nonneg (-t)) : t - 1 ≤ Real.exp (-t) + (t - 1))
      _ ≤ kuboSlowPhase a t := by
        rw [slowIntegral zero_lt_one ht, slowIntegral ha' ht]
        refine weightedIntegral_mono ht (hc 1) (hc a) (fun s hs => ?_)
        apply Real.exp_le_exp.mpr
        rw [div_one, le_div_iff₀ ha']
        have := mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr hs.1)
        simpa using this
  · rw [slowIntegral ha' ht]
    constructor
    · rw [← harea, ← intervalIntegral.integral_const_mul]
      simp only [mul_one]
      simp_rw [mul_comm (Real.exp (-t / a))]
      exact weightedIntegral_mono ht continuous_const (hc a)
        (fun s hs => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hs.2) ha'.le))
    · rw [← harea]
      exact weightedIntegral_mono ht (hc a) continuous_const (fun s hs =>
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) ha'.le))

private theorem responseLimit {p : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hc : ∀ n, Continuous (p n)) (hb : ∀ n t, 0 ≤ t → t - 1 ≤ p n t)
    (hl : ∀ t, 0 ≤ t → Tendsto (fun n => p n t) atTop (𝓝 (g t))) (ω : ℝ) :
    Tendsto (fun n => kuboResponse (p n) ω) atTop (𝓝 (kuboResponse g ω)) := by
  let wave (t : ℝ) (x : ℝ) := Complex.exp (↑(-ω * t) * Complex.I) * ↑(Real.exp (-x))
  have hwave : Continuous (Function.uncurry wave) := by
    dsimp [Function.uncurry, wave]
    fun_prop
  have hnorm (t x : ℝ) : ‖wave t x‖ = Real.exp (-x) := by
    dsimp only [wave]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbound : Integrable (fun t : ℝ => Real.exp 1 * Real.exp (-t))
      (volume.restrict (Ioi 0)) := (integrableOn_exp_neg_Ioi 0).integrable.const_mul _
  unfold kuboResponse
  change Tendsto (fun n => ∫ t in Ioi 0, wave t (p n t)) atTop
    (𝓝 (∫ t in Ioi 0, wave t (g t)))
  refine tendsto_integral_of_dominated_convergence _ ?_ hbound ?_ ?_
  · intro n
    have hn : Continuous (fun t : ℝ => (t, p n t)) := continuous_id.prodMk (hc n)
    exact (hwave.comp hn).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [hnorm, ← Real.exp_add, Real.exp_le_exp]
    linarith [hb n t ht.le]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hw : Continuous (wave t) := by
      dsimp only [wave]
      fun_prop
    exact (hw.tendsto (g t)).comp (hl t ht.le)

theorem kubo_slow_gaussian {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ a n)
    (hlim : Tendsto a atTop atTop) (ω : ℝ) :
    Tendsto (fun n => kuboResponse (kuboSlowPhase (a n)) ω) atTop
      (𝓝 (kuboResponse (fun t => t ^ 2 / 2) ω)) := by
  refine responseLimit
    (p := fun n => kuboSlowPhase (a n)) (fun n => by unfold kuboSlowPhase; fun_prop)
    (fun n t ht => (kuboSlowPhase_bounds (ha n) ht).1) ?_ ω
  intro t ht
  let area := t ^ 2 / 2
  have hrate : Tendsto (fun n => 1 / a n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlim
  have herror : Continuous (fun r : ℝ => area * (1 - Real.exp (-t * r))) := by fun_prop
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg)
    (g := fun n => area * (1 - Real.exp (-t * (1 / a n))))
  · intro n
    obtain ⟨_, hlo, hhi⟩ := kuboSlowPhase_bounds (ha n) ht
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hhi), mul_one_div]
    dsimp [area]
    nlinarith only [hlo]
  · simpa [Function.comp_def] using (herror.tendsto 0).comp hrate

private theorem linearPhaseResponse (ω : ℝ) :
    kuboResponse id ω = 1 / (1 + (ω : ℂ) * Complex.I) := by
  let z : ℂ := 1 + (ω : ℂ) * Complex.I
  have hRe : (-z).re < 0 := by simp [z]
  have hintegrand (t : ℝ) :
      Complex.exp (↑(-ω * t) * Complex.I) * ↑(Real.exp (-id t)) =
        Complex.exp (-z * t) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [z, id_eq, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  calc
    kuboResponse id ω = ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) := by
      simp only [kuboResponse, hintegrand]
    _ = 1 / z := by
      simpa using integral_exp_mul_complex_Ioi hRe 0

theorem kubo_fast_lorentzian {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Ioc (0 : ℝ) 1)
    (hlim : Tendsto b atTop (𝓝 0)) (ω : ℝ) :
    Tendsto (fun n => kuboResponse (kuboFastPhase (b n)) ω) atTop
      (𝓝 (1 / (1 + (ω : ℂ) * Complex.I))) := by
  have correction (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : |kuboFastPhase (b n) t - t| ≤ b n := by
    have he₁ : Real.exp (-t / b n) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hb n).1.le)
    rw [kuboFastPhase, sub_sub_cancel_left, abs_neg,
      abs_of_nonneg (mul_nonneg (hb n).1.le (sub_nonneg.mpr he₁))]
    exact mul_le_of_le_one_right (hb n).1.le (sub_le_self _ (Real.exp_nonneg _))
  rw [← linearPhaseResponse]
  refine responseLimit (p := fun n => kuboFastPhase (b n))
    (fun n => by unfold kuboFastPhase; fun_prop) ?_ ?_ ω
  · intro n t ht
    linarith [(abs_le.mp (correction n t ht)).1, (hb n).2]
  · intro t ht
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
    simpa [Real.dist_eq] using correction n t ht

/-- The absorptive (real) component in the fast limit has unit half-width
in units of Δ²τ. -/
theorem kubo_fast_absorption {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Ioc (0 : ℝ) 1)
    (hlim : Tendsto b atTop (𝓝 0)) (ω : ℝ) :
    Tendsto (fun n => (kuboResponse (kuboFastPhase (b n)) ω).re) atTop
      (𝓝 (1 / (1 + ω ^ 2))) := by
  let z : ℂ := 1 + (ω : ℂ) * Complex.I
  have hzRe : z.re = 1 := by simp [z]
  have hzIm : z.im = ω := by simp [z]
  have habs : (1 / z).re = 1 / (1 + ω ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hzRe, hzIm]
    ring
  rw [← habs]
  exact Complex.continuous_re.continuousAt.tendsto.comp (kubo_fast_lorentzian hb hlim ω)

/-- Twice the absorptive component of the limiting slow response is the
two-sided Gaussian transform, in angular frequency units of Δ. -/
theorem kubo_gaussian_absorption (ω : ℝ) :
    (2 : ℂ) * ↑(kuboResponse (fun t => t ^ 2 / 2) ω).re =
      (2 * (Real.pi : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(ω : ℂ) ^ 2 / 2) := by
  let f (t : ℝ) : ℂ := ↑(Real.exp (-(t ^ 2 / 2)))
  let W (t : ℝ) := Complex.exp (↑(-ω * t) * Complex.I) * f t
  have hRe : 0 < (1 / 2 : ℂ).re := by norm_num
  have hf (t : ℝ) : f t = Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2) := by
    dsimp only [f]
    rw [Complex.ofReal_exp]
    apply congrArg Complex.exp
    push_cast
    ring
  have hInt : Integrable f := by
    rw [show f = _ from funext hf]
    exact integrable_cexp_neg_mul_sq hRe
  have hflip (t : ℝ) : f (-t) = star (f t) := by
    rw [show f (-t) = f t by simp only [f, neg_sq]]
    exact (Complex.conj_ofReal _).symm
  have hω (t : ℝ) : -2 * Real.pi * t * (ω / (2 * Real.pi)) = -ω * t := by
    calc
      _ = -(ω * ((2 * Real.pi) / (2 * Real.pi))) * t := by ring
      _ = _ := by simp [Real.pi_ne_zero]
  have hFourier :
      (∫ t : ℝ, W t) = 2 * ↑((∫ t in Ioi (0 : ℝ), W t) : ℂ).re := by
    simpa only [Real.fourier_real_eq_integral_exp_smul, hω, W, smul_eq_mul] using
      fourier_hermitianCorrelation hInt hflip (ω / (2 * Real.pi))
  have hkernel (t : ℝ) :
      W t = Complex.exp (Complex.I * (-(ω : ℂ)) * t) *
        Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2) := by
    dsimp only [W]
    rw [hf]
    congr 1
    apply congrArg Complex.exp
    push_cast
    ring
  calc
    _ = ∫ t : ℝ, W t := hFourier.symm
    _ = _ := by
      simp only [hkernel]
      rw [fourierIntegral_gaussian hRe, neg_sq,
        show (4 : ℂ) * (1 / 2) = 2 by norm_num,
        show (Real.pi : ℂ) / (1 / 2) = 2 * Real.pi by ring]

end Coelestis.Spectroscopy
