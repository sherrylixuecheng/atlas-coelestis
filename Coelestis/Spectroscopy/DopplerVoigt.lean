import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.Convolution
import ChemPaperLib.SpectroscopyAndPhotochemistry.Photophysics

/-!
# SP-12 · Doppler (Gaussian) and Voigt line broadening (proof)

Proofs of the statements in `CoelestisStatements/Spectroscopy/DopplerVoigt.lean`, under the same
names. Catalogue id SP-12 (propositions SP-12.1–SP-12.14). The Faddeeva-function identity
`V = Re w(z) / (σ √(2π))` is **not** proved here (see the statement file).

**Proof sketch.**
* The one-dimensional Maxwell–Boltzmann density is Mathlib's Gaussian density
  `gaussianPDFReal 0 (kB T / m)`, so the velocity law is `gaussianReal 0 (kB T / m)`. The Doppler
  map `v ↦ ν₀ (1 + v / c)` is the affine map `v ↦ (ν₀ / c) v + ν₀`; Mathlib's
  `gaussianReal_map_const_mul` and `gaussianReal_map_add_const` give the image law
  `gaussianReal ν₀ (ν₀² kB T / (m c²))`, whose density is the Doppler profile. Its integral is `1`
  by `integral_gaussianPDFReal_eq_one`; the half-maximum condition `e^{−q} = 1/2` is `q = ln 2`.
* The normalized Lorentzian `lorentzLine γ ω₀ = lorenzAbs γ⁻¹ ω₀ / π` (FormalChem's SP-02
  absorption line with half-width `γ`) is Mathlib's Cauchy density `cauchyPDFReal ω₀ γ`, so it has
  integral `1`. Mathlib's `integral_convolution` gives `∫ G ⋆ L = (∫ G)(∫ L) = 1`.
* Limits: after the substitution `y = t u`, `(G ⋆ L_γ)(ν) = ∫ G(ν − γ u) L₁(u) du` and
  `(G_σ ⋆ L)(ν) = ∫ L(ν − ν₀ − σ u) G₁(u) du`, where `L₁`, `G₁` are the unit-width profiles.
  The other factor is bounded and continuous, so dominated convergence gives the limits as
  `γ → 0⁺` and `σ → 0⁺` (`tendsto_integral_comp_sub_mul`). For `σ = 0` Mathlib's
  `gaussianPDFReal ν₀ 0` is the zero function, so the Gaussian limit holds trivially there.
-/

namespace Coelestis.Spectroscopy

open MeasureTheory ProbabilityTheory Filter Topology Real
open ChemPaperLib.SpectroscopyAndPhotochemistry.Photophysics (lorenzAbs)

/-! ### Doppler broadening -/

/-- One-dimensional Maxwell–Boltzmann density of a velocity component `v` for emitters of mass
`m` at temperature `T` (`kB` is Boltzmann's constant):
`f(v) = √(m / (2π kB T)) · exp(−m v² / (2 kB T))`. -/
noncomputable def maxwellDensity (kB T m v : ℝ) : ℝ :=
  √(m / (2 * π * kB * T)) * exp (-(m * v ^ 2) / (2 * kB * T))

/-- The one-dimensional Maxwell–Boltzmann velocity distribution, as a measure on `ℝ`. -/
noncomputable def maxwellVelocity (kB T m : ℝ) : Measure ℝ :=
  volume.withDensity fun v => ENNReal.ofReal (maxwellDensity kB T m v)

/-- First-order Doppler shift: an emitter of rest frequency `ν₀` moving with velocity `v` along
the line of sight is seen at `ν₀ (1 + v / c)`. -/
noncomputable def dopplerShift (ν0 c v : ℝ) : ℝ := ν0 * (1 + v / c)

/-- Doppler width (standard deviation of the Gaussian line), `σ_D = ν₀ √(kB T / (m c²))`. -/
noncomputable def dopplerWidth (kB T m c ν0 : ℝ) : ℝ := ν0 * √(kB * T / (m * c ^ 2))

/-- The Doppler (Gaussian) line profile
`g_D(ν) = √(m c² / (2π kB T ν₀²)) · exp(−m c² (ν − ν₀)² / (2 kB T ν₀²))`. -/
noncomputable def dopplerProfile (kB T m c ν0 ν : ℝ) : ℝ :=
  √(m * c ^ 2 / (2 * π * kB * T * ν0 ^ 2)) *
    exp (-(m * c ^ 2 * (ν - ν0) ^ 2) / (2 * kB * T * ν0 ^ 2))

/-- Full width at half maximum of the Doppler line, `ν₀ √(8 kB T ln 2 / (m c²))`. -/
noncomputable def dopplerFWHM (kB T m c ν0 : ℝ) : ℝ := ν0 * √(8 * kB * T * log 2 / (m * c ^ 2))

/-! ### Lorentzian, Gaussian and Voigt profiles -/

/-- Normalized Lorentzian of half-width at half maximum `γ` centred at `ω₀`, built from
FormalChem's absorption line `lorenzAbs T₂ ω₀ ω = (1/T₂) / ((1/T₂)² + (ω − ω₀)²)` (SP-02) with
`T₂ = 1/γ`, divided by its area `π`. -/
noncomputable def lorentzLine (γ ω0 ω : ℝ) : ℝ := lorenzAbs γ⁻¹ ω0 ω / π

/-- Normalized Gaussian of standard deviation `σ` centred at `ω₀`
(Mathlib's `gaussianPDFReal ω₀ σ²`). -/
noncomputable def gaussLine (σ ω0 ω : ℝ) : ℝ :=
  gaussianPDFReal ω0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ω

/-- The Voigt profile: the convolution (Mathlib `convolution`, Lebesgue measure) of the Gaussian
of standard deviation `σ` centred at `ν₀` with the Lorentzian of half-width `γ` centred at `0`. -/
noncomputable def voigt (σ γ ν0 ν : ℝ) : ℝ :=
  convolution (gaussLine σ ν0) (lorentzLine γ 0) (ContinuousLinearMap.lsmul ℝ ℝ) volume ν

/-! ### Auxiliary lemmas -/

private lemma gaussianPDFReal_mk (μ a : ℝ) (ha : 0 ≤ a) (x : ℝ) :
    gaussianPDFReal μ (NNReal.mk a ha) x = (√(2 * π * a))⁻¹ * exp (-(x - μ) ^ 2 / (2 * a)) := rfl

private lemma gaussLine_def (σ ω0 ω : ℝ) :
    gaussLine σ ω0 ω = (√(2 * π * σ ^ 2))⁻¹ * exp (-(ω - ω0) ^ 2 / (2 * σ ^ 2)) := rfl

private lemma maxwellDensity_eq {kB T m : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m) :
    maxwellDensity kB T m =
      gaussianPDFReal 0 (NNReal.mk (kB * T / m) (div_pos (mul_pos hkB hT) hm).le) := by
  funext v
  rw [gaussianPDFReal_mk, maxwellDensity, sub_zero]
  congr 1
  · rw [← Real.sqrt_inv]
    congr 1
    field_simp
  · congr 1
    field_simp

private lemma dopplerProfile_eq {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) (ν : ℝ) :
    dopplerProfile kB T m c ν0 ν = gaussLine (dopplerWidth kB T m c ν0) ν0 ν := by
  have hsq : (dopplerWidth kB T m c ν0) ^ 2 = ν0 ^ 2 * (kB * T / (m * c ^ 2)) := by
    rw [dopplerWidth, mul_pow, Real.sq_sqrt (by positivity)]
  rw [gaussLine_def, dopplerProfile, hsq]
  congr 1
  · rw [← Real.sqrt_inv]
    congr 1
    field_simp
  · congr 1
    field_simp

private lemma nnreal_mk_ne_zero {a : ℝ} (ha : 0 < a) : NNReal.mk a ha.le ≠ 0 := by
  intro h
  exact ha.ne' (congrArg (fun x : NNReal => (x : ℝ)) h)

private lemma cauchyPDFReal_mk (x0 a : ℝ) (ha : 0 ≤ a) (x : ℝ) :
    cauchyPDFReal x0 (NNReal.mk a ha) x = π⁻¹ * a * ((x - x0) ^ 2 + a ^ 2)⁻¹ := rfl

private lemma lorentzLine_eq_cauchy {γ : ℝ} (hγ : 0 < γ) (ω0 ω : ℝ) :
    lorentzLine γ ω0 ω = cauchyPDFReal ω0 (NNReal.mk γ hγ.le) ω := by
  rw [cauchyPDFReal_mk]
  simp only [lorentzLine, lorenzAbs, one_div, inv_inv]
  field_simp
  ring

private lemma integrable_lorentzLine {γ : ℝ} (hγ : 0 < γ) (ω0 : ℝ) :
    Integrable (lorentzLine γ ω0) := by
  have : lorentzLine γ ω0 = cauchyPDFReal ω0 (NNReal.mk γ hγ.le) :=
    funext (lorentzLine_eq_cauchy hγ ω0)
  rw [this]
  exact integrable_cauchyPDFReal ω0

private lemma lorentzLine_center (γ ω0 ω : ℝ) : lorentzLine γ 0 (ω - ω0) = lorentzLine γ ω0 ω := by
  simp [lorentzLine, lorenzAbs]

private lemma lorentzLine_nonneg {γ : ℝ} (hγ : 0 < γ) (ω0 ω : ℝ) : 0 ≤ lorentzLine γ ω0 ω := by
  rw [lorentzLine_eq_cauchy hγ]
  exact (cauchyPDF_pos ω0 (nnreal_mk_ne_zero hγ) ω).le

private lemma lorentzLine_le {γ : ℝ} (hγ : 0 < γ) (ω0 ω : ℝ) :
    lorentzLine γ ω0 ω ≤ (π * γ)⁻¹ := by
  simp only [lorentzLine, lorenzAbs, one_div, inv_inv]
  rw [div_div, div_le_iff₀ (by positivity)]
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (ω - ω0), pi_pos, mul_pos pi_pos hγ]

private lemma continuous_lorentzLine {γ : ℝ} (hγ : 0 < γ) (ω0 : ℝ) :
    Continuous (lorentzLine γ ω0) := by
  have : lorentzLine γ ω0 = fun ω => γ / ((γ ^ 2 + (ω - ω0) ^ 2) * π) := by
    funext ω; simp [lorentzLine, lorenzAbs, div_div]
  rw [this]
  have hd : Continuous fun ω : ℝ => (γ ^ 2 + (ω - ω0) ^ 2) * π := by fun_prop
  exact continuous_const.div hd fun ω =>
    (mul_pos (add_pos_of_pos_of_nonneg (pow_pos hγ 2) (sq_nonneg _)) pi_pos).ne'

private lemma lorentzLine_scale {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    γ * lorentzLine γ 0 (γ * u) = lorentzLine 1 0 u := by
  simp only [lorentzLine, lorenzAbs, one_div, inv_inv, sub_zero, inv_one]
  field_simp

private lemma gaussLine_le (σ ω0 ω : ℝ) : gaussLine σ ω0 ω ≤ (√(2 * π * σ ^ 2))⁻¹ := by
  rw [gaussLine_def]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [exp_le_one_iff]
  have : 0 ≤ (ω - ω0) ^ 2 / (2 * σ ^ 2) := by positivity
  rw [neg_div]
  linarith

private lemma continuous_gaussLine (σ ω0 : ℝ) : Continuous (gaussLine σ ω0) := by
  unfold gaussLine gaussianPDFReal
  fun_prop

private lemma gaussLine_scale {σ : ℝ} (hσ : 0 < σ) (ω0 u : ℝ) :
    σ * gaussLine σ ω0 (σ * u + ω0) = gaussLine 1 0 u := by
  rw [gaussLine_def, gaussLine_def]
  simp only [one_pow, mul_one, sub_zero, add_sub_cancel_right]
  rw [Real.sqrt_mul' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have he : -(σ * u) ^ 2 / (2 * σ ^ 2) = -u ^ 2 / 2 := by field_simp
  rw [he]
  field_simp

private lemma integral_gaussLine {σ : ℝ} (hσ : σ ≠ 0) (ω0 : ℝ) : ∫ ω, gaussLine σ ω0 ω = 1 := by
  exact integral_gaussianPDFReal_eq_one _
    (nnreal_mk_ne_zero (lt_of_le_of_ne (sq_nonneg σ) (Ne.symm (pow_ne_zero 2 hσ))))

/-- Approximate identity: for a bounded continuous `f` and an integrable `p`,
`∫ f(a − t u) p(u) du → f(a) ∫ p` as `t → 0`. -/
private lemma tendsto_integral_comp_sub_mul {f p : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hp : Integrable p) (a : ℝ) :
    Tendsto (fun t => ∫ u, f (a - t * u) * p u) (𝓝 0) (𝓝 (f a * ∫ u, p u)) := by
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => C * ‖p u‖) ?_ ?_
    (hp.norm.const_mul C) ?_
  · exact Eventually.of_forall fun t =>
      ((hf.comp (by fun_prop)).aestronglyMeasurable).mul hp.aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun u => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · refine Eventually.of_forall fun u => ?_
    have : Tendsto (fun t : ℝ => a - t * u) (𝓝 0) (𝓝 a) := by
      have h : Continuous fun t : ℝ => a - t * u := by fun_prop
      simpa using h.tendsto 0
    exact ((hf.tendsto a).comp this).mul_const _

/-- `(G ⋆ L_γ)(ν) = ∫ G(ν − γ u) L₁(u) du` for `γ > 0`. -/
private lemma voigt_eq_scaled_lorentz (σ : ℝ) {γ : ℝ} (hγ : 0 < γ) (ν0 ν : ℝ) :
    voigt σ γ ν0 ν = ∫ u, gaussLine σ ν0 (ν - γ * u) * lorentzLine 1 0 u := by
  rw [voigt, convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have h := Measure.integral_comp_mul_left
    (fun y => gaussLine σ ν0 (ν - y) * lorentzLine γ 0 y) γ
  rw [abs_inv, abs_of_pos hγ, smul_eq_mul] at h
  rw [eq_inv_mul_iff_mul_eq₀ hγ.ne'] at h
  rw [← h, ← integral_const_mul]
  congr 1
  funext u
  rw [← lorentzLine_scale hγ u]
  ring

/-- `(G_σ ⋆ L)(ν) = ∫ L(ν − ν₀ − σ u) G₁(u) du` for `σ > 0`. -/
private lemma voigt_eq_scaled_gauss {σ : ℝ} (hσ : 0 < σ) (γ ν0 ν : ℝ) :
    voigt σ γ ν0 ν = ∫ u, lorentzLine γ 0 ((ν - ν0) - σ * u) * gaussLine 1 0 u := by
  rw [voigt, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_add_right_eq_self (μ := volume)
    (fun x => gaussLine σ ν0 x * lorentzLine γ 0 (ν - x)) ν0]
  have h := Measure.integral_comp_mul_left
    (fun x => gaussLine σ ν0 (x + ν0) * lorentzLine γ 0 (ν - (x + ν0))) σ
  rw [abs_inv, abs_of_pos hσ, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hσ.ne'] at h
  rw [← h, ← integral_const_mul]
  congr 1
  funext u
  rw [← gaussLine_scale hσ ν0 u]
  ring_nf

/-! ### Main results -/

/-- **Doppler line shape.** The push-forward of the one-dimensional Maxwell–Boltzmann
velocity distribution under the first-order Doppler shift `v ↦ ν₀ (1 + v / c)` is the measure with
density the Gaussian Doppler profile `dopplerProfile`. -/
theorem maxwellVelocity_map_dopplerShift {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hm : 0 < m) (hc : 0 < c) (hν : 0 < ν0) :
    (maxwellVelocity kB T m).map (dopplerShift ν0 c) =
      volume.withDensity fun ν => ENNReal.ofReal (dopplerProfile kB T m c ν0 ν) := by
  set vM : NNReal := NNReal.mk (kB * T / m) (div_pos (mul_pos hkB hT) hm).le with hvM
  have hvM0 : vM ≠ 0 := nnreal_mk_ne_zero (by positivity)
  have hM : maxwellVelocity kB T m = gaussianReal 0 vM := by
    rw [gaussianReal_of_var_ne_zero _ hvM0, maxwellVelocity, maxwellDensity_eq hkB hT hm]
    rfl
  have hfun : dopplerShift ν0 c = (· + ν0) ∘ ((ν0 / c) * ·) := by
    funext v; simp only [dopplerShift, Function.comp_apply]; field_simp; ring
  rw [hM, hfun, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const, mul_zero, zero_add]
  set w : NNReal := NNReal.mk ((ν0 / c) ^ 2) (sq_nonneg _) * vM with hw
  have hw' : (w : ℝ) = (dopplerWidth kB T m c ν0) ^ 2 := by
    rw [hw, NNReal.coe_mul, NNReal.coe_mk, hvM, NNReal.coe_mk]
    rw [dopplerWidth, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hw0 : w ≠ 0 := by
    intro h
    have h' := congrArg (fun x : NNReal => (x : ℝ)) h
    simp only [hw', NNReal.coe_zero, dopplerWidth] at h'
    have : 0 < (ν0 * √(kB * T / (m * c ^ 2))) ^ 2 := by positivity
    linarith
  rw [gaussianReal_of_var_ne_zero _ hw0]
  congr 1
  funext ν
  rw [gaussianPDF, dopplerProfile_eq hkB hT hm hc hν, gaussLine]
  congr 2
  exact NNReal.eq hw'

/-- **The Doppler profile is Gaussian.** It is the normal density of mean `ν₀` and
standard deviation `σ_D = ν₀ √(kB T / (m c²))`. -/
theorem dopplerProfile_eq_gaussLine {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) (ν : ℝ) :
    dopplerProfile kB T m c ν0 ν = gaussLine (dopplerWidth kB T m c ν0) ν0 ν :=
  dopplerProfile_eq hkB hT hm hc hν ν

/-- **Normalization of the Doppler profile.** `∫ g_D(ν) dν = 1`. -/
theorem integral_dopplerProfile {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) : ∫ ν, dopplerProfile kB T m c ν0 ν = 1 := by
  simp_rw [dopplerProfile_eq hkB hT hm hc hν]
  exact integral_gaussLine (by unfold dopplerWidth; positivity) ν0

/-- The Doppler profile is positive at every frequency. -/
theorem dopplerProfile_pos {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) (ν : ℝ) : 0 < dopplerProfile kB T m c ν0 ν := by
  unfold dopplerProfile
  positivity

/-- **Maximum at line centre.** `g_D(ν) ≤ g_D(ν₀)`. -/
theorem dopplerProfile_le_center {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) (ν : ℝ) :
    dopplerProfile kB T m c ν0 ν ≤ dopplerProfile kB T m c ν0 ν0 := by
  unfold dopplerProfile
  rw [sub_self]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [exp_le_exp]
  have : 0 ≤ m * c ^ 2 * (ν - ν0) ^ 2 / (2 * kB * T * ν0 ^ 2) := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
    zero_div, neg_div]
  linarith

/-- **Doppler FWHM.** The profile equals half its maximum exactly at
`|ν − ν₀| = Δν_D / 2` with `Δν_D = ν₀ √(8 kB T ln 2 / (m c²))`. -/
theorem dopplerProfile_half_max_iff {kB T m c ν0 : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) (ν : ℝ) :
    dopplerProfile kB T m c ν0 ν = dopplerProfile kB T m c ν0 ν0 / 2 ↔
      |ν - ν0| = dopplerFWHM kB T m c ν0 / 2 := by
  have hA : 0 < √(m * c ^ 2 / (2 * π * kB * T * ν0 ^ 2)) := by positivity
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hK : 0 < m * c ^ 2 / (2 * kB * T * ν0 ^ 2) := by positivity
  unfold dopplerProfile
  set A := √(m * c ^ 2 / (2 * π * kB * T * ν0 ^ 2)) with hAdef
  rw [sub_self, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, neg_zero, zero_div, exp_zero,
    mul_one, div_eq_mul_one_div A 2, mul_right_inj' hA.ne']
  -- exponential side
  have hexp : exp (-(m * c ^ 2 * (ν - ν0) ^ 2) / (2 * kB * T * ν0 ^ 2)) = 1 / 2 ↔
      m * c ^ 2 * (ν - ν0) ^ 2 / (2 * kB * T * ν0 ^ 2) = log 2 := by
    rw [neg_div, ← exp_log (show (0 : ℝ) < 1 / 2 by norm_num), exp_eq_exp, one_div, log_inv,
      neg_inj]
  rw [hexp]
  -- width side
  have hF : 0 ≤ dopplerFWHM kB T m c ν0 / 2 := by unfold dopplerFWHM; positivity
  rw [← sq_eq_sq₀ (abs_nonneg _) hF, sq_abs, div_pow, dopplerFWHM, mul_pow,
    Real.sq_sqrt (by positivity)]
  constructor
  · intro h
    field_simp at h ⊢
    nlinarith [h]
  · intro h
    field_simp at h ⊢
    nlinarith [h]

/-- The normalized Lorentzian in closed form, `γ / (π (γ² + (ω − ω₀)²))`. -/
theorem lorentzLine_eq (γ ω0 ω : ℝ) :
    lorentzLine γ ω0 ω = γ / (π * (γ ^ 2 + (ω - ω0) ^ 2)) := by
  simp only [lorentzLine, lorenzAbs, one_div, inv_inv]
  rw [div_div, mul_comm]

/-- **Normalization of the Lorentzian.** `∫ L_γ = 1` for `γ > 0`. -/
theorem integral_lorentzLine {γ : ℝ} (hγ : 0 < γ) (ω0 : ℝ) : ∫ ω, lorentzLine γ ω0 ω = 1 := by
  simp_rw [lorentzLine_eq_cauchy hγ]
  exact integral_cauchyPDFReal_eq_one ω0 (nnreal_mk_ne_zero hγ)

/-- **Voigt profile as a Gaussian average of Lorentzians.**
`V(ν) = ∫ G_σ(x − ν₀) L_γ(ν − x) dx`: each emitter, shifted to `x`, contributes a Lorentzian
centred at `x`. -/
theorem voigt_eq_integral (σ γ ν0 ν : ℝ) :
    voigt σ γ ν0 ν = ∫ x, gaussLine σ ν0 x * lorentzLine γ x ν := by
  rw [voigt, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, lorentzLine_center]

/-- **Doppler–Voigt profile.** With the Doppler width `σ_D`, the Voigt profile is the
average of Lorentzians over the thermal Doppler profile. -/
theorem voigt_doppler (kB T m c ν0 γ ν : ℝ) (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hc : 0 < c) (hν : 0 < ν0) :
    voigt (dopplerWidth kB T m c ν0) γ ν0 ν =
      ∫ x, dopplerProfile kB T m c ν0 x * lorentzLine γ x ν := by
  rw [voigt_eq_integral]
  simp_rw [dopplerProfile_eq hkB hT hm hc hν]

/-- **Nonnegativity of the Voigt profile.** -/
theorem voigt_nonneg (σ : ℝ) {γ : ℝ} (hγ : 0 < γ) (ν0 ν : ℝ) : 0 ≤ voigt σ γ ν0 ν := by
  rw [voigt_eq_integral]
  exact integral_nonneg fun x =>
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (lorentzLine_nonneg hγ x ν)

/-- **Normalization of the Voigt profile.** `∫ V(ν) dν = 1` for `σ ≠ 0`, `γ > 0`. -/
theorem integral_voigt {σ γ : ℝ} (hσ : σ ≠ 0) (hγ : 0 < γ) (ν0 : ℝ) :
    ∫ ν, voigt σ γ ν0 ν = 1 := by
  unfold voigt
  have hG : Integrable (gaussLine σ ν0) := integrable_gaussianPDFReal _ _
  rw [integral_convolution (f := gaussLine σ ν0) (g := lorentzLine γ 0)
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hG (integrable_lorentzLine hγ 0),
    ContinuousLinearMap.lsmul_apply, smul_eq_mul, integral_gaussLine hσ, integral_lorentzLine hγ,
    mul_one]

/-- **Gaussian limit.** For each fixed `ν`, the Voigt profile tends to the Gaussian
`G_σ(ν − ν₀)` as the Lorentzian half-width `γ → 0⁺` (pointwise convergence). -/
theorem tendsto_voigt_lorentzWidth_zero (σ ν0 ν : ℝ) :
    Tendsto (fun γ => voigt σ γ ν0 ν) (𝓝[>] 0) (𝓝 (gaussLine σ ν0 ν)) := by
  have hlim := tendsto_integral_comp_sub_mul (continuous_gaussLine σ ν0)
    (C := (√(2 * π * σ ^ 2))⁻¹)
    (fun x => by
      rw [abs_of_nonneg (by rw [gaussLine]; exact gaussianPDFReal_nonneg _ _ _)]
      exact gaussLine_le σ ν0 x)
    (integrable_lorentzLine one_pos 0) ν
  rw [integral_lorentzLine one_pos, mul_one] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact (voigt_eq_scaled_lorentz σ hγ ν0 ν).symm

/-- **Lorentzian limit.** For each fixed `ν` and `γ > 0`, the Voigt profile tends to
the Lorentzian `L_γ(ν − ν₀)` as the Gaussian width `σ → 0⁺` (pointwise convergence). -/
theorem tendsto_voigt_dopplerWidth_zero {γ : ℝ} (hγ : 0 < γ) (ν0 ν : ℝ) :
    Tendsto (fun σ => voigt σ γ ν0 ν) (𝓝[>] 0) (𝓝 (lorentzLine γ ν0 ν)) := by
  have hlim := tendsto_integral_comp_sub_mul (continuous_lorentzLine hγ 0) (C := (π * γ)⁻¹)
    (fun x => by rw [abs_of_nonneg (lorentzLine_nonneg hγ 0 x)]; exact lorentzLine_le hγ 0 x)
    (p := gaussLine 1 0) (integrable_gaussianPDFReal _ _) (ν - ν0)
  rw [integral_gaussLine one_ne_zero, mul_one, lorentzLine_center] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (voigt_eq_scaled_gauss hσ γ ν0 ν).symm

end Coelestis.Spectroscopy
