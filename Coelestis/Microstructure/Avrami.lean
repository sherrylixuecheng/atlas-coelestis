import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# MK-01 · Kolmogorov–Johnson–Mehl–Avrami kinetics `X = 1 − exp(−X_ext)`

**Theory.** Kolmogorov (1937), Johnson and Mehl (1939) and Avrami (1939): a new phase nucleates at
random in the parent phase and every nucleus grows. The *extended volume fraction* `X_ext(t)`
counts the volume of all grains per unit volume as if they never met (overlaps counted twice,
nuclei born inside transformed material counted too). For site-saturated nucleation, the initial
nuclei are placed by a spatial Poisson process; for continuous nucleation, germ births form a
space-time Poisson process. In either case the probability that a given point is still untransformed
at time `t` is the Poisson void probability `exp(−X_ext(t))` (for independent initial and continuing
populations, the extended volumes add). MK-01.1 takes this void probability as its input;
MK-01.14 and MK-01.15 derive it (Kolmogorov's geometric argument) for a space-time Poisson point
process of births with intensity `volume ⊗ (N₀ δ₀ + I · dt)`: the point `x` is untransformed at
time `t` iff no birth lies in its backward growth cone, whose intensity is `X_ext(t)`.

**Setting.** Real functions of time; `avramiFraction x = 1 − exp(−x)`. Growth is isotropic at a
constant speed `G`, nuclei are spheres of radius `G (t − τ)` (`sphereVolume`), nucleation is
either at a constant rate `I` per unit volume and time or `N₀` nuclei per unit volume at `t = 0`
(`extendedVolume N₀ I G t = N₀ (4π/3)(G t)³ + ∫₀^t I (4π/3)(G (t − τ))³ dτ`).

**Statements.**
1. *KJMA equation* (MK-01.1): untransformed probability `Q = exp(−X_ext)` and `X = 1 − Q` give
   `X = 1 − exp(−X_ext)`.
2. *Properties* (MK-01.2–MK-01.5): `X ∈ [0, 1)` for `X_ext ≥ 0`; `X` is (strictly) monotone when
   `X_ext` is; `X → 1` when `X_ext → ∞` (along any filter).
3. *Avrami's differential form* (MK-01.6, MK-01.7): `dX/dt = (1 − X) dX_ext/dt` (`HasDerivAt`), and
   conversely every solution of this ODE on `[0, T]` with `X(0) = X_ext(0) = 0` is
   `1 − exp(−X_ext)`.
4. *Extended volumes* (MK-01.8–MK-01.10): `X_ext = (4π/3) N₀ G³ t³ + (π/3) I G³ t⁴`, computed with a
   Mathlib interval integral; constant nucleation gives `(π/3) I G³ t⁴`, site saturation
   `(4π/3) N₀ G³ t³`.
5. *Avrami exponents* (MK-01.11, MK-01.12): `X = 1 − exp(−K tⁿ)` (`avramiLaw K n t`, real power)
   with `n = 4`, `K = (π/3) I G³`, respectively `n = 3`, `K = (4π/3) N₀ G³`.
6. *Avrami plot* (MK-01.13): `ln(−ln(1 − X)) = ln K + n ln t` for `K > 0`, `t > 0`.

**Proof sketch.** Algebra and monotonicity of `exp`; the chain rule; for uniqueness,
`(1 − X) e^{X_ext}` has derivative `−X' e^{X_ext} + (1 − X) X_ext' e^{X_ext} = 0` on `(0, T)`, so it
is constant `= 1` on `[0, T]` by the mean value theorem. The extended-volume integral reduces to
`∫₀^t (t − τ)³ dτ = t⁴/4` by the substitution `τ ↦ t − τ` and `integral_pow`.

**Not covered.** The existence of the space-time Poisson point process (it is a hypothesis of
MK-01.15; Mathlib has the Poisson distribution but no point process); time-dependent `I(t)` or `G(t)`; anisotropic or
diffusion-controlled growth (`n` non-integer); impingement corrections beyond the Poisson
assumption (non-random nucleation sites, soft impingement); finite-size effects and grains that
meet the specimen surface; the value of `t ≤ 0` in the Avrami plot.

Only Mathlib is used (`Real.exp`, `Real.log`, `Real.rpow`, `HasDerivAt`,
`exists_hasDerivAt_eq_slope`, `intervalIntegral.integral_comp_sub_left`, `integral_pow`).
Catalogue id MK-01 (propositions MK-01.1 to MK-01.15; MK-01.14 and MK-01.15 written by
Claude Opus 5.5 medium on 2026-12-25).
-/

namespace Coelestis.Microstructure

open Real Set Filter Topology intervalIntegral

/-- Avrami transformed fraction `X = 1 − exp(−X_ext)` as a function of the extended volume
fraction `X_ext`. -/
noncomputable def avramiFraction (Xext : ℝ) : ℝ := 1 - Real.exp (-Xext)

/-- Volume `4π r³ / 3` of a sphere of radius `r`. -/
noncomputable def sphereVolume (r : ℝ) : ℝ := 4 * π / 3 * r ^ 3

/-- Extended volume fraction at time `t` for `N₀` nuclei per unit volume present at `t = 0`
plus nucleation at the constant rate `I` per unit volume and time, every nucleus growing as a
sphere of radius `G (t − τ)` from its birth time `τ`, overlaps and phantom nuclei counted:
`X_ext(t) = N₀ (4π/3)(G t)³ + ∫₀^t I (4π/3)(G (t − τ))³ dτ`. -/
noncomputable def extendedVolume (N₀ I G t : ℝ) : ℝ :=
  N₀ * sphereVolume (G * t) + ∫ τ in (0 : ℝ)..t, I * sphereVolume (G * (t - τ))

/-- The Avrami law `X(t) = 1 − exp(−K tⁿ)` with prefactor `K` and exponent `n`. -/
noncomputable def avramiLaw (K n t : ℝ) : ℝ := 1 - Real.exp (-(K * t ^ n))

/-- **KJMA from the Poisson void probability (MK-01.1).** If the probability `Q(t)` that a point
is still untransformed at time `t` is `exp(−X_ext(t))` (Poisson nucleation, stated input), the
transformed fraction `X = 1 − Q` is `1 − exp(−X_ext)`. -/
theorem kjma_of_poisson (X Q Xext : ℝ → ℝ) (hX : ∀ t, X t = 1 - Q t)
    (hPoisson : ∀ t, Q t = Real.exp (-Xext t)) :
    ∀ t, X t = avramiFraction (Xext t) := by
  intro t
  rw [hX, hPoisson, avramiFraction]

/-- **Range (MK-01.2).** For `X_ext ≥ 0` the transformed fraction lies in `[0, 1)`. -/
theorem avramiFraction_mem_Ico {x : ℝ} (hx : 0 ≤ x) : avramiFraction x ∈ Ico 0 1 := by
  refine ⟨?_, ?_⟩ <;> simp only [avramiFraction]
  · have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx); linarith
  · have := Real.exp_pos (-x); linarith

/-- **Monotonicity (MK-01.3).** If `X_ext` is monotone in time, so is `X`. -/
theorem avramiFraction_monotone {Xext : ℝ → ℝ} (hmono : Monotone Xext) :
    Monotone (fun t => avramiFraction (Xext t)) := by
  intro a b hab
  have := Real.exp_le_exp.mpr (neg_le_neg (hmono hab))
  simp only [avramiFraction]; linarith

/-- **Strict monotonicity (MK-01.4).** If `X_ext` is strictly increasing, so is `X`. -/
theorem avramiFraction_strictMono {Xext : ℝ → ℝ} (hmono : StrictMono Xext) :
    StrictMono (fun t => avramiFraction (Xext t)) := by
  intro a b hab
  have := Real.exp_lt_exp.mpr (neg_lt_neg (hmono hab))
  simp only [avramiFraction]; linarith

/-- **Completion (MK-01.5).** If `X_ext → ∞` then `X → 1`. -/
theorem tendsto_avramiFraction_one {Xext : ℝ → ℝ} {l : Filter ℝ}
    (hinf : Tendsto Xext l atTop) :
    Tendsto (fun t => avramiFraction (Xext t)) l (𝓝 1) := by
  have h : Tendsto (fun t => Real.exp (-Xext t)) l (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hinf
  simpa [avramiFraction] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- **Avrami's differential relation (MK-01.6).** If `X_ext` has derivative `v` at `t`, then
`X = 1 − exp(−X_ext)` has derivative `(1 − X(t)) v`: `dX/dt = (1 − X) dX_ext/dt`. -/
theorem hasDerivAt_avramiFraction {Xext : ℝ → ℝ} {v t : ℝ} (hd : HasDerivAt Xext v t) :
    HasDerivAt (fun s => avramiFraction (Xext s)) ((1 - avramiFraction (Xext t)) * v) t := by
  have h := ((hd.neg).exp).const_sub 1
  convert h using 1
  · funext s; simp [avramiFraction]
  · simp [avramiFraction]

/-- **Converse: uniqueness for Avrami's ODE (MK-01.7).** If `X` and `X_ext` are continuous on
`[0, T]`, differentiable on `(0, T)` with `dX/dt = (1 − X) dX_ext/dt`, and `X(0) = X_ext(0) = 0`,
then `X = 1 − exp(−X_ext)` on `[0, T]`. -/
theorem avrami_ode_unique {T : ℝ} (X Xext Xext' : ℝ → ℝ)
    (hXc : ContinuousOn X (Icc 0 T)) (hEc : ContinuousOn Xext (Icc 0 T))
    (hE : ∀ t ∈ Ioo 0 T, HasDerivAt Xext (Xext' t) t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt X ((1 - X t) * Xext' t) t)
    (hX0 : X 0 = 0) (hE0 : Xext 0 = 0) :
    ∀ t ∈ Icc 0 T, X t = avramiFraction (Xext t) := by
  intro t ht
  rcases ht.1.lt_or_eq with h0 | h0
  · set g : ℝ → ℝ := fun s => (1 - X s) * Real.exp (Xext s)
    have hcont' : ContinuousOn g (Icc 0 t) := by
      have hX' := hXc.mono (Icc_subset_Icc le_rfl ht.2)
      have hE' := hEc.mono (Icc_subset_Icc le_rfl ht.2)
      exact (continuousOn_const.sub hX').mul hE'.rexp
    have hd : ∀ x ∈ Ioo 0 t, HasDerivAt g 0 x := by
      intro x hx
      have hxT : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_le ht.2⟩
      have h1 := ((hode x hxT).const_sub 1).mul (hE x hxT).exp
      convert h1 using 1
      ring
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h0 hcont' hd
    rw [eq_comm, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr h0.ne'), sub_eq_zero] at hc
    simp only [g, hX0, hE0, sub_zero, Real.exp_zero, mul_one] at hc
    have hexp : 1 - X t = Real.exp (-Xext t) := by
      rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_left hc
    rw [avramiFraction, ← hexp]; ring
  · subst h0; rw [hX0, hE0, avramiFraction, neg_zero, Real.exp_zero, sub_self]

/-- **Extended volume for spherical growth (MK-01.8).** With `N₀` initial nuclei, constant
nucleation rate `I` and constant growth speed `G`,
`X_ext(t) = (4π/3) N₀ G³ t³ + (π/3) I G³ t⁴`. -/
theorem extendedVolume_eq (N₀ I G t : ℝ) :
    extendedVolume N₀ I G t = 4 * π / 3 * N₀ * G ^ 3 * t ^ 3 + π / 3 * I * G ^ 3 * t ^ 4 := by
  have hint : (∫ τ in (0 : ℝ)..t, I * sphereVolume (G * (t - τ)))
      = π / 3 * I * G ^ 3 * t ^ 4 := by
    have hfun : (fun τ => I * sphereVolume (G * (t - τ)))
        = fun τ => (I * (4 * π / 3) * G ^ 3) * (t - τ) ^ 3 := by
      funext τ; simp only [sphereVolume]; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ 3), sub_self, sub_zero, integral_pow]
    ring
  rw [extendedVolume, hint, sphereVolume]; ring

/-- **Constant nucleation rate (MK-01.9).** `X_ext(t) = ∫₀^t I (4π/3) G³ (t − τ)³ dτ
= (π/3) I G³ t⁴`. -/
theorem extendedVolume_constant_rate (I G t : ℝ) :
    extendedVolume 0 I G t = π / 3 * I * G ^ 3 * t ^ 4 := by
  rw [extendedVolume_eq]; ring

/-- **Site saturation (MK-01.10).** `N₀` nuclei at `t = 0` and no later nucleation give
`X_ext(t) = (4π/3) N₀ G³ t³`. -/
theorem extendedVolume_site_saturated (N₀ G t : ℝ) :
    extendedVolume N₀ 0 G t = 4 * π / 3 * N₀ * G ^ 3 * t ^ 3 := by
  rw [extendedVolume_eq]; ring

/-- **Avrami exponent 4 (MK-01.11).** Constant nucleation and growth in 3D give
`X(t) = 1 − exp(−K t⁴)` with `K = (π/3) I G³`. -/
theorem avrami_exponent_four (I G t : ℝ) :
    avramiFraction (extendedVolume 0 I G t) = avramiLaw (π / 3 * I * G ^ 3) 4 t := by
  rw [extendedVolume_constant_rate, avramiFraction, avramiLaw,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **Avrami exponent 3 (MK-01.12).** Site-saturated nucleation in 3D gives
`X(t) = 1 − exp(−K t³)` with `K = (4π/3) N₀ G³`. -/
theorem avrami_exponent_three (N₀ G t : ℝ) :
    avramiFraction (extendedVolume N₀ 0 G t) = avramiLaw (4 * π / 3 * N₀ * G ^ 3) 3 t := by
  rw [extendedVolume_site_saturated, avramiFraction, avramiLaw,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **Avrami plot (MK-01.13).** For `K > 0` and `t > 0`,
`ln(−ln(1 − X)) = ln K + n ln t` for `X = 1 − exp(−K tⁿ)`. -/
theorem avrami_plot {K n t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    Real.log (-Real.log (1 - avramiLaw K n t)) = Real.log K + n * Real.log t := by
  rw [avramiLaw, sub_sub_cancel, Real.log_exp, neg_neg, Real.log_mul hK.ne'
    (Real.rpow_pos_of_pos ht n).ne', Real.log_rpow ht]


section PoissonNucleation

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Space-time nucleation intensity on `ℝ³ × ℝ` (MK-01.14): `N₀` nuclei per unit volume at
`t = 0` plus births at the constant rate `I` per unit volume and time for `t > 0`. -/
noncomputable def nucleationIntensity (N₀ I : ℝ≥0) :
    Measure (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).prod
    ((N₀ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (I : ℝ≥0∞) • volume.restrict (Ioi (0 : ℝ)))

/-- Births `(y, s)` whose grain, a ball growing at speed `G` from its birth time `s`, covers the
point `x` at time `t`: `s ≤ t` and `|x − y| ≤ G (t − s)` (the backward growth cone). -/
def growthCone (G t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | p.2 ≤ t ∧ dist x p.1 ≤ G * (t - p.2)}

private theorem growthCone_measurableSet (G t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    MeasurableSet (growthCone G t x) := by
  have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.2 ≤ t} :=
    measurableSet_le measurable_snd measurable_const
  have h2 : MeasurableSet {p : EuclideanSpace ℝ (Fin 3) × ℝ | dist x p.1 ≤ G * (t - p.2)} :=
    measurableSet_le ((continuous_const.dist continuous_fst).measurable)
      ((continuous_const.mul (continuous_const.sub continuous_snd)).measurable)
  exact h1.inter h2

private theorem extendedVolume_nonneg {N₀ I G t : ℝ} (hN₀ : 0 ≤ N₀) (hI : 0 ≤ I) (hG : 0 ≤ G)
    (ht : 0 ≤ t) : 0 ≤ extendedVolume N₀ I G t := by
  rw [extendedVolume_eq]; positivity

/-- **Intensity of the growth cone (MK-01.14).** The nucleation intensity of the backward growth
cone of `x` at time `t` equals the extended volume fraction `X_ext(t)`. -/
theorem nucleationIntensity_growthCone (N₀ I : ℝ≥0) {G t : ℝ} (hG : 0 ≤ G) (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    nucleationIntensity N₀ I (growthCone G t x) =
      ENNReal.ofReal (extendedVolume N₀ I G t) := by
  -- the time sections of the cone are closed balls
  have hsec : ∀ s : ℝ, (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      ((fun y => (y, s)) ⁻¹' growthCone G t x) =
        (Iic t).indicator (fun s => ENNReal.ofReal (sphereVolume (G * (t - s)))) s := by
    intro s
    by_cases hs : s ≤ t
    · have hset : (fun y => (y, s)) ⁻¹' growthCone G t x =
          Metric.closedBall x (G * (t - s)) := by
        ext y; simp [growthCone, hs, Metric.mem_closedBall, dist_comm]
      have hr : 0 ≤ G * (t - s) := mul_nonneg hG (sub_nonneg.mpr hs)
      rw [hset, EuclideanSpace.volume_closedBall_fin_three, indicator_of_mem (by exact hs),
        sphereVolume, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have hset : (fun y => (y, s)) ⁻¹' growthCone G t x = ∅ := by
        ext y; simp [growthCone, hs]
      rw [hset, measure_empty, indicator_of_notMem (by simpa using hs)]
  have hmeas : Measurable
      ((Iic t).indicator (fun s => ENNReal.ofReal (sphereVolume (G * (t - s))))) := by
    refine Measurable.indicator ?_ measurableSet_Iic
    exact ENNReal.measurable_ofReal.comp (by unfold sphereVolume; fun_prop)
  rw [nucleationIntensity, Measure.prod_apply_symm (growthCone_measurableSet G t x)]
  simp_rw [hsec]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hmeas, indicator_of_mem (show (0 : ℝ) ∈ Iic t from ht),
    lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi]
  -- the continuous-nucleation part
  have hcont : Continuous fun s : ℝ => sphereVolume (G * (t - s)) := by
    unfold sphereVolume; fun_prop
  have hint : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (sphereVolume (G * (t - s))) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, sphereVolume (G * (t - s))) := by
    rw [intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal]
    · exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs => ?_)
      have : 0 ≤ G * (t - s) := mul_nonneg hG (sub_nonneg.mpr hs.2)
      unfold sphereVolume; positivity
  rw [hint, extendedVolume, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := I),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add]
  · have : 0 ≤ G * t := mul_nonneg hG ht
    have : 0 ≤ sphereVolume (G * t) := by unfold sphereVolume; positivity
    positivity
  · have : 0 ≤ ∫ s in (0 : ℝ)..t, sphereVolume (G * (t - s)) :=
      intervalIntegral.integral_nonneg ht (fun s hs => by
        have : 0 ≤ G * (t - s) := mul_nonneg hG (sub_nonneg.mpr hs.2)
        unfold sphereVolume; positivity)
    positivity

/-- **KJMA from Poisson nucleation (MK-01.15).** Let the nuclei form a Poisson point process in
space-time with intensity `nucleationIntensity N₀ I`: for every measurable set `S` of finite
intensity, the number of nuclei in `S` is Poisson distributed with mean the intensity of `S`.
Then the probability that a point `x` is transformed at time `t` (some nucleus has its grain
covering `x`) is `1 − exp(−X_ext(t))`. Phantom nuclei born inside transformed material are counted;
they do not change the covered region. -/
theorem kjma_of_poisson_nucleation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N₀ I : ℝ≥0) {G t : ℝ} (hG : 0 ≤ G) (ht : 0 ≤ t)
    (nuclei : Ω → Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (hMeas : ∀ S, MeasurableSet S → ∀ k : ℕ,
      MeasurableSet {ω | (nuclei ω ∩ S).encard = k})
    (hNucleation : ∀ S, MeasurableSet S → nucleationIntensity N₀ I S ≠ ⊤ → ∀ k : ℕ,
      P {ω | (nuclei ω ∩ S).encard = k} =
        poissonMeasure (nucleationIntensity N₀ I S).toNNReal {k})
    (x : EuclideanSpace ℝ (Fin 3)) :
    P.real {ω | ∃ p ∈ nuclei ω, p ∈ growthCone G t x} =
      avramiFraction (extendedVolume N₀ I G t) := by
  have hC := growthCone_measurableSet G t x
  have hlam := nucleationIntensity_growthCone N₀ I hG ht x
  have hEV : 0 ≤ extendedVolume N₀ I G t :=
    extendedVolume_nonneg N₀.coe_nonneg I.coe_nonneg hG ht
  have hvoid := hNucleation _ hC (by rw [hlam]; exact ENNReal.ofReal_ne_top) 0
  have hset : {ω | ∃ p ∈ nuclei ω, p ∈ growthCone G t x} =
      {ω | (nuclei ω ∩ growthCone G t x).encard = ((0 : ℕ) : ℕ∞)}ᶜ := by
    ext ω
    simp only [mem_compl_iff, Nat.cast_zero, Set.encard_eq_zero, Set.ext_iff]
    simp
  rw [hset, measureReal_compl (hMeas _ hC 0), probReal_univ, measureReal_def,
    hvoid, hlam, poissonMeasure_singleton]
  have hcoe : ((ENNReal.ofReal (extendedVolume N₀ I G t)).toNNReal : ℝ) =
      extendedVolume N₀ I G t := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal hEV]
  rw [hcoe, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, avramiFraction]

end PoissonNucleation

end Coelestis.Microstructure
