import Coelestis.Spectroscopy.OpticalTransitionRate

/-!
# SP-13 · Wiener–Khinchin theorem from second moments

**Theory.** Wiener–Khinchin for a wide-sense stationary process: if a complex process
`D(t)` has autocorrelation `E[D(t) conj D(s)] = C(t - s)` depending only on the lag, and
`C ∈ L¹(ℝ)`, then the normalized expected periodogram
`(1/T) E|∫₀ᵀ D(t) e^{-2πiνt} dt|²` converges, as the window length `T → ∞` through the
reals, to the Fourier transform `𝓕 C ν = ∫ C(u) e^{-2πiνu} du`, and this spectrum is
real and nonnegative. (Angular frequency `ω` corresponds to `ν = ω/2π`.)

**Setting and assumptions.** A probability space `(Ω, P)` and a complex process
`D : Ω → ℝ → ℂ` with
* joint measurability of `(ω, t) ↦ D ω t` (a measurable process; this is what Fubini on
  `Ω × [0,T]²` needs, and it implies measurable time slices),
* finite second moments, `E|D(t)|² < ∞` for every `t`,
* wide-sense stationarity of the (uncentered) autocorrelation, `E[D(t) conj D(s)] = C(t-s)`,
* `C` integrable on `ℝ` (only for the limit and the spectrum).

No finite-window joint integrability is assumed: it is derived. Stationarity gives
`E|D(t)|² = Re C(0)` for every `t`, and `|D(t) conj D(s)| ≤ |D(t)|² + |D(s)|²`, so the
demodulated two-time product is integrable on `Ω × [0,T]²` for every `T` (Tonelli on the
measurable majorant). This discharges the `hJoint` hypothesis of SP-20/SP-23, whose
GPT-6.2 Sol modules are imported unchanged.

**Proof sketch.** Joint integrability as above; SP-23.1 then gives the triangular lag
representation `E|∫₀ᵀ …|² = ∫ max(T - |u|, 0) e^{-2πiνu} C(u) du` for every real `T`.
Divide by `T`; the weight `max(1 - |u|/T, 0)` lies in `[0,1]` and tends to `1`, so
dominated convergence (filter `atTop` on `ℝ`) gives the limit. Reality and nonnegativity
follow from SP-20.3 (limit of nonnegative periodograms).

**Not covered.** Processes with non-integrable correlation (spectral measures with atoms,
nonzero mean), the converse (Bochner/Herglotz) direction, sample-path (non-expected)
periodogram convergence.

Catalogue: SP-13 (parent), SP-13.10–SP-13.11; builds on SP-20.3, SP-23.1.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform

namespace Coelestis.Spectroscopy

/-- Stationarity fixes the second moment: `E|D(t)|² = Re C(0)`. -/
private lemma integral_norm_sq_of_stationary {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ℝ → ℂ) (C : ℝ → ℂ)
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s)) (t : ℝ) :
    (∫ ω, ‖D ω t‖ ^ 2 ∂P) = (C 0).re := by
  have h := hStationary t t
  rw [sub_self] at h
  have hpt : ∀ ω, D ω t * conj (D ω t) = ((‖D ω t‖ ^ 2 : ℝ) : ℂ) := fun ω => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hpt, integral_complex_ofReal] at h
  rw [← h, Complex.ofReal_re]

/-- The demodulation phase has unit modulus. -/
private lemma norm_dipolePeriodogramPhase (ν t : ℝ) : ‖dipolePeriodogramPhase ν t‖ = 1 := by
  unfold dipolePeriodogramPhase
  exact Complex.norm_exp_ofReal_mul_I _

/-- **Finite-window joint integrability from second moments.** For a jointly measurable,
wide-sense stationary process with finite second moments, the demodulated two-time product
is integrable on `Ω × [0,T]²` for every `T`. This is the `hJoint` hypothesis of SP-20/SP-23,
derived from `|D(t) conj D(s)| ≤ |D(t)|² + |D(s)|²` and `E|D(t)|² = Re C(0)`. -/
theorem stationary_joint_integrable_of_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → ℝ → ℂ) (C : ℝ → ℂ) (ν T : ℝ)
    (hMeas : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (hL2 : ∀ t, Integrable (fun ω => ‖D ω t‖ ^ 2) P)
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s)) :
    Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)))) := by
  have hPhase : Measurable (fun t : ℝ => dipolePeriodogramPhase ν t) := by
    unfold dipolePeriodogramPhase
    exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (↑(-2 * Real.pi * t * ν) * Complex.I)).measurable
  have hD1 : Measurable (fun p : Ω × (ℝ × ℝ) => D p.1 p.2.1) :=
    hMeas.comp (by fun_prop : Measurable fun p : Ω × (ℝ × ℝ) => (p.1, p.2.1))
  have hD2 : Measurable (fun p : Ω × (ℝ × ℝ) => D p.1 p.2.2) :=
    hMeas.comp (by fun_prop : Measurable fun p : Ω × (ℝ × ℝ) => (p.1, p.2.2))
  have hFmeas : Measurable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2)) := by
    unfold demodulatedDipole
    exact ((hPhase.comp (measurable_fst.comp measurable_snd)).mul hD1).mul
      (Complex.continuous_conj.measurable.comp
        ((hPhase.comp (measurable_snd.comp measurable_snd)).mul hD2))
  have hSlice : ∀ f : ℝ × ℝ → ℝ, Measurable f →
      Integrable (fun p : Ω × (ℝ × ℝ) => ‖D p.1 (f p.2)‖ ^ 2)
        (P.prod ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)))) := by
    intro f hf
    have hm : Measurable (fun p : Ω × (ℝ × ℝ) => ‖D p.1 (f p.2)‖ ^ 2) :=
      (hMeas.comp (measurable_fst.prodMk (hf.comp measurable_snd))).norm.pow_const 2
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => hL2 (f y), ?_⟩
    have hconst : (fun y : ℝ × ℝ => ∫ ω, ‖‖D ω (f y)‖ ^ 2‖ ∂P) = fun _ => (C 0).re := by
      funext y
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact integral_norm_sq_of_stationary P D C hStationary (f y)
    rw [hconst]
    exact integrable_const _
  have hG := (hSlice Prod.fst measurable_fst).add (hSlice Prod.snd measurable_snd)
  refine hG.mono' hFmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, demodulatedDipole, norm_mul, Complex.norm_conj,
    norm_dipolePeriodogramPhase, one_mul]
  nlinarith [norm_nonneg (D p.1 p.2.1), norm_nonneg (D p.1 p.2.2),
    sq_nonneg (‖D p.1 p.2.1‖ - ‖D p.1 p.2.2‖)]

/-- **Wiener–Khinchin limit, model-free.** For a jointly measurable, wide-sense stationary
complex process with finite second moments and integrable autocorrelation `C`, the
normalized expected periodogram converges to `𝓕 C ν` as the window length `T → ∞`
through the reals. -/
theorem stationary_expected_periodogram_tendsto_atTop
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → ℝ → ℂ) (C : ℝ → ℂ) (ν : ℝ)
    (hMeas : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (hL2 : ∀ t, Integrable (fun ω => ‖D ω t‖ ^ 2) P)
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s))
    (hC : Integrable C) :
    Tendsto (fun T : ℝ => (T⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 T, demodulatedDipole D ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 C ν)) := by
  let g : ℝ → ℂ := fun u => dipolePeriodogramPhase ν u * C u
  have hg : Integrable g := by
    have hc : Continuous (fun u : ℝ => dipolePeriodogramPhase ν u) := by
      unfold dipolePeriodogramPhase
      fun_prop
    exact hC.bdd_mul (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun u => (norm_dipolePeriodogramPhase ν u).le)
  let w : ℝ → ℝ → ℝ := fun T u => T⁻¹ * max (T - |u|) 0
  have hEquiv (T : ℝ) :
      (T⁻¹ : ℝ) • (∫ ω, (↑(‖∫ t in Icc 0 T, demodulatedDipole D ν ω t‖ ^ 2) : ℂ) ∂P) =
        ∫ u, (w T u : ℂ) * g u := by
    rw [stationary_expected_periodogram_lag P D C ν T
      (stationary_joint_integrable_of_second_moment P D C ν T hMeas hL2 hStationary)
      hStationary, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with u
    simp only [w, g, Complex.real_smul, Complex.ofReal_mul]
    ring
  have hFourier : 𝓕 C ν = ∫ u, g u := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    rfl
  simp_rw [hEquiv]
  rw [hFourier]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖g u‖) ?_ ?_ hg.norm ?_
  · refine Eventually.of_forall fun T => ?_
    have hw : Continuous (fun u => (w T u : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_const.sub continuous_abs).max continuous_const))
    exact hw.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine Eventually.of_forall fun u => ?_
    have hw0 : 0 ≤ w T u := mul_nonneg (inv_nonneg.mpr hT.le) (le_max_right _ _)
    have hw1 : w T u ≤ 1 := by
      have hmax : max (T - |u|) 0 ≤ T := max_le (by linarith [abs_nonneg u]) hT.le
      calc w T u ≤ T⁻¹ * T := mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr hT.le)
        _ = 1 := inv_mul_cancel₀ hT.ne'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
    exact mul_le_of_le_one_left (norm_nonneg _) hw1
  · refine Eventually.of_forall fun u => ?_
    have hLim : Tendsto (fun T => w T u) atTop (𝓝 1) := by
      have hAux : Tendsto (fun T : ℝ => max (1 - |u| * T⁻¹) 0) atTop (𝓝 (max (1 - |u| * 0) 0)) :=
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).max
          tendsto_const_nhds)
      rw [mul_zero, sub_zero, max_eq_left zero_le_one] at hAux
      refine hAux.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      simp only [w]
      rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hT.le), mul_zero, mul_sub,
        inv_mul_cancel₀ hT.ne', mul_comm T⁻¹ |u|]
    have h2 := ((Complex.continuous_ofReal.tendsto 1).comp hLim).mul_const (g u)
    simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using h2

/-- **Wiener–Khinchin spectrum, model-free.** Under the same hypotheses the Fourier
transform of the autocorrelation is real and nonnegative at every frequency. -/
theorem stationary_spectrum_real_nonneg_of_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → ℝ → ℂ) (C : ℝ → ℂ) (ν : ℝ)
    (hMeas : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (hL2 : ∀ t, Integrable (fun ω => ‖D ω t‖ ^ 2) P)
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s))
    (hC : Integrable C) :
    (𝓕 C ν).im = 0 ∧ 0 ≤ (𝓕 C ν).re :=
  stationary_dipole_spectrum_nonnegative P D C ν hC
    (fun _ => stationary_joint_integrable_of_second_moment P D C ν _ hMeas hL2 hStationary)
    hStationary

end Coelestis.Spectroscopy
