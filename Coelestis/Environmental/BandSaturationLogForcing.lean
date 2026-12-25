import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# EG-08 · Logarithmic CO₂ forcing from band saturation with exponential wings

A single absorption band of a well-mixed greenhouse gas has the absorption coefficient

  `k(ν) = k₀ exp(−|ν − ν₀| / ℓ)`,  `k₀ > 0`, `ℓ > 0`,

(line centre `ν₀`, peak `k₀`, exponential wings of width `ℓ`). At absorber amount `C ≥ 0`
(column amount or mixing ratio times a fixed path) a frequency `ν` absorbs the fraction
`1 − exp(−C k(ν))` of the upwelling thermal radiation (Beer–Lambert), and the band absorption

  `A(C) = ∫_ℝ (1 − exp(−C k(ν))) dν`

is the model's radiative forcing up to a constant factor (flat Planck source across the band).
The logarithmic law is derived, not assumed: as the band centre saturates, only the wings, whose
width grows like `ℓ log C`, keep absorbing.

**Results.**
* `bandAbsorption_integrable`: the integrand is Lebesgue integrable, so `A(C)` is finite.
* `bandAbsorption_eq_integral`: for `C > 0`, `A(C) = 2ℓ ∫₀^{C k₀} (1 − e^{−u})/u du`
  (substitution `u = C k₀ exp(−|ν − ν₀|/ℓ)`; Lean's convention `x / 0 = 0` only touches the
  null point `u = 0`).
* `bandAbsorption_sub_log_tendsto`: `A(C) − 2ℓ log C` converges to a finite limit as `C → ∞`.
* `bandAbsorption_scale_tendsto`: for `s > 0`, `A(sC) − A(C) → 2ℓ log s`.
* `bandAbsorption_doubling_tendsto`: each doubling adds asymptotically the same `2ℓ log 2`.
* `saturatedWidth_eq`: for `C k₀ ≥ 1` the set of optically thick frequencies (`C k(ν) ≥ 1`)
  has Lebesgue measure exactly `2ℓ log(C k₀)`.

**Version.** One isolated band with an exact exponential-wing profile, a frequency-independent
Planck source and no overlap with other absorbers; the band absorption is integrated over all of
`ℝ`. Model inputs are the parameters `k₀`, `ℓ`, `ν₀`, `C` with explicit positivity hypotheses.

**Not covered:** the value of the limit (it equals `2ℓ (log k₀ + γ)` with Euler's constant `γ`,
not proved here); the Myhre et al. coefficient `α = 5.35 W m⁻²` and any numerical forcing; line-by-
line spectra, Lorentz or Voigt line shapes, band overlap with water vapour, the vertical
temperature structure and stratospheric adjustment; the linear-in-C weak-absorption regime as a
separate statement; and the temperature response `ΔT = λ ΔF`.

Proof sketch: translate to `ν₀` (`integral_sub_right_eq_self`) and fold the even profile onto
`(0, ∞)` (`integral_comp_abs`); the one-dimensional change of variables
`u = C k₀ e^{−x/ℓ}` maps `(0, ∞)` onto `(0, C k₀)` with `|du/dx| = u/ℓ`. For `a ≥ 1` split
`∫₀ᵃ (1 − e^{−u})/u = ∫₀¹ … + log a − ∫₁ᵃ e^{−u}/u`; the last integral converges as `a → ∞`
because `e^{−u}/u ≤ e^{−u}` is integrable on `(1, ∞)`. Scaling follows from `log(sC) = log s + log C`.
The saturated set is the closed ball of radius `ℓ log(C k₀)` about `ν₀`.

Catalogue id EG-08 (propositions from EG-08.4). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

namespace Coelestis.Environmental

/-- Exponential-wing absorption coefficient `k(ν) = k₀ exp(−|ν − ν₀| / ℓ)` of one band. -/
noncomputable def absorptionCoeff (k₀ ℓ ν₀ ν : ℝ) : ℝ := k₀ * Real.exp (-|ν - ν₀| / ℓ)

/-- Band absorption `A(C) = ∫ (1 − exp(−C k(ν))) dν` at absorber amount `C`. -/
noncomputable def bandAbsorption (k₀ ℓ ν₀ C : ℝ) : ℝ :=
  ∫ ν, (1 - Real.exp (-(C * absorptionCoeff k₀ ℓ ν₀ ν)))

private lemma one_sub_exp_neg_le {u : ℝ} : 1 - Real.exp (-u) ≤ u := by
  linarith [Real.add_one_le_exp (-u)]

private lemma one_sub_exp_neg_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ 1 - Real.exp (-u) := by
  have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma integrable_exp_neg_abs_div {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Integrable (fun x : ℝ => Real.exp (-|x| / ℓ)) := by
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (-|x| / ℓ)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (inv_pos.mpr hℓ) 0).congr_fun (fun x hx => ?_)
      measurableSet_Iic
    have hx' : x ≤ 0 := hx
    rw [abs_of_nonpos hx']
    exact congrArg Real.exp (by ring)
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-|x| / ℓ)) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 (inv_pos.mpr hℓ)).congr_fun (fun x hx => ?_)
      measurableSet_Ioi
    have hx' : 0 < x := hx
    rw [abs_of_pos hx']
    exact congrArg Real.exp (by ring)
  have := hIic.union hIoi
  rwa [Iic_union_Ioi, integrableOn_univ] at this

/-- **Finiteness.** For `k₀, ℓ > 0` and `C ≥ 0` the absorbed fraction is integrable over all
frequencies, so the band absorption is a finite Lebesgue integral. -/
theorem bandAbsorption_integrable (k₀ ℓ ν₀ C : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ) (hC : 0 ≤ C) :
    Integrable (fun ν => 1 - Real.exp (-(C * absorptionCoeff k₀ ℓ ν₀ ν))) := by
  have hBound : Integrable (fun ν : ℝ => C * k₀ * Real.exp (-|ν - ν₀| / ℓ)) :=
    ((integrable_exp_neg_abs_div hℓ).comp_sub_right ν₀).const_mul (C * k₀)
  refine hBound.mono' (by unfold absorptionCoeff; fun_prop) (Eventually.of_forall fun ν => ?_)
  have hNonneg : 0 ≤ C * absorptionCoeff k₀ ℓ ν₀ ν := by
    unfold absorptionCoeff; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (one_sub_exp_neg_nonneg hNonneg)]
  calc 1 - Real.exp (-(C * absorptionCoeff k₀ ℓ ν₀ ν)) ≤ C * absorptionCoeff k₀ ℓ ν₀ ν :=
        one_sub_exp_neg_le
    _ = C * k₀ * Real.exp (-|ν - ν₀| / ℓ) := by unfold absorptionCoeff; ring

/-- **Band integral.** For `k₀, ℓ, C > 0`,
`A(C) = 2ℓ ∫₀^{C k₀} (1 − e^{−u})/u du`. -/
theorem bandAbsorption_eq_integral (k₀ ℓ ν₀ C : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ) (hC : 0 < C) :
    bandAbsorption k₀ ℓ ν₀ C = 2 * ℓ * ∫ u in (0 : ℝ)..C * k₀, (1 - Real.exp (-u)) / u := by
  set a := C * k₀ with ha_def
  have ha : 0 < a := mul_pos hC hk₀
  -- translate to the line centre and fold the even profile onto the half-line
  have hFold : bandAbsorption k₀ ℓ ν₀ C =
      2 * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(a * Real.exp (-x / ℓ)))) := by
    unfold bandAbsorption absorptionCoeff
    have hTr := integral_sub_right_eq_self (μ := volume)
      (fun x : ℝ => 1 - Real.exp (-(a * Real.exp (-|x| / ℓ)))) ν₀
    have hAbs := integral_comp_abs (f := fun x : ℝ => 1 - Real.exp (-(a * Real.exp (-x / ℓ))))
    rw [← hAbs, ← hTr]
    congr 1
    ext ν
    rw [ha_def]; ring_nf
  -- substitution u = a exp(-x/ℓ), which maps (0, ∞) onto (0, a)
  set f : ℝ → ℝ := fun x => a * Real.exp (-x / ℓ) with hf_def
  set f' : ℝ → ℝ := fun x => a * (Real.exp (-x / ℓ) * (-1 / ℓ)) with hf'_def
  have hDeriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' x) (Ioi 0) x := by
    intro x _
    have h := (((hasDerivAt_id x).neg.div_const ℓ).exp).const_mul a
    simpa [hf_def, hf'_def] using h.hasDerivWithinAt
  have hInj : InjOn f (Ioi 0) := by
    intro x _ y _ hxy
    have h1 : Real.exp (-x / ℓ) = Real.exp (-y / ℓ) := mul_left_cancel₀ ha.ne' hxy
    have h2 : -x / ℓ = -y / ℓ := Real.exp_injective h1
    field_simp at h2
    linarith
  have hImage : f '' Ioi 0 = Ioo 0 a := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : 0 < x := hx
      refine ⟨by positivity, ?_⟩
      have : Real.exp (-x / ℓ) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hℓ)
      show a * Real.exp (-x / ℓ) < a
      nlinarith
    · rintro ⟨hu0, hua⟩
      refine ⟨ℓ * Real.log (a / u), ?_, ?_⟩
      · have : 0 < Real.log (a / u) := Real.log_pos ((one_lt_div hu0).mpr hua)
        exact mul_pos hℓ this
      · show a * Real.exp (-(ℓ * Real.log (a / u)) / ℓ) = u
        rw [show -(ℓ * Real.log (a / u)) / ℓ = -Real.log (a / u) by field_simp,
          Real.exp_neg, Real.exp_log (div_pos ha hu0)]
        field_simp
  have hCov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInj
    (fun u : ℝ => (1 - Real.exp (-u)) / u)
  rw [hImage] at hCov
  have hCongr : ∫ x in Ioi (0 : ℝ), |f' x| • ((1 - Real.exp (-f x)) / f x) =
      ∫ x in Ioi (0 : ℝ), ℓ⁻¹ * (1 - Real.exp (-(a * Real.exp (-x / ℓ)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    have hfx : 0 < f x := by positivity
    have hAbs : |f' x| = f x / ℓ := by
      rw [hf'_def, hf_def]
      simp only
      rw [show a * (Real.exp (-x / ℓ) * (-1 / ℓ)) = -(a * Real.exp (-x / ℓ) / ℓ) by ring,
        abs_neg, abs_of_pos (by positivity)]
    rw [hAbs, smul_eq_mul]
    simp only [hf_def]
    field_simp
  rw [hCongr, integral_const_mul] at hCov
  rw [hFold, intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo, hCov]
  field_simp

private lemma intervalIntegrable_bandKernel_zero_one :
    IntervalIntegrable (fun u : ℝ => (1 - Real.exp (-u)) / u) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := 1) (by simp)
    (by fun_prop : Measurable fun u : ℝ => (1 - Real.exp (-u)) / u).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
  have hu0 : 0 < u := hu.1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (one_sub_exp_neg_nonneg hu0.le) hu0.le),
    div_le_one hu0]
  exact one_sub_exp_neg_le

private lemma integrableOn_exp_neg_div_Ioi_one :
    IntegrableOn (fun u : ℝ => Real.exp (-u) / u) (Ioi 1) := by
  refine (integrableOn_exp_neg_Ioi 1).mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi
    fun u hu => ?_)
  · exact (by fun_prop : Measurable fun u : ℝ => Real.exp (-u) / u).aestronglyMeasurable
  · have hu1 : 1 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))]
    exact div_le_self (Real.exp_pos _).le hu1.le

/-- For `a ≥ 1`, `∫₀ᵃ (1 - e^{-u})/u du = log a + (∫₀¹ (1 - e^{-u})/u du - ∫₁ᵃ e^{-u}/u du)`. -/
private lemma bandKernel_integral_eq {a : ℝ} (ha : 1 ≤ a) :
    ∫ u in (0 : ℝ)..a, (1 - Real.exp (-u)) / u =
      Real.log a + ((∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u) -
        ∫ u in (1 : ℝ)..a, Real.exp (-u) / u) := by
  have hPos : ∀ u ∈ uIcc (1 : ℝ) a, 0 < u := by
    intro u hu
    rw [uIcc_of_le ha] at hu
    linarith [hu.1]
  have hInv : IntervalIntegrable (fun u : ℝ => 1 / u) volume 1 a :=
    (continuousOn_const.div continuousOn_id fun u hu => (hPos u hu).ne').intervalIntegrable
  have hExp : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume 1 a :=
    ((by fun_prop : Continuous fun u : ℝ => Real.exp (-u)).continuousOn.div continuousOn_id
      fun u hu => (hPos u hu).ne').intervalIntegrable
  have hOneA : IntervalIntegrable (fun u : ℝ => (1 - Real.exp (-u)) / u) volume 1 a :=
    (hInv.sub hExp).congr fun u _ => by simp only [sub_div]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    intervalIntegrable_bandKernel_zero_one hOneA]
  have hSplit : ∫ u in (1 : ℝ)..a, (1 - Real.exp (-u)) / u =
      (∫ u in (1 : ℝ)..a, 1 / u) - ∫ u in (1 : ℝ)..a, Real.exp (-u) / u := by
    rw [← intervalIntegral.integral_sub hInv hExp]
    congr 1
    ext u
    ring
  rw [hSplit, integral_one_div_of_pos one_pos (by linarith), div_one]
  ring

/-- **Logarithmic law.** `A(C) − 2ℓ log C` has a finite limit as `C → ∞`. -/
theorem bandAbsorption_sub_log_tendsto (k₀ ℓ ν₀ : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ) :
    ∃ L : ℝ, Tendsto (fun C => bandAbsorption k₀ ℓ ν₀ C - 2 * ℓ * Real.log C) atTop (𝓝 L) := by
  set J := ∫ u in (0 : ℝ)..1, (1 - Real.exp (-u)) / u
  set I := ∫ u in Ioi (1 : ℝ), Real.exp (-u) / u
  refine ⟨2 * ℓ * (Real.log k₀ + (J - I)), ?_⟩
  have hScale : Tendsto (fun C : ℝ => C * k₀) atTop atTop := tendsto_id.atTop_mul_const hk₀
  have hTail : Tendsto (fun C : ℝ => ∫ u in (1 : ℝ)..C * k₀, Real.exp (-u) / u) atTop (𝓝 I) :=
    intervalIntegral_tendsto_integral_Ioi 1 integrableOn_exp_neg_div_Ioi_one hScale
  have hLim : Tendsto (fun C : ℝ => 2 * ℓ * (Real.log k₀ +
      (J - ∫ u in (1 : ℝ)..C * k₀, Real.exp (-u) / u))) atTop
      (𝓝 (2 * ℓ * (Real.log k₀ + (J - I)))) :=
    ((tendsto_const_nhds.sub hTail).const_add _).const_mul _
  refine hLim.congr' ?_
  filter_upwards [eventually_ge_atTop k₀⁻¹] with C hC
  have hCpos : 0 < C := lt_of_lt_of_le (inv_pos.mpr hk₀) hC
  have hA : 1 ≤ C * k₀ := by
    rw [inv_le_iff_one_le_mul₀ hk₀] at hC
    linarith [mul_comm k₀ C]
  rw [bandAbsorption_eq_integral k₀ ℓ ν₀ C hk₀ hℓ hCpos, bandKernel_integral_eq hA,
    Real.log_mul hCpos.ne' hk₀.ne']
  ring

/-- **Equal ratios, equal increments.** For `s > 0`, `A(sC) − A(C) → 2ℓ log s` as `C → ∞`. -/
theorem bandAbsorption_scale_tendsto (k₀ ℓ ν₀ s : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ) (hs : 0 < s) :
    Tendsto (fun C => bandAbsorption k₀ ℓ ν₀ (s * C) - bandAbsorption k₀ ℓ ν₀ C) atTop
      (𝓝 (2 * ℓ * Real.log s)) := by
  obtain ⟨L, hL⟩ := bandAbsorption_sub_log_tendsto k₀ ℓ ν₀ hk₀ hℓ
  have hScaled := hL.comp (tendsto_id.const_mul_atTop hs)
  have hDiff := (hScaled.sub hL).const_add (2 * ℓ * Real.log s)
  rw [sub_self, add_zero] at hDiff
  refine hDiff.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with C hC
  simp only [Function.comp_apply, id]
  rw [Real.log_mul hs.ne' hC.ne']
  ring

/-- **Doubling.** `A(2C) − A(C) → 2ℓ log 2` as `C → ∞`. -/
theorem bandAbsorption_doubling_tendsto (k₀ ℓ ν₀ : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ) :
    Tendsto (fun C => bandAbsorption k₀ ℓ ν₀ (2 * C) - bandAbsorption k₀ ℓ ν₀ C) atTop
      (𝓝 (2 * ℓ * Real.log 2)) :=
  bandAbsorption_scale_tendsto k₀ ℓ ν₀ 2 hk₀ hℓ two_pos

/-- **Saturated width.** For `C k₀ ≥ 1` the frequencies with optical depth `C k(ν) ≥ 1` form a
set of Lebesgue measure `2ℓ log(C k₀)`. -/
theorem saturatedWidth_eq (k₀ ℓ ν₀ C : ℝ) (hℓ : 0 < ℓ) (hThick : 1 ≤ C * k₀) :
    volume {ν | 1 ≤ C * absorptionCoeff k₀ ℓ ν₀ ν} =
      ENNReal.ofReal (2 * (ℓ * Real.log (C * k₀))) := by
  have ha : 0 < C * k₀ := by linarith
  have hSet : {ν | 1 ≤ C * absorptionCoeff k₀ ℓ ν₀ ν} =
      Metric.closedBall ν₀ (ℓ * Real.log (C * k₀)) := by
    ext ν
    simp only [mem_ofPred_eq, Metric.mem_closedBall, Real.dist_eq, absorptionCoeff]
    rw [← mul_assoc, neg_div, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _),
      ← Real.le_log_iff_exp_le ha, div_le_iff₀ hℓ, mul_comm]
  rw [hSet, Real.volume_closedBall]

end Coelestis.Environmental
