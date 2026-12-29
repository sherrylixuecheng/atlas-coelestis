import Coelestis.AdvancedQuantum.AharonovBohmBesselPoisson
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# QA-11 · Aharonov–Bohm channels: the asymptotic phase of the regular solution

Round 6 (`AharonovBohmBesselPoisson`) proved Poisson's integral (`abBesselSeries_poisson`)
`J_ν(x) = 2 (x/2)^ν / (√π Γ(ν+½)) ∫₀¹ (1−t²)^{ν−½} cos(xt) dt` for `ν > −1/2`, and that every
channel of every flux has the Bessel series as its regular solution (QA-11.4). This module
computes the value of the asymptotic phase.

* **Rotated Gamma integral (`abRotGamma_limit`), `−1 < b < 0`.**
  `∫₀^X u^b e^{−iu} du → Γ(b+1) e^{−iπ(b+1)/2}` as `X → ∞` (DLMF 5.9.6 and 5.9.7 together).
  Proof: the complex-rate Gamma integral `∫₀^∞ u^b e^{−λu} du = (1/λ)^{b+1} Γ(b+1)` for
  `Re λ > 0` (DLMF 5.9.1 with `μ = 1`) follows from Mathlib's real-rate formula by the identity
  theorem (both sides are holomorphic on the right half-plane; the left by differentiation under
  the integral sign). The tail `∫_X^∞` is at most `2X^b` uniformly for `λ = ε + i` (integration
  by parts), and `ε → 0⁺` gives `|∫₀^X u^b e^{−iu} du − Γ(b+1)e^{−iπ(b+1)/2}| ≤ 2X^b`.
* **Endpoint (Erdélyi-type) asymptotics (`abCosMoment_asymp`), `−1 < a ≤ 1`.**
  `x^{a+1} ∫₀¹ (1−t²)^a cos(xt) dt − 2^a Γ(a+1) cos(x − (a+1)π/2) → 0`.
  For `−1 < b < 0` and `h` of class `C¹` on `[0, 1]`:
  `x^{b+1} ∫₀¹ (1−t)^b h(t) e^{ixt} dt − e^{ix} h(1) Γ(b+1) e^{−iπ(b+1)/2} → 0`. The substitution
  `t = 1 − s` and the scaling `u = xs` reduce the main term to `abRotGamma_limit`. The remainder
  `s^b (h(1−s) − h(1))` is integrated by parts and is `O(1/x)`. The case `−1 < a < 0` is the real
  part with `h(t) = (1+t)^a`. The case `a = 0` is elementary. For `0 < a ≤ 1` one integration by
  parts gives `∫₀¹ (1−t²)^a cos(xt) dt = (2a/x) ∫₀¹ t (1−t²)^{a−1} sin(xt) dt`, whose
  asymptotics are the imaginary part of the lemma with `h(t) = t(1+t)^{a−1}`, or an elementary
  computation when `a = 1`.
* **Large-argument behaviour of `J_ν` (`abBesselSeries_asymp`), every `ν > −1/2`, `k > 0`.**
  `√r J_ν(kr) − √(2/(πk)) cos(kr − νπ/2 − π/4) → 0` as `r → ∞` (the leading term of DLMF
  10.17.3). For `−1/2 < ν ≤ 3/2` this follows from `abBesselSeries_poisson` and `abCosMoment_asymp` with `a = ν − ½`. Larger
  orders follow by induction from the recurrence `J_{ν−1} + J_{ν+1} = (2ν/x) J_ν` (DLMF 10.6.1;
  Mathlib's `two_mul_self_mul_besselJ`).
* **The channel phase (QA-11.5), every real flux `α`, every channel `m`, `k > 0`.** Let
  `ν = |m − α|`. The asymptotic standing-wave amplitudes `(A, B)` of the regular solution
  (QA-11.4) are `√(2/(πk)) (cos φ, sin φ)` with `φ = νπ/2 + π/4`. Every regular solution
  `f = c J_ν(k·)` of the channel satisfies
  `√r f(r) − c √(2/(πk)) cos(kr − νπ/2 − π/4) → 0`.

Together with QA-11.4 the remainder is `O(1/r)`: `|√r J_ν(kr) − √(2/(πk)) cos(kr − φ)| ≤ C/r`
for `r ≥ 1` and some `C`.

Not covered: the higher terms of the Hankel expansion (only the leading term of DLMF 10.17.3 is
proved), orders `ν ≤ −1/2` (not needed here, since every channel order is `|m − α| ≥ 0`), the
operator domain, and the planar scattering amplitude assembled from the channel phases.

Catalogue: QA-11.
-/

set_option autoImplicit false

open Filter Set MeasureTheory Complex
open scoped Topology Interval

namespace Coelestis.AdvancedQuantum

/-- Integrability of `u^b e^{-λu}` on `(0,∞)`. -/
theorem abRotGamma_integrable {b : ℝ} (hb : -1 < b) {l : ℂ} (hl : 0 < l.re) :
    IntegrableOn (fun u : ℝ => ((u ^ b : ℝ) : ℂ) * cexp (-l * u)) (Ioi 0) := by
  have hI := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hb one_pos hl
  refine hI.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    exact ((continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hu)))).mul
      (by fun_prop : Continuous fun u : ℝ => cexp (-l * u)).continuousAt).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, Complex.norm_exp, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _),
      Real.rpow_one]
    simp

/-- Derivative in `λ` of the damped Gamma integral. -/
theorem abRotGamma_hasDerivAt {b : ℝ} (hb : -1 < b) {l₀ : ℂ} (hl : 0 < l₀.re) :
    HasDerivAt (fun l : ℂ => ∫ u in Ioi (0:ℝ), ((u ^ b : ℝ) : ℂ) * cexp (-l * u))
      (∫ u in Ioi (0:ℝ), ((u ^ b : ℝ) : ℂ) * (cexp (-l₀ * u) * (-(u : ℂ)))) l₀ := by
  set δ := l₀.re / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hball : ∀ l ∈ Metric.ball l₀ δ, δ < l.re := by
    intro l hl'
    have h1 : |l.re - l₀.re| ≤ ‖l - l₀‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    rw [Metric.mem_ball, dist_eq_norm] at hl'
    have := neg_abs_le (l.re - l₀.re)
    linarith
  have hbd := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := b + 1) (by linarith) one_pos
    hδpos
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun l u => ((u ^ b : ℝ) : ℂ) * cexp (-l * u))
    (F' := fun l u => ((u ^ b : ℝ) : ℂ) * (cexp (-l * u) * (-(u : ℂ))))
    (bound := fun u : ℝ => u ^ (b + 1) * Real.exp (-δ * u ^ (1:ℝ)))
    (Metric.ball_mem_nhds l₀ hδpos) ?_ (abRotGamma_integrable hb hl) ?_ ?_ hbd ?_).2
  · exact Eventually.of_forall fun l => ContinuousOn.aestronglyMeasurable (by
      intro u hu
      exact ((continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hu)))).mul
        (by fun_prop : Continuous fun u : ℝ => cexp (-l * u)).continuousAt).continuousWithinAt)
      measurableSet_Ioi
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    exact ((continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hu)))).mul
      ((by fun_prop : Continuous fun u : ℝ => cexp (-l₀ * u) * (-(u : ℂ))).continuousAt))
      |>.continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu l hl'
    have hre := hball l hl'
    rw [norm_mul, norm_mul, Complex.norm_exp, norm_real, norm_neg, norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hu.le _), Real.norm_of_nonneg hu.le, Real.rpow_one,
      Real.rpow_add hu, Real.rpow_one]
    have : (-l * (u : ℂ)).re = -(l.re * u) := by simp
    rw [this]
    have h2 : Real.exp (-(l.re * u)) ≤ Real.exp (-δ * u) := by
      have : δ * u ≤ l.re * u := mul_le_mul_of_nonneg_right hre.le (le_of_lt hu)
      exact Real.exp_le_exp.mpr (by linarith)
    have h3 : 0 ≤ u ^ b := Real.rpow_nonneg hu.le _
    calc u ^ b * (Real.exp (-(l.re * u)) * u) = u ^ b * u * Real.exp (-(l.re * u)) := by ring
      _ ≤ u ^ b * u * Real.exp (-δ * u) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg h3 hu.le)
  · filter_upwards with u l _
    have := ((hasDerivAt_id l).neg.mul_const (u : ℂ)).cexp.const_mul ((u ^ b : ℝ) : ℂ)
    simpa using this

/-- **Gamma integral with complex rate** (DLMF 5.9.1 with `μ = 1`):
`∫₀^∞ u^b e^{-λu} du = (1/λ)^{b+1} Γ(b+1)` for `b > -1`, `Re λ > 0`. -/
theorem abRotGamma_eq {b : ℝ} (hb : -1 < b) {l : ℂ} (hl : 0 < l.re) :
    ∫ u in Ioi (0:ℝ), ((u ^ b : ℝ) : ℂ) * cexp (-l * u) =
      (1 / l) ^ ((b + 1 : ℝ) : ℂ) * Complex.Gamma ((b + 1 : ℝ) : ℂ) := by
  set U : Set ℂ := {c : ℂ | 0 < c.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hne : ∀ c ∈ U, c ≠ 0 := by
    intro c hc h; simp [U, h] at hc
  have hslit : ∀ c ∈ U, 1 / c ∈ slitPlane := by
    intro c hc
    rw [mem_slitPlane_iff, one_div, inv_re]
    exact Or.inl (div_pos hc (normSq_pos.mpr (hne c hc)))
  set e : ℂ := ((b + 1 : ℝ) : ℂ)
  have hf : AnalyticOnNhd ℂ (fun l : ℂ => ∫ u in Ioi (0:ℝ), ((u ^ b : ℝ) : ℂ) * cexp (-l * u)) U :=
    DifferentiableOn.analyticOnNhd (fun c hc =>
      (abRotGamma_hasDerivAt hb hc).differentiableAt.differentiableWithinAt) hUo
  have hg : AnalyticOnNhd ℂ (fun l : ℂ => (1 / l) ^ e * Complex.Gamma e) U := by
    refine DifferentiableOn.analyticOnNhd (fun c hc => ?_) hUo
    have h1 : HasDerivAt (fun l : ℂ => 1 / l) (-(c ^ 2)⁻¹) c := by
      simpa [one_div] using hasDerivAt_inv (hne c hc)
    exact ((h1.cpow_const (c := e) (hslit c hc)).differentiableAt.mul_const _).differentiableWithinAt
  have hU1 : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      (fun l : ℂ => ∫ u in Ioi (0:ℝ), ((u ^ b : ℝ) : ℂ) * cexp (-l * u)) z =
      (fun l : ℂ => (1 / l) ^ e * Complex.Gamma e) z := by
    have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (continuous_ofReal.tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s := {(1:ℝ)}ᶜ))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simpa using hr
    refine ht.frequently (Eventually.frequently ?_)
    have hpos : ∀ᶠ r : ℝ in 𝓝[≠] (1:ℝ), 0 < r :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [hpos] with r hr
    have key := integral_cpow_mul_exp_neg_mul_Ioi (a := e) (r := r)
      (by simp [e]; linarith) hr
    rw [← key]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [ofReal_cpow (le_of_lt hu)]
    congr 2
    · simp [e]
    · ring_nf
  exact hf.eqOn_of_preconnected_of_frequently_eq hg
    (convex_halfSpace_re_gt 0).isPreconnected hU1 hfreq hl


/-- Tail bound: `‖∫_X^∞ u^b e^{-λu} du‖ ≤ 2 X^b` for `-1 < b < 0`, `Re λ > 0`, `|λ| ≥ 1`. -/
theorem abRotGamma_tail {b : ℝ} (hb : -1 < b) (hb0 : b < 0) {l : ℂ} (hl : 0 < l.re)
    (hl1 : 1 ≤ ‖l‖) {X : ℝ} (hX : 0 < X) :
    ‖∫ u in Ioi X, ((u ^ b : ℝ) : ℂ) * cexp (-l * u)‖ ≤ 2 * X ^ b := by
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl1; linarith
  have hexp : ∀ x : ℝ, 0 ≤ x → ‖cexp (-l * x)‖ ≤ 1 := by
    intro x hx
    rw [Complex.norm_exp]
    have : (-l * (x : ℂ)).re = -(l.re * x) := by simp
    rw [this, Real.exp_le_one_iff]; nlinarith
  have hu : ∀ x ∈ Ioi X, HasDerivAt (fun u : ℝ => ((u ^ b : ℝ) : ℂ))
      (((b * x ^ (b - 1) : ℝ)) : ℂ) x := fun x hx =>
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans hX hx)))).ofReal_comp
  have hv : ∀ x ∈ Ioi X, HasDerivAt (fun u : ℝ => -(cexp (-l * u)) / l) (cexp (-l * x)) x := by
    intro x _
    have h1 := (((hasDerivAt_id x).ofReal_comp).const_mul (-l)).cexp
    have h2 := (h1.div_const l).neg
    convert h2 using 1
    · ext u; simp only [Pi.neg_apply, id]; ring
    · field_simp; simp
  have huv' : IntegrableOn (fun x : ℝ => ((x ^ b : ℝ) : ℂ) * cexp (-l * x)) (Ioi X) :=
    (abRotGamma_integrable hb hl).mono_set (Ioi_subset_Ioi hX.le)
  have hbI : IntegrableOn (fun x : ℝ => |b| * x ^ (b - 1)) (Ioi X) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hX).const_mul _
  have hbnd : ∀ x ∈ Ioi X, ‖((b * x ^ (b - 1) : ℝ) : ℂ) * (-(cexp (-l * x)) / l)‖ ≤
      |b| * x ^ (b - 1) := by
    intro x hx
    have hx0 : 0 < x := lt_trans hX hx
    rw [norm_mul, norm_real, norm_div, norm_neg, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have h1 := hexp x hx0.le
    have h2 : ‖cexp (-l * x)‖ / ‖l‖ ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h3 : 0 ≤ |b| * x ^ (b - 1) := by positivity
    calc |b| * x ^ (b - 1) * (‖cexp (-l * x)‖ / ‖l‖) ≤ |b| * x ^ (b - 1) * 1 :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = _ := mul_one _
  have hu'v : IntegrableOn (fun x : ℝ => ((b * x ^ (b - 1) : ℝ) : ℂ) * (-(cexp (-l * x)) / l))
      (Ioi X) := by
    refine hbI.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      have hx0 : 0 < x := lt_trans hX hx
      exact ((continuous_ofReal.continuousAt.comp ((continuousAt_const.mul
        (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hx0)))))).mul
        ((by fun_prop : Continuous fun u : ℝ => -(cexp (-l * u)) / l).continuousAt))
        |>.continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hbnd x hx
  have hcont : ContinuousAt (fun x : ℝ => ((x ^ b : ℝ) : ℂ) * (-(cexp (-l * x)) / l)) X :=
    (continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _
      (Or.inl (ne_of_gt hX)))).mul
      ((by fun_prop : Continuous fun u : ℝ => -(cexp (-l * u)) / l).continuousAt)
  have hzero : Tendsto (fun x : ℝ => ((x ^ b : ℝ) : ℂ) * (-(cexp (-l * x)) / l)) atTop (𝓝 0) := by
    have hp : Tendsto (fun x : ℝ => x ^ b) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (y := -b) (by linarith)
    refine squeeze_zero_norm' ?_ hp
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [norm_mul, norm_real, norm_div, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    have h2 : ‖cexp (-l * x)‖ / ‖l‖ ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [hexp x hx.le]
    calc x ^ b * (‖cexp (-l * x)‖ / ‖l‖) ≤ x ^ b * 1 :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx.le _)
      _ = x ^ b := mul_one _
  have hIBP := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v
    (hcont.tendsto.mono_left nhdsWithin_le_nhds) hzero
  rw [hIBP]
  have hA : ‖((X ^ b : ℝ) : ℂ) * (-(cexp (-l * X)) / l)‖ ≤ X ^ b := by
    rw [norm_mul, norm_real, norm_div, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hX.le _)]
    have h2 : ‖cexp (-l * X)‖ / ‖l‖ ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [hexp X hX.le]
    calc X ^ b * (‖cexp (-l * X)‖ / ‖l‖) ≤ X ^ b * 1 :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hX.le _)
      _ = X ^ b := mul_one _
  have hB : ‖∫ x in Ioi X, ((b * x ^ (b - 1) : ℝ) : ℂ) * (-(cexp (-l * x)) / l)‖ ≤ X ^ b := by
    refine (norm_integral_le_of_norm_le hbI ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hbnd x hx
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hX, abs_of_neg hb0]
      have : b - 1 + 1 = b := by ring
      have hb' : b ≠ 0 := hb0.ne
      rw [this]; field_simp
  calc ‖0 - ((X ^ b : ℝ) : ℂ) * (-(cexp (-l * X)) / l) -
        ∫ x in Ioi X, ((b * x ^ (b - 1) : ℝ) : ℂ) * (-(cexp (-l * x)) / l)‖
      ≤ ‖((X ^ b : ℝ) : ℂ) * (-(cexp (-l * X)) / l)‖ +
        ‖∫ x in Ioi X, ((b * x ^ (b - 1) : ℝ) : ℂ) * (-(cexp (-l * x)) / l)‖ := by
        rw [zero_sub]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
    _ ≤ 2 * X ^ b := by linarith

/-- **`abRotGamma_limit` (proposed). Rotated Gamma integral** (DLMF 5.9.6 and 5.9.7 combined), `-1 < b < 0`:
`∫₀^X u^b e^{-iu} du → Γ(b+1) e^{-iπ(b+1)/2}` as `X → ∞`. -/
theorem abRotGamma_limit {b : ℝ} (hb : -1 < b) (hb0 : b < 0) :
    Tendsto (fun X : ℝ => ∫ u in (0:ℝ)..X, ((u ^ b : ℝ) : ℂ) * cexp (-I * u)) atTop
      (𝓝 ((Real.Gamma (b + 1) : ℂ) * cexp (-(I * (Real.pi * (b + 1) / 2))))) := by
  set e : ℂ := ((b + 1 : ℝ) : ℂ)
  have hL : (Real.Gamma (b + 1) : ℂ) * cexp (-(I * (Real.pi * (b + 1) / 2))) =
      (1 / I) ^ e * Complex.Gamma e := by
    rw [show e = ((b + 1 : ℝ) : ℂ) from rfl, Complex.Gamma_ofReal, one_div, Complex.inv_I,
      cpow_def_of_ne_zero (by simp), log_neg_I, mul_comm]
    congr 1; push_cast; ring_nf
  rw [hL]
  set L := (1 / I) ^ e * Complex.Gamma e
  -- the key estimate for each X > 0
  have key : ∀ X : ℝ, 0 < X →
      ‖(∫ u in (0:ℝ)..X, ((u ^ b : ℝ) : ℂ) * cexp (-I * u)) - L‖ ≤ 2 * X ^ b := by
    intro X hX
    let F : ℝ → ℂ := fun ε => (∫ u in (0:ℝ)..X, ((u ^ b : ℝ) : ℂ) * cexp (-((ε : ℂ) + I) * u)) -
      (1 / ((ε : ℂ) + I)) ^ e * Complex.Gamma e
    have hlim : Tendsto F (𝓝[>] 0)
        (𝓝 ((∫ u in (0:ℝ)..X, ((u ^ b : ℝ) : ℂ) * cexp (-I * u)) - L)) := by
      refine Tendsto.sub ?_ ?_
      · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun u => u ^ b) ?_ ?_ (intervalIntegral.intervalIntegrable_rpow' hb) ?_
        · filter_upwards with ε
          refine ContinuousOn.aestronglyMeasurable (s := Ι 0 X) (fun u hu => ?_) measurableSet_uIoc
          have hu0 : 0 < u := by
            rw [uIoc_of_le hX.le] at hu; exact hu.1
          exact ((continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _
            (Or.inl (ne_of_gt hu0)))).mul
            ((by fun_prop : Continuous fun u : ℝ => cexp (-((ε : ℂ) + I) * u)).continuousAt))
            |>.continuousWithinAt
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          filter_upwards with u hu
          rw [uIoc_of_le hX.le] at hu
          rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _),
            Complex.norm_exp]
          have : (-((ε : ℂ) + I) * (u : ℂ)).re = -(ε * u) := by simp
          rw [this]
          have h1 : Real.exp (-(ε * u)) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [mem_Ioi.mp hε, hu.1]
          calc u ^ b * Real.exp (-(ε * u)) ≤ u ^ b * 1 :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hu.1.le _)
            _ = u ^ b := mul_one _
        · filter_upwards with u _
          have hc : Continuous fun ε : ℝ => ((u ^ b : ℝ) : ℂ) * cexp (-((ε : ℂ) + I) * u) := by
            fun_prop
          have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
          simpa using this
      · have hc : ContinuousAt (fun ε : ℝ => (1 / ((ε : ℂ) + I)) ^ e * Complex.Gamma e) 0 := by
          have h1 : ContinuousAt (fun ε : ℝ => 1 / ((ε : ℂ) + I)) 0 :=
            continuousAt_const.div (by fun_prop) (by simp)
          have h2 : (fun ε : ℝ => 1 / ((ε : ℂ) + I)) 0 ∈ slitPlane := by
            rw [mem_slitPlane_iff]; right; simp
          have h3 : ContinuousAt (fun ε : ℝ => (1 / ((ε : ℂ) + I)) ^ e) 0 :=
            ContinuousAt.comp (g := fun z : ℂ => z ^ e) (f := fun ε : ℝ => 1 / ((ε : ℂ) + I))
              (continuousAt_cpow_const h2) h1
          exact h3.mul continuousAt_const
        have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
        simpa [L] using this
    refine le_of_tendsto (hlim.norm) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    have hre : 0 < ((ε : ℂ) + I).re := by simpa using hε0
    have hn : 1 ≤ ‖(ε : ℂ) + I‖ := by
      have := Complex.abs_im_le_norm ((ε : ℂ) + I)
      simpa using this
    have hsplit := intervalIntegral.integral_interval_add_Ioi
      (abRotGamma_integrable hb hre) ((abRotGamma_integrable hb hre).mono_set
        (Ioi_subset_Ioi hX.le))
    rw [abRotGamma_eq hb hre] at hsplit
    have hF : F ε = -(∫ u in Ioi X, ((u ^ b : ℝ) : ℂ) * cexp (-((ε : ℂ) + I) * u)) := by
      simp only [F, show e = ((b + 1 : ℝ) : ℂ) from rfl]
      rw [← hsplit]; ring
    rw [hF, norm_neg]
    exact abRotGamma_tail hb hb0 hre hn hX
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp : Tendsto (fun X : ℝ => 2 * X ^ b) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (y := -b) (by linarith)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hp
  filter_upwards [eventually_gt_atTop 0] with X hX using key X hX

/-- Integration-by-parts bound for the smooth remainder of the endpoint lemma: with
`φ(s) = s^b (h(1-s) - h(1))`, `‖∫₀¹ φ(s) e^{-ixs} ds‖ ≤ C / x`. -/
theorem abEndpoint_remainder {b : ℝ} (hb : -1 < b) (h h' : ℝ → ℂ) (M : ℝ)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt h (h' t) t) (hc' : ContinuousOn h' (Icc 0 1))
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖h' t‖ ≤ M) {x : ℝ} (hx : 0 < x) :
    ‖∫ s in (0:ℝ)..1, ((s ^ b : ℝ) : ℂ) * (h (1 - s) - h 1) * cexp (-I * x * s)‖ ≤
      (M + (|b| + 1) * M / (b + 1)) / x := by
  have hb1 : 0 < b + 1 := by linarith
  have hmv : ∀ s ∈ Icc (0:ℝ) 1, ‖h (1 - s) - h 1‖ ≤ M * s := by
    intro s hs
    have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h) (f' := h') (fun t ht => (hd t ht).hasDerivWithinAt) hM
      (by simp : (1:ℝ) ∈ Icc (0:ℝ) 1) (by constructor <;> linarith [hs.1, hs.2] :
        (1 - s) ∈ Icc (0:ℝ) 1)
    simpa [Real.norm_eq_abs, abs_of_nonneg hs.1] using this
  set phi : ℝ → ℂ := fun s => ((s ^ b : ℝ) : ℂ) * (h (1 - s) - h 1) with hphidef
  set dphi : ℝ → ℂ := fun s => ((b * s ^ (b - 1) : ℝ) : ℂ) * (h (1 - s) - h 1) +
    ((s ^ b : ℝ) : ℂ) * (-h' (1 - s)) with hdphidef
  set w : ℂ := -I * x with hwdef
  have hw : w ≠ 0 := by simp [w, hx.ne']
  have hwn : ‖w‖ = x := by simp [w, abs_of_pos hx]
  have hew : ∀ s : ℝ, ‖cexp (w * s)‖ = 1 := by
    intro s; rw [Complex.norm_exp]; simp [w]
  set E : ℝ → ℂ := fun s => cexp (w * s) / w with hEdef
  have hEn : ∀ s : ℝ, ‖E s‖ = 1 / x := by
    intro s; simp only [E]; rw [norm_div, hew, hwn]
  have hE : ∀ s : ℝ, HasDerivAt E (cexp (w * s)) s := by
    intro s
    have := (((hasDerivAt_id s).ofReal_comp).const_mul w).cexp.div_const w
    refine this.congr_deriv ?_
    simp only [id, ofReal_one, mul_one]
    rw [mul_div_assoc, div_self hw, mul_one]
  have hphid : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt phi (dphi s) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => ((s ^ b : ℝ) : ℂ)) ((b * s ^ (b - 1) : ℝ) : ℂ) s :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs.1))).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ => h (1 - s) - h 1) (-h' (1 - s)) s := by
      have := (hd (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s
        ((hasDerivAt_id s).const_sub 1)
      simpa using this.sub_const (h 1)
    exact h1.mul h2
  have hdphib : ∀ s ∈ Ioc (0:ℝ) 1, ‖dphi s‖ ≤ (|b| + 1) * M * s ^ b := by
    intro s hs
    have hs0 := hs.1
    have hsb : s ^ (b - 1) * s = s ^ b := by
      rw [← Real.rpow_add_one (ne_of_gt hs0)]; ring_nf
    simp only [dphi]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, norm_neg, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _), abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    have e1 := hmv s ⟨hs0.le, hs.2⟩
    have e2 := hM (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have p1 : 0 ≤ s ^ b := Real.rpow_nonneg hs0.le _
    have p2 : 0 ≤ s ^ (b - 1) := Real.rpow_nonneg hs0.le _
    calc |b| * s ^ (b - 1) * ‖h (1 - s) - h 1‖ + s ^ b * ‖h' (1 - s)‖
        ≤ |b| * s ^ (b - 1) * (M * s) + s ^ b * M := by gcongr
      _ = (|b| + 1) * M * s ^ b := by rw [← hsb]; ring
  have hhc : ∀ s ∈ Icc (0:ℝ) 1, ContinuousAt (fun s : ℝ => h (1 - s)) s := by
    intro s hs
    exact (hd (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).continuousAt.comp
      (continuousAt_const.sub continuousAt_id : ContinuousAt (fun s : ℝ => 1 - s) s)
  have hcontphi : ContinuousOn phi (Icc 0 1) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · subst h0
      have hphi0 : phi 0 = 0 := by simp [phi]
      rw [ContinuousWithinAt, hphi0]
      have hp : Tendsto (fun t : ℝ => M * t ^ (b + 1)) (𝓝[Icc 0 1] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ => M * t ^ (b + 1)) 0 :=
          continuousAt_const.mul (Real.continuousAt_rpow_const 0 (b + 1) (Or.inr hb1.le))
        have := hc.tendsto
        simp only [Real.zero_rpow hb1.ne', mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hp
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [phi]
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _)]
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · subst h0; simp [Real.zero_rpow hb1.ne']
      calc t ^ b * ‖h (1 - t) - h 1‖ ≤ t ^ b * (M * t) :=
            mul_le_mul_of_nonneg_left (hmv t ht) (Real.rpow_nonneg ht.1 _)
        _ = M * t ^ (b + 1) := by rw [Real.rpow_add_one (ne_of_gt h0)]; ring
    · exact ((continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _
        (Or.inl (ne_of_gt h0)))).mul ((hhc s hs).sub continuousAt_const)).continuousWithinAt
  have hEc : Continuous E := by simp only [E]; fun_prop
  have hdphic : ContinuousOn dphi (Ι 0 1) := by
    rw [uIoc_of_le zero_le_one]
    intro s hs
    have h0 := hs.1
    have hm : (1 - s) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hh' : ContinuousWithinAt (fun s : ℝ => h' (1 - s)) (Ioc 0 1) s :=
      (hc' (1 - s) hm).comp (continuousAt_const.sub continuousAt_id).continuousWithinAt
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hr1 : ContinuousAt (fun s : ℝ => (((b * s ^ (b - 1)) : ℝ) : ℂ)) s :=
      continuous_ofReal.continuousAt.comp (continuousAt_const.mul
        (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt h0))))
    have hr2 : ContinuousAt (fun s : ℝ => ((s ^ b : ℝ) : ℂ)) s :=
      continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _
        (Or.inl (ne_of_gt h0)))
    exact (hr1.continuousWithinAt.mul
      ((hhc s ⟨h0.le, hs.2⟩).continuousWithinAt.sub continuousWithinAt_const)).add
      (hr2.continuousWithinAt.mul hh'.neg)
  have hA : IntervalIntegrable (fun s => dphi s * E s) volume 0 1 := by
    refine IntervalIntegrable.mono_fun' (g := fun s : ℝ => (|b| + 1) * M * s ^ b / x)
      ((intervalIntegral.intervalIntegrable_rpow' hb).const_mul _ |>.div_const _)
      ((hdphic.mul hEc.continuousOn).aestronglyMeasurable measurableSet_uIoc) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [norm_mul, hEn]
    calc ‖dphi s‖ * (1 / x) ≤ (|b| + 1) * M * s ^ b * (1 / x) :=
          mul_le_mul_of_nonneg_right (hdphib s hs) (by positivity)
      _ = _ := by ring
  have hB : IntervalIntegrable (fun s => phi s * cexp (w * s)) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (hcontphi.mul (by fun_prop : Continuous fun s : ℝ => cexp (w * s)).continuousOn)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hcontphi.mul hEc.continuousOn) (fun s hs => (hphid s hs).mul (hE s)) (hA.add hB)
  rw [intervalIntegral.integral_add hA hB] at hFTC
  have hphi0 : phi 0 = 0 := by simp [phi]
  simp only [Pi.mul_apply] at hFTC
  rw [hphi0, zero_mul, sub_zero] at hFTC
  have hgoal : (∫ s in (0:ℝ)..1, ((s ^ b : ℝ) : ℂ) * (h (1 - s) - h 1) * cexp (-I * x * s)) =
      phi 1 * E 1 - ∫ s in (0:ℝ)..1, dphi s * E s := by
    rw [← hFTC]; simp only [phi, w]; ring
  rw [hgoal]
  have h1 : ‖phi 1 * E 1‖ ≤ M / x := by
    rw [norm_mul, hEn]
    have : ‖phi 1‖ ≤ M := by
      simp only [phi]
      have := hmv 1 (by simp)
      simpa using this
    calc ‖phi 1‖ * (1 / x) ≤ M * (1 / x) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = M / x := by ring
  have h2 : ‖∫ s in (0:ℝ)..1, dphi s * E s‖ ≤ (|b| + 1) * M / (b + 1) / x := by
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (g := fun s : ℝ =>
      (|b| + 1) * M * s ^ b / x) ?_ ((intervalIntegral.intervalIntegrable_rpow' hb).const_mul _
        |>.div_const _)).trans (le_of_eq ?_)
    · filter_upwards with s hs
      rw [norm_mul, hEn]
      calc ‖dphi s‖ * (1 / x) ≤ (|b| + 1) * M * s ^ b * (1 / x) :=
            mul_le_mul_of_nonneg_right (hdphib s hs) (by positivity)
        _ = _ := by ring
    · rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl hb), Real.one_rpow, Real.zero_rpow hb1.ne']
      ring
  calc ‖phi 1 * E 1 - ∫ s in (0:ℝ)..1, dphi s * E s‖
      ≤ ‖phi 1 * E 1‖ + ‖∫ s in (0:ℝ)..1, dphi s * E s‖ := norm_sub_le _ _
    _ ≤ M / x + (|b| + 1) * M / (b + 1) / x := add_le_add h1 h2
    _ = _ := by ring

/-- **Endpoint (Erdélyi-type) asymptotics**, `-1 < b < 0`, `h` of class `C¹` on `[0,1]`:
`x^{b+1} ∫₀¹ (1-t)^b h(t) e^{ixt} dt - e^{ix} h(1) Γ(b+1) e^{-iπ(b+1)/2} → 0`. -/
theorem abEndpoint_asymp {b : ℝ} (hb : -1 < b) (hb0 : b < 0) (h h' : ℝ → ℂ) (M : ℝ)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt h (h' t) t) (hc' : ContinuousOn h' (Icc 0 1))
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖h' t‖ ≤ M) :
    Tendsto (fun x : ℝ => ((x ^ (b + 1) : ℝ) : ℂ) *
        (∫ t in (0:ℝ)..1, (((1 - t) ^ b : ℝ) : ℂ) * h t * cexp (I * x * t)) -
        cexp (I * x) * (h 1 * ((Real.Gamma (b + 1) : ℂ) *
          cexp (-(I * (Real.pi * (b + 1) / 2)))))) atTop (𝓝 0) := by
  set Λ : ℂ := (Real.Gamma (b + 1) : ℂ) * cexp (-(I * (Real.pi * (b + 1) / 2)))
  set G : ℝ → ℂ := fun X => ∫ u in (0:ℝ)..X, ((u ^ b : ℝ) : ℂ) * cexp (-I * u)
  have hG : Tendsto G atTop (𝓝 Λ) := abRotGamma_limit hb hb0
  set C : ℝ := M + (|b| + 1) * M / (b + 1)
  set R : ℝ → ℂ := fun x =>
    ∫ s in (0:ℝ)..1, ((s ^ b : ℝ) : ℂ) * (h (1 - s) - h 1) * cexp (-I * x * s)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hhc : ∀ s ∈ Icc (0:ℝ) 1, ContinuousAt (fun s : ℝ => h (1 - s)) s := by
    intro s hs
    exact (hd (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).continuousAt.comp
      (continuousAt_const.sub continuousAt_id : ContinuousAt (fun s : ℝ => 1 - s) s)
  have hmeas : ∀ (x : ℝ) (k : ℝ → ℂ), ContinuousOn k (Icc 0 1) →
      AEStronglyMeasurable (fun s : ℝ => ((s ^ b : ℝ) : ℂ) * k s * cexp (-I * x * s))
        (volume.restrict (Ι 0 1)) := by
    intro x k hk
    refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_uIoc
    rw [uIoc_of_le zero_le_one] at hs
    exact (((continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _
      (Or.inl (ne_of_gt hs.1)))).continuousWithinAt.mul
      ((hk s ⟨hs.1.le, hs.2⟩).mono Ioc_subset_Icc_self)).mul
      ((by fun_prop : Continuous fun s : ℝ => cexp (-I * x * s)).continuousWithinAt))
  have hint : ∀ (x : ℝ) (k : ℝ → ℂ) (K : ℝ), ContinuousOn k (Icc 0 1) →
      (∀ s ∈ Icc (0:ℝ) 1, ‖k s‖ ≤ K) →
      IntervalIntegrable (fun s : ℝ => ((s ^ b : ℝ) : ℂ) * k s * cexp (-I * x * s)) volume 0 1 := by
    intro x k K hk hK
    refine IntervalIntegrable.mono_fun' (g := fun s : ℝ => K * s ^ b)
      ((intervalIntegral.intervalIntegrable_rpow' hb).const_mul _) (hmeas x k hk) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    have he : ‖cexp (-I * x * s)‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [he, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK s ⟨hs.1.le, hs.2⟩) (Real.rpow_nonneg hs.1.le _)
  have hkc : ContinuousOn (fun s : ℝ => h (1 - s)) (Icc 0 1) :=
    fun s hs => (hhc s hs).continuousWithinAt
  have hkb : ∀ s ∈ Icc (0:ℝ) 1, ‖h (1 - s)‖ ≤ ‖h 1‖ + M := by
    intro s hs
    have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h) (f' := h') (fun t ht => (hd t ht).hasDerivWithinAt) hM
      (by simp : (1:ℝ) ∈ Icc (0:ℝ) 1) (by constructor <;> linarith [hs.1, hs.2] :
        (1 - s) ∈ Icc (0:ℝ) 1)
    have h2 : ‖(1 - s) - 1‖ ≤ 1 := by
      rw [show (1 - s) - 1 = -s by ring, norm_neg, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
    calc ‖h (1 - s)‖ ≤ ‖h 1‖ + ‖h (1 - s) - h 1‖ := by
          have := norm_add_le (h 1) (h (1 - s) - h 1); simpa using this
      _ ≤ ‖h 1‖ + M * ‖(1 - s) - 1‖ := by linarith
      _ ≤ ‖h 1‖ + M := by nlinarith
  -- the exact decomposition for x > 0
  have hdec : ∀ x : ℝ, 0 < x → ((x ^ (b + 1) : ℝ) : ℂ) *
      (∫ t in (0:ℝ)..1, (((1 - t) ^ b : ℝ) : ℂ) * h t * cexp (I * x * t)) -
      cexp (I * x) * (h 1 * Λ) =
      cexp (I * x) * (h 1 * (G x - Λ) + ((x ^ (b + 1) : ℝ) : ℂ) * R x) := by
    intro x hx
    -- substitution t = 1 - s
    have hsub : (∫ t in (0:ℝ)..1, (((1 - t) ^ b : ℝ) : ℂ) * h t * cexp (I * x * t)) =
        cexp (I * x) * ∫ s in (0:ℝ)..1, ((s ^ b : ℝ) : ℂ) * h (1 - s) * cexp (-I * x * s) := by
      rw [← intervalIntegral.integral_const_mul]
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun s : ℝ => cexp (I * x) * (((s ^ b : ℝ) : ℂ) * h (1 - s) * cexp (-I * x * s))) 1
      simp only [sub_zero, sub_self] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [sub_sub_cancel]
      have e : cexp (I * x * t) = cexp (I * x) * cexp (-I * x * ((1 - t : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [e]; ring
    -- split off h(1)
    have hsplit : (∫ s in (0:ℝ)..1, ((s ^ b : ℝ) : ℂ) * h (1 - s) * cexp (-I * x * s)) =
        h 1 * (∫ s in (0:ℝ)..1, ((s ^ b : ℝ) : ℂ) * cexp (-I * x * s)) + R x := by
      have i1 := hint x (fun s => h (1 - s)) (‖h 1‖ + M) hkc hkb
      have i2 := hint x (fun _ => (1 : ℂ)) 1 continuousOn_const (fun _ _ => by simp)
      simp only [mul_one] at i2
      have i3 : IntervalIntegrable (fun s : ℝ => ((s ^ b : ℝ) : ℂ) * (h (1 - s) - h 1) *
          cexp (-I * x * s)) volume 0 1 := by
        convert i1.sub (i2.const_mul (h 1)) using 1
        funext s; ring
      have hcg : (∫ s in (0:ℝ)..1, ((s ^ b : ℝ) : ℂ) * h (1 - s) * cexp (-I * x * s)) =
          ∫ s in (0:ℝ)..1, (h 1 * (((s ^ b : ℝ) : ℂ) * cexp (-I * x * s)) +
            ((s ^ b : ℝ) : ℂ) * (h (1 - s) - h 1) * cexp (-I * x * s)) :=
        intervalIntegral.integral_congr fun s _ => by ring
      rw [hcg, intervalIntegral.integral_add (i2.const_mul _) i3,
        intervalIntegral.integral_const_mul]
    -- scaling u = x s
    have hscale : ((x ^ (b + 1) : ℝ) : ℂ) *
        (∫ s in (0:ℝ)..1, ((s ^ b : ℝ) : ℂ) * cexp (-I * x * s)) = G x := by
      have hcm := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
        (fun u : ℝ => ((u ^ b : ℝ) : ℂ) * cexp (-I * u)) (ne_of_gt hx)
      simp only [mul_zero, mul_one] at hcm
      have hcong : (∫ s in (0:ℝ)..1, ((x * s) ^ b : ℝ) * cexp (-I * ((x * s : ℝ) : ℂ))) =
          ((x ^ b : ℝ) : ℂ) * ∫ s in (0:ℝ)..1, ((s ^ b : ℝ) : ℂ) * cexp (-I * x * s) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le zero_le_one] at hs
        rw [Real.mul_rpow hx.le hs.1]; push_cast; ring
      have hc2 : ((x ^ (b + 1) : ℝ) : ℂ) = (x : ℂ) * ((x ^ b : ℝ) : ℂ) := by
        rw [Real.rpow_add_one (ne_of_gt hx)]; push_cast; ring
      rw [hc2, mul_assoc, ← hcong, hcm]
      simp only [G, real_smul]
      push_cast
      field_simp
    rw [hsub, hsplit, ← hscale]
    ring
  -- conclude
  have hlim : Tendsto (fun x : ℝ => ‖h 1‖ * ‖G x - Λ‖ + C * x ^ b) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => ‖G x - Λ‖) atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hG)
    have h2 : Tendsto (fun x : ℝ => x ^ b) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (y := -b) (by linarith)
    simpa using (h1.const_mul ‖h 1‖).add (h2.const_mul C)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [hdec x hx, norm_mul]
  have he : ‖cexp (I * x)‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [he, one_mul]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_mul _ _)) ?_)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  have hR := abEndpoint_remainder hb h h' M hd hc' hM hx
  calc x ^ (b + 1) * ‖R x‖ ≤ x ^ (b + 1) * (C / x) :=
        mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg hx.le _)
    _ = C * x ^ b := by
        rw [Real.rpow_add_one (ne_of_gt hx)]; field_simp

/-- Endpoint asymptotics of the sine-type moment `T_b(x) = ∫₀¹ t (1-t²)^b e^{ixt} dt`,
`-1 < b ≤ 0`: `x^{b+1} T_b(x) - e^{ix} 2^b Γ(b+1) e^{-iπ(b+1)/2} → 0`. -/
theorem abSineMoment_asymp {b : ℝ} (hb : -1 < b) (hb0 : b ≤ 0) :
    Tendsto (fun x : ℝ => ((x ^ (b + 1) : ℝ) : ℂ) *
        (∫ t in (0:ℝ)..1, ((t * (1 - t ^ 2) ^ b : ℝ) : ℂ) * cexp (I * x * t)) -
        cexp (I * x) * ((((2:ℝ) ^ b : ℝ) : ℂ) * ((Real.Gamma (b + 1) : ℂ) *
          cexp (-(I * (Real.pi * (b + 1) / 2)))))) atTop (𝓝 0) := by
  rcases lt_or_eq_of_le hb0 with hb0 | hb0
  · set h : ℝ → ℂ := fun t => ((t * (1 + t) ^ b : ℝ) : ℂ)
    set h' : ℝ → ℂ := fun t => (((1 + t) ^ b + t * (b * (1 + t) ^ (b - 1)) : ℝ) : ℂ)
    have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt h (h' t) t := by
      intro t ht
      have hp : (1 + t) ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun y : ℝ => (1 + y) ^ b) (1 * b * (1 + t) ^ (b - 1)) t :=
        ((hasDerivAt_id t).const_add 1).rpow_const (Or.inl hp)
      refine (((hasDerivAt_id t).mul h1).ofReal_comp).congr_deriv ?_
      simp only [h', id]; push_cast; ring
    have hc' : ContinuousOn h' (Icc 0 1) := by
      intro t ht
      have hp : (1 + t) ≠ 0 := by linarith [ht.1]
      have c1 : ContinuousAt (fun y : ℝ => (1 + y) ^ b) t :=
        (continuousAt_const.add continuousAt_id).rpow_const (Or.inl hp)
      have c2 : ContinuousAt (fun y : ℝ => (1 + y) ^ (b - 1)) t :=
        (continuousAt_const.add continuousAt_id).rpow_const (Or.inl hp)
      exact (continuous_ofReal.continuousAt.comp
        (c1.add (continuousAt_id.mul (continuousAt_const.mul c2)))).continuousWithinAt
    have hM : ∀ t ∈ Icc (0:ℝ) 1, ‖h' t‖ ≤ 1 + |b| := by
      intro t ht
      have h1t : 1 ≤ 1 + t := by linarith [ht.1]
      have e1 : (1 + t) ^ b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1t hb0.le
      have e2 : (1 + t) ^ (b - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1t (by linarith)
      have p1 : 0 ≤ (1 + t) ^ b := Real.rpow_nonneg (by linarith) _
      have p2 : 0 ≤ (1 + t) ^ (b - 1) := Real.rpow_nonneg (by linarith) _
      simp only [h', norm_real, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg p1, abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg p2]
      have : t * (|b| * (1 + t) ^ (b - 1)) ≤ |b| := by
        calc t * (|b| * (1 + t) ^ (b - 1)) ≤ 1 * (|b| * 1) := by
              gcongr
              · exact ht.2
          _ = |b| := by ring
      linarith
    have hE := abEndpoint_asymp hb hb0 h h' (1 + |b|) hd hc' hM
    have h1 : h 1 = (((2:ℝ) ^ b : ℝ) : ℂ) := by simp only [h]; norm_num
    rw [h1] at hE
    refine hE.congr fun x => ?_
    congr 2
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [h]
    have : (1 - t ^ 2) ^ b = (1 - t) ^ b * (1 + t) ^ b := by
      rw [← Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1])]; ring_nf
    rw [this]; push_cast; ring
  · subst hb0
    simp only [Real.rpow_zero, mul_one, zero_add, Real.rpow_one, Real.Gamma_one,
      ofReal_one, one_mul]
    have hI : cexp (-(I * ((Real.pi : ℂ) * (((0:ℝ) : ℂ) + 1) / 2))) = -I := by
      simp only [ofReal_zero, zero_add, mul_one]
      rw [show -(I * ((Real.pi : ℂ) / 2)) = ((-(Real.pi / 2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    -- explicit primitive
    have hval : ∀ x : ℝ, 0 < x → (x : ℂ) * (∫ t in (0:ℝ)..1, (t : ℂ) * cexp (I * x * t)) =
        -I * cexp (I * x) + (cexp (I * x) - 1) / x := by
      intro x hx
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      set P : ℝ → ℂ := fun t => ((t : ℂ) / (I * x) + 1 / (x : ℂ) ^ 2) * cexp (I * x * t)
      have hP : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt P ((t : ℂ) * cexp (I * x * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
        have h2 : HasDerivAt (fun t : ℝ => cexp (I * x * t)) (cexp (I * x * t) * (I * x * 1)) t :=
          (h1.const_mul (I * (x : ℂ))).cexp
        have h3 := ((h1.div_const (I * x)).add_const (1 / (x : ℂ) ^ 2)).mul h2
        refine h3.congr_deriv ?_
        field_simp
        ring_nf; simp [Complex.I_sq]
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hP
        (ContinuousOn.intervalIntegrable (by fun_prop))
      rw [this]
      simp only [P, ofReal_one, ofReal_zero, mul_one, mul_zero, Complex.exp_zero, zero_div,
        zero_add]
      field_simp
      ring_nf; simp [Complex.I_sq]
    have hlim : Tendsto (fun x : ℝ => (2:ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [hI, hval x hx]
    have : -I * cexp (I * x) + (cexp (I * x) - 1) / x - cexp (I * x) * -I =
        (cexp (I * x) - 1) / x := by ring
    rw [this, norm_div, norm_real, Real.norm_of_nonneg hx.le]
    have he : ‖cexp (I * x)‖ = 1 := by rw [Complex.norm_exp]; simp
    have : ‖cexp (I * x) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_; rw [he]; simp; norm_num
    exact div_le_div_of_nonneg_right this hx.le


theorem abWeight_intervalIntegrable {b : ℝ} (hb : -1 < b) (g : ℝ → ℂ) (hg : Measurable g)
    (K : ℝ) (hK : ∀ t ∈ Icc (0:ℝ) 1, ‖g t‖ ≤ K) :
    IntervalIntegrable (fun t : ℝ => (((1 - t) ^ b : ℝ) : ℂ) * g t) volume 0 1 := by
  have hrp : IntervalIntegrable (fun t : ℝ => (1 - t) ^ b) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hb).comp_sub_left 1
    norm_num at this
    exact this.symm
  have hm : Measurable fun t : ℝ => (((1 - t) ^ b : ℝ) : ℂ) * g t :=
    (Complex.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const b)).mul hg
  refine IntervalIntegrable.mono_fun' (g := fun t : ℝ => K * (1 - t) ^ b) (hrp.const_mul K)
    hm.aestronglyMeasurable ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hK t ⟨ht.1.le, ht.2⟩) (Real.rpow_nonneg (by linarith [ht.2]) _)

theorem abWeight_intervalIntegrable_real {b : ℝ} (hb : -1 < b) (g : ℝ → ℝ) (hg : Measurable g)
    (K : ℝ) (hK : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ K) :
    IntervalIntegrable (fun t : ℝ => (1 - t) ^ b * g t) volume 0 1 := by
  have hrp : IntervalIntegrable (fun t : ℝ => (1 - t) ^ b) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hb).comp_sub_left 1
    norm_num at this
    exact this.symm
  have hm : Measurable fun t : ℝ => (1 - t) ^ b * g t :=
    ((measurable_const.sub measurable_id).pow_const b).mul hg
  refine IntervalIntegrable.mono_fun' (g := fun t : ℝ => K * (1 - t) ^ b) (hrp.const_mul K)
    hm.aestronglyMeasurable ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hK t ⟨ht.1.le, ht.2⟩) (Real.rpow_nonneg (by linarith [ht.2]) _)

theorem abRe_phase (x θ c : ℝ) :
    (cexp (I * x) * ((c : ℂ) * cexp (-(I * θ)))).re = c * Real.cos (x - θ) := by
  have : cexp (I * x) * ((c : ℂ) * cexp (-(I * θ))) = (c : ℂ) * cexp (((x - θ : ℝ) : ℂ) * I) := by
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [this, re_ofReal_mul, exp_ofReal_mul_I_re]

theorem abIm_phase (x θ c : ℝ) :
    (cexp (I * x) * ((c : ℂ) * cexp (-(I * θ)))).im = c * Real.sin (x - θ) := by
  have : cexp (I * x) * ((c : ℂ) * cexp (-(I * θ))) = (c : ℂ) * cexp (((x - θ : ℝ) : ℂ) * I) := by
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [this, im_ofReal_mul, exp_ofReal_mul_I_im]

theorem abExpI_re_im (w x t : ℝ) :
    (((w : ℝ) : ℂ) * cexp (I * x * t)).re = w * Real.cos (x * t) ∧
    (((w : ℝ) : ℂ) * cexp (I * x * t)).im = w * Real.sin (x * t) := by
  have : cexp (I * x * t) = cexp (((x * t : ℝ) : ℂ) * I) := by congr 1; push_cast; ring
  rw [this, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

/-- **`abCosMoment_asymp` (proposed). Endpoint asymptotics of the Poisson weight**, `-1 < a ≤ 1`:
`x^{a+1} ∫₀¹ (1-t²)^a cos(xt) dt - 2^a Γ(a+1) cos(x - (a+1)π/2) → 0`. -/
theorem abCosMoment_asymp {a : ℝ} (ha : -1 < a) (ha1 : a ≤ 1) :
    Tendsto (fun x : ℝ => x ^ (a + 1) * (∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ a * Real.cos (x * t)) -
      2 ^ a * Real.Gamma (a + 1) * Real.cos (x - (a + 1) * Real.pi / 2)) atTop (𝓝 0) := by
  rcases lt_trichotomy a 0 with ha0 | ha0 | ha0
  · -- `-1 < a < 0`: real part of the endpoint lemma with `h(t) = (1+t)^a`
    set h : ℝ → ℂ := fun t => (((1 + t) ^ a : ℝ) : ℂ)
    set h' : ℝ → ℂ := fun t => ((a * (1 + t) ^ (a - 1) : ℝ) : ℂ)
    have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt h (h' t) t := by
      intro t ht
      have hp : (1 + t) ≠ 0 := by linarith [ht.1]
      refine ((((hasDerivAt_id t).const_add 1).rpow_const (p := a) (Or.inl hp)).ofReal_comp)
        |>.congr_deriv ?_
      simp only [h', id]; push_cast; ring
    have hc' : ContinuousOn h' (Icc 0 1) := by
      intro t ht
      have hp : (1 + t) ≠ 0 := by linarith [ht.1]
      exact (continuous_ofReal.continuousAt.comp (continuousAt_const.mul
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hp)))).continuousWithinAt
    have hM : ∀ t ∈ Icc (0:ℝ) 1, ‖h' t‖ ≤ |a| := by
      intro t ht
      have h1t : 1 ≤ 1 + t := by linarith [ht.1]
      have e2 : (1 + t) ^ (a - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1t (by linarith)
      have p2 : 0 ≤ (1 + t) ^ (a - 1) := Real.rpow_nonneg (by linarith) _
      simp only [h', norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg p2]
      nlinarith [abs_nonneg a]
    have hE := abEndpoint_asymp ha ha0 h h' |a| hd hc' hM
    have hre := (Complex.continuous_re.tendsto 0).comp hE
    rw [Complex.zero_re] at hre
    refine hre.congr' ?_
    filter_upwards with x
    simp only [Function.comp, Complex.sub_re, re_ofReal_mul]
    have hint : IntervalIntegrable (fun t : ℝ => (((1 - t) ^ a : ℝ) : ℂ) * h t *
        cexp (I * x * t)) volume 0 1 := by
      have := abWeight_intervalIntegrable ha (fun t => h t * cexp (I * x * t))
        (by simp only [h]; fun_prop) 1 (by
          intro t ht
          rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
          have : ‖cexp (I * x * t)‖ = 1 := by rw [Complex.norm_exp]; simp
          rw [this, mul_one]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) ha0.le)
      simpa only [mul_assoc] using this
    have hreI : (∫ t in (0:ℝ)..1, (((1 - t) ^ a : ℝ) : ℂ) * h t * cexp (I * x * t)).re =
        ∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ a * Real.cos (x * t) := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [Complex.reCLM_apply, h]
      have e : (1 - t ^ 2) ^ a = (1 - t) ^ a * (1 + t) ^ a := by
        rw [← Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1])]; ring_nf
      rw [e, ← ofReal_mul]
      exact (abExpI_re_im _ x t).1
    rw [hreI]
    have h1 : h 1 = (((2:ℝ) ^ a : ℝ) : ℂ) := by simp only [h]; norm_num
    rw [h1]
    rw [show cexp (I * x) * ((((2:ℝ) ^ a : ℝ) : ℂ) * ((Real.Gamma (a + 1) : ℂ) *
        cexp (-(I * ((Real.pi : ℂ) * ((a : ℂ) + 1) / 2))))) = cexp (I * x) *
        ((((2:ℝ) ^ a * Real.Gamma (a + 1) : ℝ) : ℂ) * cexp (-(I * ((Real.pi * (a + 1) / 2 : ℝ) : ℂ))))
        by push_cast; ring, abRe_phase]
    rw [show x - Real.pi * (a + 1) / 2 = x - (a + 1) * Real.pi / 2 by ring]
  · -- `a = 0`: `∫₀¹ cos(xt) dt = sin x / x`
    subst ha0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hcm := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun u : ℝ => Real.cos u) (ne_of_gt hx)
    simp only [mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at hcm
    simp only [Real.rpow_zero, one_mul, zero_add, Real.rpow_one, Real.Gamma_one]
    rw [hcm, Real.cos_sub_pi_div_two, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul, sub_self]
  · -- `0 < a ≤ 1`: integrate by parts, then the sine moment of order `b = a - 1`
    set b := a - 1 with hbdef
    have hb : -1 < b := by linarith
    have hb0 : b ≤ 0 := by linarith
    have hT := abSineMoment_asymp hb hb0
    have him := ((Complex.continuous_im.tendsto 0).comp hT).const_mul (2 * a)
    rw [Complex.zero_im, mul_zero] at him
    refine him.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp, Complex.sub_im, im_ofReal_mul]
    -- imaginary part of T_b
    have hint : IntervalIntegrable (fun t : ℝ => ((t * (1 - t ^ 2) ^ b : ℝ) : ℂ) *
        cexp (I * x * t)) volume 0 1 := by
      have := abWeight_intervalIntegrable hb (fun t => ((t * (1 + t) ^ b : ℝ) : ℂ) *
        cexp (I * x * t)) (by fun_prop) 1 (by
          intro t ht
          rw [norm_mul, norm_real]
          have : ‖cexp (I * x * t)‖ = 1 := by rw [Complex.norm_exp]; simp
          rw [this, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1,
            abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
          have e1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1] : 1 ≤ 1 + t) hb0
          nlinarith [ht.2, Real.rpow_nonneg (by linarith [ht.1] : (0:ℝ) ≤ 1 + t) b])
      refine this.congr (fun t ht => ?_)
      rw [uIoc_of_le zero_le_one] at ht
      have e : (1 - t ^ 2) ^ b = (1 - t) ^ b * (1 + t) ^ b := by
        rw [← Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1])]; ring_nf
      simp only [e]; push_cast; ring
    have himT : (∫ t in (0:ℝ)..1, ((t * (1 - t ^ 2) ^ b : ℝ) : ℂ) * cexp (I * x * t)).im =
        ∫ t in (0:ℝ)..1, t * (1 - t ^ 2) ^ b * Real.sin (x * t) := by
      rw [← Complex.imCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [Complex.imCLM_apply]
      exact (abExpI_re_im _ x t).2
    rw [himT]
    -- integration by parts
    have hIBP : (∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ a * Real.cos (x * t)) =
        2 * a / x * ∫ t in (0:ℝ)..1, t * (1 - t ^ 2) ^ b * Real.sin (x * t) := by
      have hu : ContinuousOn (fun t : ℝ => (1 - t ^ 2) ^ a) (uIcc 0 1) := by
        intro t _
        exact ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
          (Or.inr ha0.le)).continuousWithinAt
      have hv : ContinuousOn (fun t : ℝ => Real.sin (x * t) / x) (uIcc 0 1) := by
        fun_prop
      have huu' : ∀ t ∈ Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ a)
          (-(2 * a) * (t * (1 - t ^ 2) ^ b)) t := by
        intro t ht
        simp only [zero_le_one, min_eq_left, max_eq_right] at ht
        have hp : (1 - t ^ 2) ≠ 0 := by nlinarith [ht.1, ht.2]
        refine (((hasDerivAt_pow 2 t).const_sub 1).rpow_const (p := a) (Or.inl hp)).congr_deriv ?_
        simp only [hbdef]; push_cast; ring
      have hvv' : ∀ t ∈ Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt (fun t : ℝ => Real.sin (x * t) / x)
          (Real.cos (x * t)) t := by
        intro t _
        have := (((hasDerivAt_id t).const_mul x).sin).div_const x
        refine this.congr_deriv ?_
        simp only [id, mul_one]; field_simp
      have hu' : IntervalIntegrable (fun t : ℝ => -(2 * a) * (t * (1 - t ^ 2) ^ b)) volume 0 1 := by
        have := abWeight_intervalIntegrable_real hb (fun t => -(2 * a) * (t * (1 + t) ^ b))
          (by fun_prop) (2 * a) (by
            intro t ht
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : (0:ℝ) < 2 * a),
              abs_of_nonneg ht.1, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
            have e1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1] : 1 ≤ 1 + t) hb0
            have e2 := Real.rpow_nonneg (by linarith [ht.1] : (0:ℝ) ≤ 1 + t) b
            have : t * (1 + t) ^ b ≤ 1 := by nlinarith [ht.2, ht.1]
            nlinarith)
        refine this.congr (fun t ht => ?_)
        rw [uIoc_of_le zero_le_one] at ht
        have e : (1 - t ^ 2) ^ b = (1 - t) ^ b * (1 + t) ^ b := by
          rw [← Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1])]; ring_nf
        simp only [e]; ring
      have hv' : IntervalIntegrable (fun t : ℝ => Real.cos (x * t)) volume 0 1 :=
        (by fun_prop : Continuous fun t : ℝ => Real.cos (x * t)).intervalIntegrable _ _
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv huu' hvv' hu' hv']
      simp only [one_pow, sub_self, Real.zero_rpow (ne_of_gt ha0), zero_mul, mul_zero,
        Real.sin_zero, zero_div, zero_sub]
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [hIBP]
    have hab : b + 1 = a := by rw [hbdef]; ring
    rw [hab]
    rw [show cexp (I * x) * ((((2:ℝ) ^ b : ℝ) : ℂ) * ((Real.Gamma a : ℂ) *
        cexp (-(I * ((Real.pi : ℂ) * ((b : ℂ) + 1) / 2))))) = cexp (I * x) *
        ((((2:ℝ) ^ b * Real.Gamma a : ℝ) : ℂ) * cexp (-(I * ((Real.pi * a / 2 : ℝ) : ℂ))))
        by rw [hbdef]; push_cast; ring_nf, abIm_phase]
    have hG : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one (ne_of_gt ha0)
    have h2 : (2:ℝ) ^ a = 2 * 2 ^ b := by
      rw [hbdef, Real.rpow_sub (by norm_num), Real.rpow_one]; field_simp
    have hc : Real.cos (x - (a + 1) * Real.pi / 2) = Real.sin (x - Real.pi * a / 2) := by
      rw [← Real.cos_sub_pi_div_two]; ring_nf
    set S := ∫ t in (0:ℝ)..1, t * (1 - t ^ 2) ^ b * Real.sin (x * t) with hS
    rw [hG, h2, hc, Real.rpow_add_one (ne_of_gt hx)]
    field_simp

/-- From Poisson's integral to the phase, for orders `-1/2 < ν ≤ 3/2`. -/
theorem abPhase_of_poisson (J : ℝ → ℝ) {ν : ℝ} (hν : -(1 / 2) < ν) (hν1 : ν ≤ 3 / 2)
    (hP : ∀ x : ℝ, 0 < x → J x = 2 * (x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      ∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (x * t)) :
    Tendsto (fun x : ℝ => Real.sqrt x * J x -
      Real.sqrt (2 / Real.pi) * Real.cos (x - ν * Real.pi / 2 - Real.pi / 4)) atTop (𝓝 0) := by
  set a := ν - 1 / 2 with hadef
  have hC := (abCosMoment_asymp (a := a) (by linarith) (by linarith)).const_mul
    (2 / ((2:ℝ) ^ ν * (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))))
  rw [mul_zero] at hC
  refine hC.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hG : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2ν : 0 < (2:ℝ) ^ ν := Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : a + 1 = ν + 1 / 2 := by rw [hadef]; ring
  rw [hP x hx, ha1]
  have hx1 : Real.sqrt x * (x / 2) ^ ν = x ^ (ν + 1 / 2) / 2 ^ ν := by
    rw [Real.div_rpow hx.le (by norm_num), Real.sqrt_eq_rpow, Real.rpow_add hx]; ring
  have hs2 : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
    Real.sqrt_div' 2 Real.pi_pos.le
  have hcos : Real.cos (x - (ν + 1 / 2) * Real.pi / 2) =
      Real.cos (x - ν * Real.pi / 2 - Real.pi / 4) := by ring_nf
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hq : 2 * ((2:ℝ) ^ a / 2 ^ ν) = Real.sqrt 2 := by
    rw [← Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one (2:ℝ)]
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; rw [hadef]; ring
  have hGne := hG.ne'
  have hpine := hpi.ne'
  have h2νne := h2ν.ne'
  rw [hcos, mul_sub]
  set Iv := ∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ a * Real.cos (x * t) with hIv
  set Gm := Real.Gamma (ν + 1 / 2) with hGm
  set cs := Real.cos (x - ν * Real.pi / 2 - Real.pi / 4) with hcs
  set p := (2:ℝ) ^ ν with hp
  set q := (2:ℝ) ^ a with hqd
  congr 1
  · rw [show Real.sqrt x * (2 * (x / 2) ^ ν / (Real.sqrt Real.pi * Gm) * Iv) =
        2 * (Real.sqrt x * (x / 2) ^ ν) / (Real.sqrt Real.pi * Gm) * Iv by ring, hx1]
    field_simp
  · rw [hs2, ← hq]
    field_simp

/-- Upward induction over the order with the recurrence `J_{ν-1} + J_{ν+1} = (2ν/x) J_ν`. -/
theorem abPhase_all_orders (J : ℝ → ℝ → ℝ)
    (hbase : ∀ ν : ℝ, -(1 / 2) < ν → ν ≤ 3 / 2 → Tendsto (fun x : ℝ => Real.sqrt x * J ν x -
      Real.sqrt (2 / Real.pi) * Real.cos (x - ν * Real.pi / 2 - Real.pi / 4)) atTop (𝓝 0))
    (hrec : ∀ ν x : ℝ, 0 < x → J (ν - 1) x + J (ν + 1) x = 2 * ν / x * J ν x) :
    ∀ ν : ℝ, -(1 / 2) < ν → Tendsto (fun x : ℝ => Real.sqrt x * J ν x -
      Real.sqrt (2 / Real.pi) * Real.cos (x - ν * Real.pi / 2 - Real.pi / 4)) atTop (𝓝 0) := by
  set P : ℝ → Prop := fun ν => Tendsto (fun x : ℝ => Real.sqrt x * J ν x -
      Real.sqrt (2 / Real.pi) * Real.cos (x - ν * Real.pi / 2 - Real.pi / 4)) atTop (𝓝 0)
  -- one step
  have step : ∀ ν : ℝ, P (ν - 1) → P ν → P (ν + 1) := by
    intro ν hm h0
    -- boundedness of √x J_ν
    set B := 1 + Real.sqrt (2 / Real.pi)
    have hbd : ∀ᶠ x in atTop, |Real.sqrt x * J ν x| ≤ B := by
      have := (h0.eventually (Metric.ball_mem_nhds 0 one_pos))
      filter_upwards [this] with x hx
      rw [Real.dist_eq, sub_zero] at hx
      have hc := Real.abs_cos_le_one (x - ν * Real.pi / 2 - Real.pi / 4)
      have hs := Real.sqrt_nonneg (2 / Real.pi)
      calc |Real.sqrt x * J ν x| ≤ |Real.sqrt x * J ν x -
            Real.sqrt (2 / Real.pi) * Real.cos (x - ν * Real.pi / 2 - Real.pi / 4)| +
            |Real.sqrt (2 / Real.pi) * Real.cos (x - ν * Real.pi / 2 - Real.pi / 4)| := by
            have := abs_add_le (Real.sqrt x * J ν x -
              Real.sqrt (2 / Real.pi) * Real.cos (x - ν * Real.pi / 2 - Real.pi / 4))
              (Real.sqrt (2 / Real.pi) * Real.cos (x - ν * Real.pi / 2 - Real.pi / 4))
            simpa using this
        _ ≤ 1 + Real.sqrt (2 / Real.pi) := by
            rw [abs_mul, abs_of_nonneg hs]
            nlinarith
    have hsmall : Tendsto (fun x : ℝ => 2 * ν / x * (Real.sqrt x * J ν x)) atTop (𝓝 0) := by
      have hl : Tendsto (fun x : ℝ => |2 * ν| * B / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero_norm' ?_ hl
      filter_upwards [hbd, eventually_gt_atTop 0] with x hx hx0
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hx0]
      calc |2 * ν| / x * |Real.sqrt x * J ν x| ≤ |2 * ν| / x * B :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = |2 * ν| * B / x := by ring
    have := hsmall.sub hm
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hr := hrec ν x hx
    have hJ : J (ν + 1) x = 2 * ν / x * J ν x - J (ν - 1) x := by linarith
    have hcos : Real.cos (x - (ν + 1) * Real.pi / 2 - Real.pi / 4) =
        -Real.cos (x - (ν - 1) * Real.pi / 2 - Real.pi / 4) := by
      rw [← Real.cos_sub_pi]; ring_nf
    rw [hJ, hcos]
    ring
  -- induction on blocks
  have hQ : ∀ n : ℕ, ∀ μ : ℝ, -(1 / 2) < μ → μ ≤ 1 / 2 → P (μ + n) ∧ P (μ + n + 1) := by
    intro n
    induction n with
    | zero =>
      intro μ hμ hμ1
      simp only [Nat.cast_zero, add_zero]
      exact ⟨hbase μ hμ (by linarith), hbase (μ + 1) (by linarith) (by linarith)⟩
    | succ n ih =>
      intro μ hμ hμ1
      obtain ⟨h1, h2⟩ := ih μ hμ hμ1
      have h3 := step (μ + n + 1) (by rw [show μ + n + 1 - 1 = μ + n by ring]; exact h1) h2
      rw [Nat.cast_succ, show μ + ((n : ℝ) + 1) = μ + n + 1 by ring]
      exact ⟨h2, h3⟩
  intro ν hν
  set n : ℕ := ⌈ν - 1 / 2⌉₊
  have hn1 : ν - 1 / 2 ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < ν - 1 / 2 + 1 := by
    rcases le_or_gt (ν - 1 / 2) 0 with h | h
    · have : n = 0 := Nat.ceil_eq_zero.mpr h
      rw [this]; push_cast; linarith
    · exact Nat.ceil_lt_add_one h.le
  have := (hQ n (ν - n) (by linarith) (by linarith)).1
  rw [show ν - (n : ℝ) + n = ν by ring] at this
  exact this

/-- Scaling: `abBesselSeries ν k r = abBesselSeries ν 1 (k r)`. -/
theorem abBesselSeries_scale (ν k r : ℝ) : abBesselSeries ν k r = abBesselSeries ν 1 (k * r) := by
  simp only [abBesselSeries, one_mul]

/-- The three-term recurrence `J_{ν-1}(x) + J_{ν+1}(x) = (2ν/x) J_ν(x)` (DLMF 10.6.1) for the
real Bessel series, from Mathlib's `two_mul_self_mul_besselJ`. -/
theorem abBesselSeries_recurrence (ν x : ℝ) (hx : 0 < x) :
    abBesselSeries (ν - 1) 1 x + abBesselSeries (ν + 1) 1 x = 2 * ν / x * abBesselSeries ν 1 x := by
  have hrec := two_mul_self_mul_besselJ (ν : ℂ) (x : ℂ)
  rw [abBesselSeries_eq_re _ _ one_pos hx, abBesselSeries_eq_re _ _ one_pos hx,
    abBesselSeries_eq_re _ _ one_pos hx, ofReal_one, one_mul]
  have e1 : ((ν - 1 : ℝ) : ℂ) = (ν : ℂ) - 1 := by push_cast; ring
  have e2 : ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 := by push_cast; ring
  rw [e1, e2]
  have hre := congrArg Complex.re hrec
  have l1 : (2 * (ν : ℂ) * besselJ (ν : ℂ) (x : ℂ)).re = 2 * ν * (besselJ (ν : ℂ) (x : ℂ)).re := by
    rw [show (2 : ℂ) * (ν : ℂ) = ((2 * ν : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
  rw [l1, Complex.add_re, re_ofReal_mul, re_ofReal_mul] at hre
  field_simp
  linarith

/-- **`abBesselSeries_asymp` (proposed).** Large-argument behaviour of the Bessel series (DLMF 10.17.3, leading
term), every order `ν > -1/2`, `k > 0`:
`√r J_ν(kr) - √(2/(πk)) cos(kr - νπ/2 - π/4) → 0` as `r → ∞`. -/
theorem abBesselSeries_asymp (ν k : ℝ) (hν : -(1 / 2) < ν) (hk : 0 < k) :
    Tendsto (fun r : ℝ => Real.sqrt r * abBesselSeries ν k r -
      Real.sqrt (2 / (Real.pi * k)) * Real.cos (k * r - ν * Real.pi / 2 - Real.pi / 4))
      atTop (𝓝 0) := by
  have hunit := abPhase_all_orders (fun ν x => abBesselSeries ν 1 x)
    (fun μ hμ hμ1 => abPhase_of_poisson (fun x => abBesselSeries μ 1 x) hμ hμ1
      (fun x hx => by
        have := abBesselSeries_poisson μ 1 x (by linarith) one_pos hx
        simpa only [one_mul] using this))
    (fun μ x hx => abBesselSeries_recurrence μ x hx) ν hν
  have hk' : Tendsto (fun r : ℝ => k * r) atTop atTop := tendsto_id.const_mul_atTop hk
  have := (hunit.comp hk').const_mul (1 / Real.sqrt k)
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Function.comp]
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  rw [abBesselSeries_scale ν k r, Real.sqrt_mul hk.le,
    show Real.pi * k = k * Real.pi by ring, Real.sqrt_div' 2 (by positivity : (0:ℝ) ≤ k * Real.pi),
    Real.sqrt_mul hk.le, Real.sqrt_div' 2 Real.pi_pos.le]
  field_simp

/-- If `p cos(kr) + q sin(kr) → 0` as `r → ∞` (with `k > 0`), then `p = q = 0`. -/
theorem abTrig_amp_zero {k p q : ℝ} (hk : 0 < k)
    (h : Tendsto (fun r : ℝ => p * Real.cos (k * r) + q * Real.sin (k * r)) atTop (𝓝 0)) :
    p = 0 ∧ q = 0 := by
  have hs1 : Tendsto (fun n : ℕ => 2 * Real.pi * n / k) atTop atTop := by
    have : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact (this.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_div_const hk
  have hs2 : Tendsto (fun n : ℕ => (2 * Real.pi * n + Real.pi / 2) / k) atTop atTop := by
    have : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact (tendsto_atTop_add_const_right _ _ (this.const_mul_atTop
      (by positivity : 0 < 2 * Real.pi))).atTop_div_const hk
  have e1 := h.comp hs1
  have e2 := h.comp hs2
  have v1 : ∀ n : ℕ, (fun r : ℝ => p * Real.cos (k * r) + q * Real.sin (k * r))
      (2 * Real.pi * n / k) = p := by
    intro n
    simp only
    rw [show k * (2 * Real.pi * n / k) = 0 + (n : ℕ) * (2 * Real.pi) by
      field_simp; ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_zero, Real.sin_zero]; ring
  have v2 : ∀ n : ℕ, (fun r : ℝ => p * Real.cos (k * r) + q * Real.sin (k * r))
      ((2 * Real.pi * n + Real.pi / 2) / k) = q := by
    intro n
    simp only
    rw [show k * ((2 * Real.pi * n + Real.pi / 2) / k) = Real.pi / 2 + (n : ℕ) * (2 * Real.pi) by
      field_simp; ring, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  simp only [Function.comp_def, v1, v2] at e1 e2
  exact ⟨tendsto_nhds_unique tendsto_const_nhds e1, tendsto_nhds_unique tendsto_const_nhds e2⟩

/-- **QA-11.5 (proposed).** The Aharonov–Bohm channel phase, every real flux `α`, every channel
`m`, `k > 0`, with `ν = |m - α|`: the asymptotic standing-wave amplitudes of the regular solution
(QA-11.4) are `(A, B) = √(2/(πk)) (cos φ, sin φ)` with `φ = νπ/2 + π/4`; and every regular
solution `f` of the channel satisfies `√r f(r) - c √(2/(πk)) cos(kr - νπ/2 - π/4) → 0` for the
real constant `c` with `f = c J_ν(k·)`. -/
theorem ab_channel_phase_every_flux (α : ℝ) (m : ℤ) (k : ℝ) (hk : 0 < k) :
    (∀ A B C : ℝ, (∀ r, 1 ≤ r → |Real.sqrt r * abBesselSeries |(m : ℝ) - α| k r -
        (A * Real.cos (k * r) + B * Real.sin (k * r))| ≤ C / r) →
      A = Real.sqrt (2 / (Real.pi * k)) * Real.cos (|(m : ℝ) - α| * Real.pi / 2 + Real.pi / 4) ∧
      B = Real.sqrt (2 / (Real.pi * k)) * Real.sin (|(m : ℝ) - α| * Real.pi / 2 + Real.pi / 4)) ∧
    ∀ f' : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f' r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f') r) →
      (∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f' r = k ^ 2 * r ^ 2 * f' r) →
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |f' r| ≤ C) →
      ∃ c : ℝ, (∀ r, 0 < r → f' r = c * abBesselSeries |(m : ℝ) - α| k r) ∧
        Tendsto (fun r : ℝ => Real.sqrt r * f' r - c * Real.sqrt (2 / (Real.pi * k)) *
          Real.cos (k * r - |(m : ℝ) - α| * Real.pi / 2 - Real.pi / 4)) atTop (𝓝 0) := by
  set ν := |(m : ℝ) - α|
  have hν : -(1 / 2) < ν := by have := abs_nonneg ((m : ℝ) - α); linarith
  have hasy := abBesselSeries_asymp ν k hν hk
  set s := Real.sqrt (2 / (Real.pi * k))
  set phi := ν * Real.pi / 2 + Real.pi / 4
  refine ⟨fun A B C hAB => ?_, fun f' hD hD2 hR hB => ?_⟩
  · -- (A - s cos phi) cos(kr) + (B - s sin phi) sin(kr) → 0
    have hO : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun r : ℝ => (A * Real.cos (k * r) + B * Real.sin (k * r)) -
        Real.sqrt r * abBesselSeries ν k r) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hO
      filter_upwards [eventually_ge_atTop 1] with r hr
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hAB r hr
    have h2 := h1.add hasy
    rw [add_zero] at h2
    have h3 : Tendsto (fun r : ℝ => (A - s * Real.cos phi) * Real.cos (k * r) +
        (B - s * Real.sin phi) * Real.sin (k * r)) atTop (𝓝 0) := by
      refine h2.congr fun r => ?_
      have : Real.cos (k * r - ν * Real.pi / 2 - Real.pi / 4) =
          Real.cos (k * r) * Real.cos phi + Real.sin (k * r) * Real.sin phi := by
        rw [← Real.cos_sub]; congr 1
        rw [show phi = ν * Real.pi / 2 + Real.pi / 4 from rfl]; ring
      rw [this]; ring
    obtain ⟨hA, hB'⟩ := abTrig_amp_zero hk h3
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨c, hc⟩ := (ab_channel_regular_exists_every_flux α m k hk).2 f' hD hD2 hR hB
    refine ⟨c, hc, ?_⟩
    have := hasy.const_mul c
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [hc r hr]; ring

end Coelestis.AdvancedQuantum
