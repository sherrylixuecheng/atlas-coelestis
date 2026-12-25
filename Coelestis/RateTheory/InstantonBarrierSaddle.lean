import Coelestis.RateTheory.InstantonRingPolymer

/-!
# The Im F rate with the barrier contribution taken from the action itself (RT-13)

Theory. In the Im F route to the semiclassical rate, the partition function `Z = Z₀ + Z_b`
gets an imaginary part from the barrier saddle `x_b` of the action: the integral through `x_b`
is taken along the contour rotated into the lower half plane, and only half of it is kept
(Langer; Callan–Coleman). `InstantonRateLaplace` evaluates this with the barrier contribution
**prescribed** as a closed Gaussian in free parameters `Sb` and `κ`. Here the barrier
contribution is the contour integral of the action `f` itself, so `Sb = f(x_b)` and
`κ = f''(x_b)` are derived from `f`.

Setting (all explicit hypotheses):
* `f : ℝ → ℝ` with derivative `f'` everywhere; a separated nondegenerate global minimum `x₀`
  (`f''(x₀) = f₂ > 0`, `e^{−(f − f(x₀))}` integrable), as in `imFreeEnergyRate_asymptotic`;
* a critical point `x_b` of `f` with `f''(x_b) = κ < 0` (the barrier);
* an entire continuation `F : ℂ → ℂ` of `f` (`F x = f x` on `ℝ`, `F` complex differentiable
  everywhere with derivative `F'`, `F'` complex differentiable at `x_b`);
* along the rotated line `z = x_b − i t`, `Re F` exceeds `f(x_b)` by a positive amount away
  from `t = 0`, and `e^{−(Re F − f(x_b))}` is integrable. `Im F` on the line is unrestricted,
  so the integrand oscillates; the line is not assumed to be a steepest-descent path.

Contents.
* `laplace_asymptotic_complex_phase`: Laplace's method for `∫ e^{−(R + iP)/ħ}` with a real part
  `R` having a separated nondegenerate minimum and an imaginary part `P` with `P' = P'' = 0`
  at that point: the ratio to `√(2πħ/R'')` tends to `1`.
* `contourBarrierContribution F x_b ħ = ½ ∫ e^{−F(x_b − i t)/ħ} (−i) dt`.
  `contourBarrierContribution_quadratic`: for the quadratic model
  `F(z) = Sb + κ(z − x_b)²/2` it is exactly the prescription `rotatedBarrierContribution Sb κ ħ`.
* `contourBarrierContribution_asymptotic`: `Z_b / (½ √(2πħ/|κ|) e^{−f(x_b)/ħ}) → −i`, where
  `κ = f''(x_b)` enters only through `f`. The curvature `−κ` along the line and the vanishing of
  the imaginary phase to second order are derived from the Cauchy–Riemann identification
  `F' = f'`, `F'' = f''` on `ℝ`.
* `contourImFreeEnergyRate_asymptotic`: `Γ = −2 arg(Z₀ + Z_b)` satisfies
  `Γ / (√(f₂/|κ|) e^{−(f(x_b) − f(x₀))/ħ}) → 1`. The barrier height `f(x_b) − f(x₀) > 0` is
  derived from the separation hypothesis.

Version: one real dimension, leading order. The factor `½` and the choice of the lower half
plane remain the Langer/Callan–Coleman prescription (written into the definition); for the
quadratic model they are derived by analytic continuation in `InstantonContourContinuation`.

Not covered: the `N`-dimensional (ring-polymer) version with `Z_b` taken from the action
(`ringPolymerImF_asymptotic` still uses the Gaussian prescription with free `Sb`, `H`); the
identification of `f(x_b)` with the bounce action `S₀` (that needs an exact saddle of the
ring-polymer action near the sampled bounce, which is not proved); the assembled
Callan–Coleman formula with the zero-mode factor and `det′`; error terms.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Real Set

namespace Coelestis.RateTheory

/-- The modulus of `e^{−(A + iB)/ħ}` is `e^{−A/ħ}`. -/
private theorem norm_exp_phase (A B ħ : ℝ) :
    ‖Complex.exp (-((A : ℂ) + (B : ℂ) * Complex.I) / ħ)‖ = Real.exp (-A / ħ) := by
  rw [Complex.norm_exp]
  congr 1
  rw [show -((A : ℂ) + (B : ℂ) * Complex.I) / (ħ : ℂ) =
      ((-A / ħ : ℝ) : ℂ) + ((-B / ħ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp

/-- Real part of a curve in `ℂ`: `d/dt Re g(t) = Re g'(t)`. -/
private theorem hasDerivAt_re_comp {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun s => (g s).re) g'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

/-- Imaginary part of a curve in `ℂ`: `d/dt Im g(t) = Im g'(t)`. -/
private theorem hasDerivAt_im_comp {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun s => (g s).im) g'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

/-- Local quadratic lower bound at a nondegenerate critical point. -/
private theorem quadratic_lower_bound (f f' : ℝ → ℝ) (x₀ f₂ : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Deriv : HasDerivAt f' f₂ x₀)
    (hCrit : f' x₀ = 0) (hCurv : 0 < f₂) :
    ∃ δ > 0, ∀ h, |h| < δ → f₂ / 4 * h ^ 2 ≤ f (x₀ + h) - f x₀ := by
  have hLim := tendsto_sub_div_sq_of_critical f f' x₀ f₂ hfDeriv hf'Deriv hCrit
  have hEv : ∀ᶠ h in 𝓝[≠] (0 : ℝ), f₂ / 4 < (f (x₀ + h) - f x₀) / h ^ 2 :=
    hLim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hEv)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  rcases eq_or_ne h 0 with rfl | hne
  · simp
  · have hDist : dist h 0 < δ := by rwa [Real.dist_eq, sub_zero]
    have hLt := hBall hDist hne
    have hPos : 0 < h ^ 2 := by positivity
    rw [lt_div_iff₀ hPos] at hLt
    exact hLt.le

/-- `e^{−η/ħ} / √ħ → 0` as `ħ → 0⁺`. -/
private theorem exp_neg_div_div_sqrt_tendsto (η : ℝ) (hη : 0 < η) :
    Tendsto (fun ħ : ℝ => Real.exp (-η / ħ) / Real.sqrt ħ) (𝓝[>] 0) (𝓝 0) := by
  have hBase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) η hη).comp
    tendsto_inv_nhdsGT_zero
  refine hBase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  have hħ' : (0 : ℝ) < ħ := hħ
  simp only [Function.comp, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  rw [div_eq_mul_inv, mul_comm, div_eq_mul_inv, neg_mul]

/-- **Laplace's method with a complex phase (one variable).** Let the phase be `R + iP` with
`R` having a separated nondegenerate global minimum at `x₀` (`R''(x₀) = r₂ > 0`) and `P`
stationary to second order there (`P'(x₀) = 0`, `P''(x₀) = 0`). Then
`∫ e^{−((R − R(x₀)) + i(P − P(x₀)))/ħ} dx / √(2πħ/r₂) → 1` as `ħ → 0⁺`. -/
theorem laplace_asymptotic_complex_phase (R R' P P' : ℝ → ℝ) (x₀ r₂ : ℝ)
    (hRDeriv : ∀ x, HasDerivAt R (R' x) x) (hR'Deriv : HasDerivAt R' r₂ x₀)
    (hCurv : 0 < r₂)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → R x₀ + η ≤ R x)
    (hInt : Integrable (fun x => Real.exp (-(R x - R x₀))))
    (hPDeriv : ∀ x, HasDerivAt P (P' x) x) (hP'Deriv : HasDerivAt P' 0 x₀)
    (hPCrit : P' x₀ = 0) :
    Tendsto (fun ħ : ℝ => (∫ x, Complex.exp (-(((R x - R x₀ : ℝ) : ℂ) +
        ((P x - P x₀ : ℝ) : ℂ) * Complex.I) / ħ)) /
      ((Real.sqrt (2 * π * ħ / r₂) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  have hRCont : Continuous R :=
    continuous_iff_continuousAt.2 fun x => (hRDeriv x).continuousAt
  have hPCont : Continuous P :=
    continuous_iff_continuousAt.2 fun x => (hPDeriv x).continuousAt
  have hMin : ∀ x, R x₀ ≤ R x := by
    intro x
    rcases eq_or_ne x x₀ with rfl | hne
    · exact le_rfl
    · obtain ⟨η, hη, hFar⟩ := hSep |x - x₀| (abs_pos.2 (sub_ne_zero.2 hne))
      linarith [hFar x le_rfl]
  have hCrit : R' x₀ = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hMin) (hRDeriv x₀)
  obtain ⟨δ, hδ, hQuad⟩ := quadratic_lower_bound R R' x₀ r₂ hRDeriv hR'Deriv hCrit hCurv
  obtain ⟨η, hη, hFar⟩ := hSep δ hδ
  set S : Set ℝ := Metric.ball x₀ δ with hS
  have hSMeas : MeasurableSet S := measurableSet_ball
  set φ : ℝ → ℝ → ℂ := fun ħ x => Complex.exp (-(((R x - R x₀ : ℝ) : ℂ) +
    ((P x - P x₀ : ℝ) : ℂ) * Complex.I) / ħ) with hφ
  have hφCont : ∀ ħ, Continuous (φ ħ) := fun ħ => by
    simp only [hφ]
    fun_prop
  have hφNorm : ∀ ħ x, ‖φ ħ x‖ = Real.exp (-(R x - R x₀) / ħ) := fun ħ x =>
    norm_exp_phase _ _ _
  have hφInt : ∀ ħ, 0 < ħ → ħ ≤ 1 → Integrable (φ ħ) := by
    intro ħ hħ hħ1
    refine hInt.mono' (hφCont ħ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hu : 0 ≤ R x - R x₀ := sub_nonneg.2 (hMin x)
    rw [hφNorm]
    apply Real.exp_le_exp.2
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hħ]
    nlinarith
  set Fn : ℝ → ℝ → ℂ := fun ħ y => S.indicator (φ ħ) (x₀ + Real.sqrt ħ * y) with hFn
  set N : ℝ → ℂ := fun ħ => ∫ y, Fn ħ y with hN
  set far : ℝ → ℂ := fun ħ => ∫ x in Sᶜ, φ ħ x with hfar
  -- Step 1: splitting and rescaling.
  have hSplit : ∀ ħ, 0 < ħ → ħ ≤ 1 →
      (∫ x, φ ħ x) / ((Real.sqrt (2 * π * ħ / r₂) : ℝ) : ℂ) =
        (N ħ + far ħ / (Real.sqrt ħ : ℂ)) / ((Real.sqrt (2 * π / r₂) : ℝ) : ℂ) := by
    intro ħ hħ hħ1
    have hsq : 0 < Real.sqrt ħ := Real.sqrt_pos.2 hħ
    have hNear : ∫ x in S, φ ħ x = (Real.sqrt ħ : ℂ) * N ħ := by
      rw [← integral_indicator hSMeas]
      simp only [hN, hFn]
      rw [Measure.integral_comp_mul_left (fun z => S.indicator (φ ħ) (x₀ + z)) (Real.sqrt ħ),
        integral_add_left_eq_self, abs_inv, abs_of_pos hsq, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hsq.ne', Complex.ofReal_one, one_mul]
    have hSqrt : Real.sqrt (2 * π * ħ / r₂) = Real.sqrt ħ * Real.sqrt (2 * π / r₂) := by
      rw [← Real.sqrt_mul hħ.le]
      congr 1
      ring
    rw [← integral_add_compl hSMeas (hφInt ħ hħ hħ1), hNear, hSqrt]
    have hc : 0 < Real.sqrt (2 * π / r₂) := Real.sqrt_pos.2 (by positivity)
    have hsqC : (Real.sqrt ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsq.ne'
    have hcC : (Real.sqrt (2 * π / r₂) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    push_cast
    field_simp
    rfl
  -- Step 2: dominated convergence for the near region.
  have hNlim : Tendsto N (𝓝[>] 0)
      (𝓝 (∫ y, ((Real.exp (-(r₂ / 2) * y ^ 2) : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => Real.exp (-(r₂ / 4) * y ^ 2)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ħ =>
        (((hφCont ħ).measurable.indicator hSMeas).comp
          (by fun_prop : Measurable fun y : ℝ => x₀ + Real.sqrt ħ * y)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
      refine Eventually.of_forall fun y => ?_
      simp only [hFn]
      by_cases hIn : x₀ + Real.sqrt ħ * y ∈ S
      · rw [indicator_of_mem hIn, hφNorm]
        have hh : |Real.sqrt ħ * y| < δ := by
          simpa [hS, Metric.mem_ball, Real.dist_eq] using hIn
        have hLow := hQuad _ hh
        have hSq : (Real.sqrt ħ * y) ^ 2 = ħ * y ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hħ.1.le]
        rw [hSq] at hLow
        apply Real.exp_le_exp.2
        rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hħ.1]
        linarith
      · rw [indicator_of_notMem hIn, norm_zero]
        positivity
    · exact integrable_exp_neg_mul_sq (by linarith)
    · refine Eventually.of_forall fun y => ?_
      rcases eq_or_ne y 0 with rfl | hy
      · simp only [hFn, mul_zero, add_zero]
        simp only [indicator_of_mem (show x₀ ∈ S from Metric.mem_ball_self hδ)]
        simp [hφ]
      · have hTend : Tendsto (fun ħ : ℝ => Real.sqrt ħ * y) (𝓝[>] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have hC : Continuous fun ħ : ℝ => Real.sqrt ħ * y := by fun_prop
            simpa using (hC.tendsto 0).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ħ hħ
            exact mul_ne_zero (Real.sqrt_pos.2 hħ).ne' hy
        have hRRatio := (tendsto_sub_div_sq_of_critical R R' x₀ r₂ hRDeriv hR'Deriv
          hCrit).comp hTend
        have hPRatio := (tendsto_sub_div_sq_of_critical P P' x₀ 0 hPDeriv hP'Deriv
          hPCrit).comp hTend
        have hC : Continuous fun p : ℝ × ℝ =>
            Complex.exp (-(((p.1 * y ^ 2 : ℝ) : ℂ) + ((p.2 * y ^ 2 : ℝ) : ℂ) * Complex.I)) := by
          fun_prop
        have hLim := (hC.tendsto (r₂ / 2, 0 / 2)).comp (hRRatio.prodMk_nhds hPRatio)
        dsimp only at hLim
        have hTarget : Complex.exp (-(((r₂ / 2 * y ^ 2 : ℝ) : ℂ) +
            (((0 : ℝ) / 2 * y ^ 2 : ℝ) : ℂ) * Complex.I)) =
            ((Real.exp (-(r₂ / 2) * y ^ 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]
          congr 1
          push_cast
          ring
        rw [hTarget] at hLim
        refine hLim.congr' ?_
        have hSmall : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), |Real.sqrt ħ * y| < δ := by
          have hC' : Continuous fun ħ : ℝ => |Real.sqrt ħ * y| := by fun_prop
          have h0 : Tendsto (fun ħ : ℝ => |Real.sqrt ħ * y|) (𝓝 0) (𝓝 0) := by
            simpa using hC'.tendsto 0
          exact (h0.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)
        filter_upwards [hSmall, self_mem_nhdsWithin] with ħ hSm hħ
        have hħ' : (0 : ℝ) < ħ := hħ
        have hIn : x₀ + Real.sqrt ħ * y ∈ S := by
          simpa [hS, Metric.mem_ball, Real.dist_eq] using hSm
        simp only [hFn, indicator_of_mem hIn, hφ, Function.comp]
        have hSq : (Real.sqrt ħ * y) ^ 2 = ħ * y ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hħ'.le]
        rw [hSq]
        have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
        have e1 : (R (x₀ + Real.sqrt ħ * y) - R x₀) / (ħ * y ^ 2) * y ^ 2 =
            (R (x₀ + Real.sqrt ħ * y) - R x₀) / ħ := by field_simp
        have e2 : (P (x₀ + Real.sqrt ħ * y) - P x₀) / (ħ * y ^ 2) * y ^ 2 =
            (P (x₀ + Real.sqrt ħ * y) - P x₀) / ħ := by field_simp
        rw [e1, e2]
        congr 1
        push_cast
        ring
  -- Step 3: the far region is exponentially small.
  set K : ℝ := ∫ x, Real.exp (-(R x - R x₀)) with hK
  have hFarBound : ∀ ħ, 0 < ħ → ħ ≤ 1 →
      ‖far ħ / (Real.sqrt ħ : ℂ)‖ ≤ Real.exp η * K * (Real.exp (-η / ħ) / Real.sqrt ħ) := by
    intro ħ hħ hħ1
    have hBoundInt : Integrable (fun x => Real.exp η * Real.exp (-η / ħ) *
        Real.exp (-(R x - R x₀))) := hInt.const_mul _
    have hFarLe : ‖far ħ‖ ≤ Real.exp η * Real.exp (-η / ħ) * K := by
      calc ‖far ħ‖ ≤ ∫ x in Sᶜ, Real.exp η * Real.exp (-η / ħ) *
              Real.exp (-(R x - R x₀)) := by
            refine norm_integral_le_of_norm_le hBoundInt.integrableOn ?_
            refine (ae_restrict_iff' hSMeas.compl).2 (Eventually.of_forall fun x hx => ?_)
            have hxFar : δ ≤ |x - x₀| := by
              simpa [hS, Metric.mem_ball, Real.dist_eq] using hx
            have hu := hFar x hxFar
            rw [hφNorm, ← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.2
            have hw : 1 ≤ ħ⁻¹ := one_le_inv_iff₀.2 ⟨hħ, hħ1⟩
            simp only [div_eq_mul_inv]
            nlinarith [mul_nonneg (sub_nonneg.2 (show η ≤ R x - R x₀ by linarith))
              (sub_nonneg.2 hw)]
        _ ≤ ∫ x, Real.exp η * Real.exp (-η / ħ) * Real.exp (-(R x - R x₀)) :=
            setIntegral_le_integral hBoundInt
              (Eventually.of_forall fun x => by positivity)
        _ = Real.exp η * Real.exp (-η / ħ) * K := by
            rw [integral_const_mul]
    have hsq : 0 < Real.sqrt ħ := Real.sqrt_pos.2 hħ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsq.le, div_le_iff₀ hsq]
    calc ‖far ħ‖ ≤ Real.exp η * Real.exp (-η / ħ) * K := hFarLe
      _ = Real.exp η * K * (Real.exp (-η / ħ) / Real.sqrt ħ) * Real.sqrt ħ := by
        field_simp
  have hFarLim : Tendsto (fun ħ => far ħ / (Real.sqrt ħ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hMaj := (exp_neg_div_div_sqrt_tendsto η hη).const_mul (Real.exp η * K)
    rw [mul_zero] at hMaj
    refine squeeze_zero_norm' ?_ hMaj
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
    exact hFarBound ħ hħ.1 hħ.2.le
  -- Step 4: combine.
  have hc : (Real.sqrt (2 * π / r₂) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hGauss : ∫ y, ((Real.exp (-(r₂ / 2) * y ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt (2 * π / r₂) : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_gaussian]
    congr 2
    field_simp
  have hAll := (hNlim.add hFarLim).div_const ((Real.sqrt (2 * π / r₂) : ℝ) : ℂ)
  rw [hGauss, add_zero, div_self hc] at hAll
  refine hAll.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
  exact (hSplit ħ hħ.1 hħ.2.le).symm

/-- **Barrier contribution of the action itself.** For an action `F` continued to complex
arguments, one half of `∫ e^{−F(z)/ħ} dz` along the line `z = x_b − i t` through the barrier
point, `dz = −i dt`. The half and the lower half plane are the Langer/Callan–Coleman
prescription; the integrand is the action, not its quadratic model. -/
noncomputable def contourBarrierContribution (F : ℂ → ℂ) (xb ħ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ t : ℝ, Complex.exp (-F ((xb : ℂ) - Complex.I * t) / ħ) * (-Complex.I)

/-- The rate `Γ = (2/ħ) Im F = −2 arg(Z₀ + Z_b)` with the barrier contribution taken from the
continued action `F`. -/
noncomputable def contourImFreeEnergyRate (f : ℝ → ℝ) (F : ℂ → ℂ) (xb ħ : ℝ) : ℝ :=
  -2 * Complex.arg ((wellPartition f ħ : ℂ) + contourBarrierContribution F xb ħ)

/-- For the quadratic model `F(z) = Sb + κ(z − x_b)²/2` the contour contribution is exactly the
Gaussian prescription `rotatedBarrierContribution Sb κ ħ`. -/
theorem contourBarrierContribution_quadratic (Sb κ xb ħ : ℝ) :
    contourBarrierContribution (fun z => (Sb : ℂ) + (κ : ℂ) * (z - xb) ^ 2 / 2) xb ħ =
      rotatedBarrierContribution Sb κ ħ := by
  unfold contourBarrierContribution rotatedBarrierContribution
  simp only [sub_sub_cancel_left]

/-- For the quadratic barrier model the contour rate is the rate of `InstantonRateLaplace`. -/
theorem contourImFreeEnergyRate_quadratic (f : ℝ → ℝ) (Sb κ xb ħ : ℝ) :
    contourImFreeEnergyRate f (fun z => (Sb : ℂ) + (κ : ℂ) * (z - xb) ^ 2 / 2) xb ħ =
      imFreeEnergyRate f Sb κ ħ := by
  unfold contourImFreeEnergyRate imFreeEnergyRate
  rw [contourBarrierContribution_quadratic]

/-- **Steepest-descent asymptotics of the barrier contribution of the action.** For a critical
point `x_b` of `f` with `f''(x_b) = κ < 0` and an entire continuation `F` of `f` whose real part
along `x_b − i t` has a separated minimum at `t = 0`,
`Z_b(ħ) / (½ √(2πħ/|κ|) e^{−f(x_b)/ħ}) → −i` as `ħ → 0⁺`. -/
theorem contourBarrierContribution_asymptotic (f f' : ℝ → ℝ) (F F' : ℂ → ℂ) (xb κ : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Barrier : HasDerivAt f' κ xb)
    (hCritB : f' xb = 0) (hκ : κ < 0)
    (hExt : ∀ x : ℝ, F x = f x) (hFDeriv : ∀ z, HasDerivAt F (F' z) z)
    (hF'Diff : DifferentiableAt ℂ F' (xb : ℂ))
    (hSepC : ∀ δ > 0, ∃ η > 0, ∀ t : ℝ, δ ≤ |t| →
      f xb + η ≤ (F ((xb : ℂ) - Complex.I * t)).re)
    (hIntC : Integrable (fun t : ℝ =>
      Real.exp (-((F ((xb : ℂ) - Complex.I * t)).re - f xb)))) :
    Tendsto (fun ħ => contourBarrierContribution F xb ħ /
      ((1 / 2 * Real.sqrt (2 * π * ħ / (-κ)) * Real.exp (-f xb / ħ) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-Complex.I)) := by
  -- `F' = f'` and `F'' = f''` on the real line.
  have hF'real : ∀ x : ℝ, F' x = f' x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => F y) (F' x) x := (hFDeriv x).comp_ofReal
    have h2 : HasDerivAt (fun y : ℝ => F y) (f' x : ℂ) x := by
      simp_rw [hExt]; exact (hfDeriv x).ofReal_comp
    exact h1.unique h2
  have hF₂ : deriv F' xb = κ := by
    have h1 : HasDerivAt (fun y : ℝ => F' y) (deriv F' xb) xb := hF'Diff.hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun y : ℝ => F' y) (κ : ℂ) xb := by
      simp_rw [hF'real]; exact hf'Barrier.ofReal_comp
    exact h1.unique h2
  -- The contour `γ(t) = x_b − i t`.
  set γ : ℝ → ℂ := fun s => (xb : ℂ) - Complex.I * s with hγdef
  have hγ : ∀ t : ℝ, HasDerivAt γ (-Complex.I) t := by
    intro t
    have h := ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).const_sub (xb : ℂ)
    simpa [hγdef] using h
  have hγ0 : γ 0 = xb := by simp [hγdef]
  have hΦ : ∀ t, HasDerivAt (fun s => F (γ s)) (F' (γ t) * (-Complex.I)) t :=
    fun t => (hFDeriv (γ t)).comp t (hγ t)
  have hF'at : HasDerivAt F' (deriv F' xb) (γ 0) := by
    rw [hγ0]; exact hF'Diff.hasDerivAt
  have hΦ'0 : HasDerivAt (fun s => F' (γ s) * (-Complex.I)) ((-κ : ℝ) : ℂ) 0 := by
    have h := (hF'at.comp 0 (hγ 0)).mul_const (-Complex.I)
    have hv : deriv F' xb * (-Complex.I) * (-Complex.I) = ((-κ : ℝ) : ℂ) := by
      rw [hF₂]; push_cast; linear_combination (κ : ℂ) * Complex.I_sq
    rw [hv] at h
    exact h
  -- Real and imaginary parts of the phase along the contour.
  set R : ℝ → ℝ := fun s => (F (γ s)).re with hR
  set R' : ℝ → ℝ := fun s => (F' (γ s) * (-Complex.I)).re with hR'
  set P : ℝ → ℝ := fun s => (F (γ s)).im with hP
  set P' : ℝ → ℝ := fun s => (F' (γ s) * (-Complex.I)).im with hP'
  have hRDeriv : ∀ t, HasDerivAt R (R' t) t := fun t => hasDerivAt_re_comp (hΦ t)
  have hPDeriv : ∀ t, HasDerivAt P (P' t) t := fun t => hasDerivAt_im_comp (hΦ t)
  have hR'Deriv : HasDerivAt R' (-κ) 0 := by
    have h := hasDerivAt_re_comp hΦ'0
    rw [Complex.ofReal_re] at h
    exact h
  have hP'Deriv : HasDerivAt P' 0 0 := by
    have h := hasDerivAt_im_comp hΦ'0
    rw [Complex.ofReal_im] at h
    exact h
  have hFxb : F (γ 0) = f xb := by rw [hγ0, hExt]
  have hR0 : R 0 = f xb := by simp only [hR, hFxb, Complex.ofReal_re]
  have hP0 : P 0 = 0 := by simp only [hP, hFxb, Complex.ofReal_im]
  have hPCrit : P' 0 = 0 := by
    simp only [hP', hγ0, hF'real, hCritB, Complex.ofReal_zero, zero_mul, Complex.zero_im]
  have hSep : ∀ δ > 0, ∃ η > 0, ∀ t, δ ≤ |t - 0| → R 0 + η ≤ R t := by
    intro δ hδ
    obtain ⟨η, hη, h⟩ := hSepC δ hδ
    exact ⟨η, hη, fun t ht => by rw [hR0]; exact h t (by simpa using ht)⟩
  have hInt : Integrable (fun t => Real.exp (-(R t - R 0))) := by
    rw [hR0]; exact hIntC
  have hLap := laplace_asymptotic_complex_phase R R' P P' 0 (-κ) hRDeriv hR'Deriv
    (neg_pos.2 hκ) hSep hInt hPDeriv hP'Deriv hPCrit
  have hLim := hLap.const_mul (-Complex.I)
  rw [mul_one] at hLim
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  have hħ' : (0 : ℝ) < ħ := hħ
  -- Factor out `e^{−f(x_b)/ħ}`.
  have hPt : ∀ t : ℝ, Complex.exp (-F ((xb : ℂ) - Complex.I * t) / ħ) * (-Complex.I) =
      ((Real.exp (-f xb / ħ) : ℝ) : ℂ) *
        Complex.exp (-(((R t - R 0 : ℝ) : ℂ) + ((P t - P 0 : ℝ) : ℂ) * Complex.I) / ħ) *
        (-Complex.I) := by
    intro t
    congr 1
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hz : F ((xb : ℂ) - Complex.I * t) = ((R t : ℝ) : ℂ) + ((P t : ℝ) : ℂ) * Complex.I :=
      (Complex.re_add_im _).symm
    rw [hz, hR0, hP0]
    push_cast
    ring
  have hsq : 0 < Real.sqrt (2 * π * ħ / (-κ)) := Real.sqrt_pos.2 (by
    have : 0 < -κ := neg_pos.2 hκ
    positivity)
  have hsqC : ((Real.sqrt (2 * π * ħ / (-κ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hsq.ne'
  have heC : ((Real.exp (-f xb / ħ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  unfold contourBarrierContribution
  simp_rw [hPt]
  rw [integral_mul_const, integral_const_mul]
  push_cast
  field_simp

/-- Algebra of the argument: for `Z₀ + c·Re w > 0` and `Im w = −b`,
`arg(Z₀ + c w) = −arctan(c b / (Z₀ + c Re w))`. -/
private theorem arg_add_real_mul (Z₀ c : ℝ) (w : ℂ) (hpos : 0 < Z₀ + c * w.re) :
    Complex.arg ((Z₀ : ℂ) + (c : ℂ) * w) = -Real.arctan (c * (-w.im) / (Z₀ + c * w.re)) := by
  set z : ℂ := (Z₀ : ℂ) + (c : ℂ) * w with hz
  have hre : z.re = Z₀ + c * w.re := by simp [hz]
  have him : z.im = c * w.im := by simp [hz]
  have hBound : |Complex.arg z| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hre]; exact hpos))
  have hTan : Real.tan (Complex.arg z) = -(c * (-w.im) / (Z₀ + c * w.re)) := by
    rw [Complex.tan_arg, hre, him]; ring
  have h := Real.arctan_eq_of_tan_eq hTan ⟨(abs_lt.1 hBound).1, (abs_lt.1 hBound).2⟩
  rw [Real.arctan_neg] at h
  linarith

/-- **Leading asymptotic of `Γ = (2/ħ) Im F` with the barrier contribution taken from the
action.** With the reactant well a separated nondegenerate minimum `x₀` of `f`
(`f''(x₀) = f₂ > 0`), a barrier critical point `x_b` with `f''(x_b) = κ < 0`, and the barrier
contribution the rotated-contour integral of the entire continuation `F` of `f`,
`Γ(ħ) / (√(f₂/|κ|) e^{−(f(x_b) − f(x₀))/ħ}) → 1` as `ħ → 0⁺`. Here `Sb = f(x_b)` and
`κ = f''(x_b)` are derived from `f`, and `f(x_b) > f(x₀)` follows from the separation. -/
theorem contourImFreeEnergyRate_asymptotic (f f' : ℝ → ℝ) (F F' : ℂ → ℂ) (x₀ f₂ xb κ : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Deriv : HasDerivAt f' f₂ x₀)
    (hCurv : 0 < f₂)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (hf'Barrier : HasDerivAt f' κ xb) (hCritB : f' xb = 0) (hκ : κ < 0)
    (hExt : ∀ x : ℝ, F x = f x) (hFDeriv : ∀ z, HasDerivAt F (F' z) z)
    (hF'Diff : DifferentiableAt ℂ F' (xb : ℂ))
    (hSepC : ∀ δ > 0, ∃ η > 0, ∀ t : ℝ, δ ≤ |t| →
      f xb + η ≤ (F ((xb : ℂ) - Complex.I * t)).re)
    (hIntC : Integrable (fun t : ℝ =>
      Real.exp (-((F ((xb : ℂ) - Complex.I * t)).re - f xb)))) :
    Tendsto (fun ħ => contourImFreeEnergyRate f F xb ħ /
      (Real.sqrt (f₂ / (-κ)) * Real.exp (-(f xb - f x₀) / ħ))) (𝓝[>] 0) (𝓝 1) := by
  -- The barrier lies above the well.
  have hne : xb ≠ x₀ := by
    rintro rfl
    have := hf'Deriv.unique hf'Barrier
    linarith
  have hBarrier : f x₀ < f xb := by
    obtain ⟨η, hη, h⟩ := hSep |xb - x₀| (abs_pos.2 (sub_ne_zero.2 hne))
    linarith [h xb le_rfl]
  have hnκ : 0 < -κ := neg_pos.2 hκ
  -- Laplace asymptotics of the well integral.
  set J : ℝ → ℝ := fun ħ => ∫ x, Real.exp (-(f x - f x₀) / ħ) with hJ
  set L : ℝ → ℝ := fun ħ => J ħ / Real.sqrt (2 * π * ħ / f₂) with hLdef
  have hL : Tendsto L (𝓝[>] 0) (𝓝 1) := by
    have h := laplace_asymptotic f f' (fun _ => 1) x₀ f₂ 1 hfDeriv hf'Deriv hCurv hSep hInt
      continuous_const (fun _ => by simp)
    simpa only [one_mul] using h
  -- Barrier asymptotics.
  set c : ℝ → ℝ := fun ħ => 1 / 2 * Real.sqrt (2 * π * ħ / (-κ)) * Real.exp (-f xb / ħ)
    with hcdef
  set w : ℝ → ℂ := fun ħ => contourBarrierContribution F xb ħ / (c ħ : ℂ) with hwdef
  have hw : Tendsto w (𝓝[>] 0) (𝓝 (-Complex.I)) :=
    contourBarrierContribution_asymptotic f f' F F' xb κ hfDeriv hf'Barrier hCritB hκ hExt
      hFDeriv hF'Diff hSepC hIntC
  set a : ℝ → ℝ := fun ħ => (w ħ).re with ha
  set b : ℝ → ℝ := fun ħ => -(w ħ).im with hb
  have haLim : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto _).comp hw
    rw [show (-Complex.I).re = 0 by simp] at h
    exact h
  have hbLim : Tendsto b (𝓝[>] 0) (𝓝 1) := by
    have h := ((Complex.continuous_im.tendsto _).comp hw).neg
    rw [show -(-Complex.I).im = 1 by simp] at h
    exact h
  -- The exponential scale.
  set E : ℝ → ℝ := fun ħ => Real.sqrt (f₂ / (-κ)) * Real.exp (-(f xb - f x₀) / ħ) with hE
  have hEpos : ∀ ħ, 0 < E ħ := fun ħ =>
    mul_pos (Real.sqrt_pos.2 (div_pos hCurv hnκ)) (Real.exp_pos _)
  have hE0 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hInv : Tendsto (fun ħ : ℝ => (f xb - f x₀) * ħ⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.2 hBarrier)
    have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hInv
    have h := hExp.const_mul (Real.sqrt (f₂ / (-κ)))
    rw [mul_zero] at h
    refine h.congr fun ħ => ?_
    simp only [hE, Function.comp, div_eq_mul_inv, neg_mul]
  set ρ : ℝ → ℝ := fun ħ => E ħ / (2 * L ħ) with hρ
  have hLpos : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 0 < L ħ := hL.eventually (lt_mem_nhds one_pos)
  have hρ0 : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
    have h := hE0.div (hL.const_mul 2) (by norm_num)
    rw [zero_div] at h
    exact h
  have hDen : Tendsto (fun ħ => 1 + ρ ħ * a ħ) (𝓝[>] 0) (𝓝 1) := by
    have h := (hρ0.mul haLim).const_add 1
    simpa using h
  set v : ℝ → ℝ := fun ħ => ρ ħ * b ħ / (1 + ρ ħ * a ħ) with hv
  have hbpos : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 0 < b ħ := hbLim.eventually (lt_mem_nhds one_pos)
  have hDenpos : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 0 < 1 + ρ ħ * a ħ :=
    hDen.eventually (lt_mem_nhds one_pos)
  have hv0 : Tendsto v (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (hρ0.mul hbLim).div hDen one_ne_zero
      rw [zero_mul, zero_div] at h
      exact h
    · filter_upwards [hLpos, hbpos, hDenpos] with ħ hLp hbp hDp
      have hρp : 0 < ρ ħ := div_pos (hEpos ħ) (by linarith)
      exact (div_pos (mul_pos hρp hbp) hDp).ne'
  have hArctan : Tendsto (fun x : ℝ => Real.arctan x / x) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.1 (Real.hasDerivAt_arctan 0)
    simp only [zero_add, Real.arctan_zero, sub_zero, smul_eq_mul] at h
    norm_num at h
    refine h.congr fun x => ?_
    rw [div_eq_inv_mul]
  have hLim := (hArctan.comp hv0).mul ((hbLim.div hDen one_ne_zero).div hL one_ne_zero)
  rw [div_one, div_one, mul_one] at hLim
  refine hLim.congr' ?_
  filter_upwards [hLpos, hbpos, hDenpos, self_mem_nhdsWithin] with ħ hLp hbp hDp hħ
  have hħ' : (0 : ℝ) < ħ := hħ
  have hsqf : 0 < Real.sqrt (2 * π * ħ / f₂) := Real.sqrt_pos.2 (by positivity)
  have hJpos : 0 < J ħ := by
    have := mul_pos hLp hsqf
    simpa [hLdef, div_mul_cancel₀ _ hsqf.ne'] using this
  have hZ0 : wellPartition f ħ = Real.exp (-f x₀ / ħ) * J ħ := by
    unfold wellPartition
    rw [hJ, ← integral_const_mul]
    congr 1
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  set Z₀ : ℝ := wellPartition f ħ with hZ0def
  have hZ0pos : 0 < Z₀ := by rw [hZ0]; exact mul_pos (Real.exp_pos _) hJpos
  have hcpos : 0 < c ħ := by
    simp only [hcdef]
    have : 0 < Real.sqrt (2 * π * ħ / (-κ)) := Real.sqrt_pos.2 (by positivity)
    positivity
  -- `c = ρ Z₀`.
  have hcρ : c ħ = ρ ħ * Z₀ := by
    have hSplitSqrt : Real.sqrt (2 * π * ħ / (-κ)) =
        Real.sqrt (f₂ / (-κ)) * Real.sqrt (2 * π * ħ / f₂) := by
      rw [← Real.sqrt_mul (div_pos hCurv hnκ).le]
      congr 1
      field_simp
    have hExpSplit : Real.exp (-f xb / ħ) =
        Real.exp (-(f xb - f x₀) / ħ) * Real.exp (-f x₀ / ħ) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hcdef, hρ, hE, hLdef, hZ0, hSplitSqrt, hExpSplit]
    field_simp
  have hρpos : 0 < ρ ħ := div_pos (hEpos ħ) (by linarith)
  -- `Z_b = c w`.
  have hZb : contourBarrierContribution F xb ħ = (c ħ : ℂ) * w ħ := by
    simp only [hwdef]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hcpos.ne')]
  have hRe : 0 < Z₀ + c ħ * (w ħ).re := by
    rw [hcρ]
    have : Z₀ + ρ ħ * Z₀ * (w ħ).re = Z₀ * (1 + ρ ħ * a ħ) := by simp only [ha]; ring
    rw [this]; exact mul_pos hZ0pos hDp
  have hArg := arg_add_real_mul Z₀ (c ħ) (w ħ) hRe
  have hvEq : c ħ * (-(w ħ).im) / (Z₀ + c ħ * (w ħ).re) = v ħ := by
    simp only [hv, ha, hb, hcρ]
    field_simp
  have hEeq : Real.sqrt (f₂ / (-κ)) * Real.exp (-(f xb - f x₀) / ħ) = 2 * L ħ * ρ ħ := by
    have h2L : 2 * L ħ ≠ 0 := by positivity
    simp only [hρ, hE]
    rw [mul_div_cancel₀ _ h2L]
  have hvpos : 0 < v ħ := div_pos (mul_pos hρpos hbp) hDp
  have hbv : b ħ / (1 + ρ ħ * a ħ) = v ħ / ρ ħ := by
    simp only [hv]
    field_simp
  simp only [contourImFreeEnergyRate, ← hZ0def, hZb, hArg, hvEq, Function.comp, hEeq, Pi.div_apply]
  rw [hbv]
  field_simp

end Coelestis.RateTheory
