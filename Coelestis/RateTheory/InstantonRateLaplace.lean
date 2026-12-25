import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Steepest descent, fluctuation determinant and the Im F rate (RT-13)

Theory. The semiclassical (instanton) rate is obtained by evaluating a Euclidean integral
`∫ g e^{−S/ħ}` by steepest descent: as `ħ → 0⁺` the integral is dominated by the stationary
point of `S`, and the Gaussian fluctuation integral about it gives the prefactor. A barrier
saddle has one negative curvature direction; its Gaussian integral is defined by rotating that
direction into the complex plane, which makes the partition function complex, and the rate
is `Γ = (2/ħ) Im F` with `F = −ħ log Z` (Langer; Callan–Coleman; Miller).

Contents and assumptions (all explicit hypotheses):
* `laplace_asymptotic` (one-dimensional Laplace method): `f` differentiable with derivative
  `f'`, `f'` differentiable at `x₀` with `f₂ = f''(x₀) > 0`; separation — for every `δ > 0`
  there is `η > 0` with `f x ≥ f x₀ + η` when `|x − x₀| ≥ δ`; `e^{−(f − f(x₀))}` integrable;
  amplitude `g` continuous and bounded. Conclusion:
  `∫ g e^{−(f − f(x₀))/ħ} dx / √(2πħ/f₂) → g(x₀)` as `ħ → 0⁺`. Derived inside: `f'(x₀) = 0`,
  the second-order expansion `(f(x₀+h) − f(x₀))/h² → f₂/2` (l'Hôpital), a local quadratic
  lower bound, exponential smallness away from `x₀`, rescaling `x = x₀ + √ħ y` and dominated
  convergence to the Gaussian integral.
* `gaussian_integral_posDef` (fluctuation determinant): for a symmetric positive-definite
  `N × N` matrix `A`, `∫_{ℝᴺ} e^{−xᵀAx/(2ħ)} = √((2πħ)ᴺ / det A)`, by the spectral theorem and
  a volume-preserving orthogonal change of variables.
* `rotatedBarrierContribution` is a **definition (the prescription)**: one half of the
  Gaussian integral about a barrier saddle of action `Sb` and curvature `κ < 0`, taken along
  the contour rotated into the lower half plane. `rotatedBarrierContribution_eq` evaluates
  it as `−i · ½ √(2πħ/|κ|) e^{−Sb/ħ}`.
* `imFreeEnergyRate_asymptotic`: with `Z = Z₀ + Z_b`, `Z₀ = ∫ e^{−f/ħ}` the reactant-well
  integral and `Z_b` the prescription, `Γ = (2/ħ) Im F = −2 arg Z` satisfies
  `Γ / (√(f₂/|κ|) e^{−(Sb − f(x₀))/ħ}) → 1` as `ħ → 0⁺` (with `Sb > f(x₀)`).

Version: one-dimensional Laplace method and one-dimensional `Im F` (one reactant mode and one
unstable mode), finite-dimensional Gaussian determinant; leading order only.

Not covered: the multidimensional Laplace method (the `N`-dimensional result here is the exact
Gaussian integral of a quadratic form, not an asymptotic statement for a general action); a
ring-polymer action with `N` beads and its zero mode; a barrier contribution computed from `f`
(here `Sb`, `κ` are free; see `contourImFreeEnergyRate_asymptotic` in `InstantonBarrierSaddle`);
the justification of the rotation prescription itself (it is a definition); the continuum path
integral; error terms.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Real Set Matrix

namespace Coelestis.RateTheory

/-- Second-order expansion at a critical point: if `f' x₀ = 0` and `f'` has derivative `f₂`
at `x₀`, then `(f(x₀ + h) − f(x₀)) / h² → f₂ / 2` as `h → 0`, `h ≠ 0`. -/
theorem tendsto_sub_div_sq_of_critical (f f' : ℝ → ℝ) (x₀ f₂ : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Deriv : HasDerivAt f' f₂ x₀)
    (hCrit : f' x₀ = 0) :
    Tendsto (fun h => (f (x₀ + h) - f x₀) / h ^ 2) (𝓝[≠] 0) (𝓝 (f₂ / 2)) := by
  have hfCont : Continuous f :=
    continuous_iff_continuousAt.2 fun x => (hfDeriv x).continuousAt
  have hSlope := hasDerivAt_iff_tendsto_slope_zero.1 hf'Deriv
  simp only [hCrit, sub_zero, smul_eq_mul] at hSlope
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun h => f' (x₀ + h)) (g' := fun h => 2 * h)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun h => ((hfDeriv (x₀ + h)).comp_const_add x₀ h).sub_const _
  · exact Eventually.of_forall fun h => by
      simpa using hasDerivAt_pow 2 h
  · exact eventually_nhdsWithin_iff.2 (Eventually.of_forall fun h hh =>
      mul_ne_zero two_ne_zero hh)
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    have hC : Continuous fun h => f (x₀ + h) - f x₀ := by fun_prop
    simpa using hC.tendsto 0
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    have hC : Continuous fun h : ℝ => h ^ 2 := by fun_prop
    simpa using hC.tendsto 0
  · refine (hSlope.div_const 2).congr fun h => ?_
    ring

/-- Local quadratic lower bound at a nondegenerate critical point. -/
private theorem exists_quadratic_lower_bound (f f' : ℝ → ℝ) (x₀ f₂ : ℝ)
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
private theorem tendsto_exp_neg_div_div_sqrt (η : ℝ) (hη : 0 < η) :
    Tendsto (fun ħ : ℝ => Real.exp (-η / ħ) / Real.sqrt ħ) (𝓝[>] 0) (𝓝 0) := by
  have hBase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) η hη).comp
    tendsto_inv_nhdsGT_zero
  refine hBase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  have hħ' : (0 : ℝ) < ħ := hħ
  simp only [Function.comp, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  rw [div_eq_mul_inv, mul_comm, div_eq_mul_inv, neg_mul]

/-- **Laplace's method (one variable).** For a nondegenerate, separated global minimum `x₀`
of `f` with `f''(x₀) = f₂ > 0`, and a bounded continuous amplitude `g`,
`∫ g(x) e^{−(f(x) − f(x₀))/ħ} dx / √(2πħ / f₂) → g(x₀)` as `ħ → 0⁺`. -/
theorem laplace_asymptotic (f f' g : ℝ → ℝ) (x₀ f₂ G : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Deriv : HasDerivAt f' f₂ x₀)
    (hCurv : 0 < f₂)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (hgCont : Continuous g) (hgBound : ∀ x, |g x| ≤ G) :
    Tendsto (fun ħ => (∫ x, g x * Real.exp (-(f x - f x₀) / ħ)) /
      Real.sqrt (2 * π * ħ / f₂)) (𝓝[>] 0) (𝓝 (g x₀)) := by
  have hfCont : Continuous f :=
    continuous_iff_continuousAt.2 fun x => (hfDeriv x).continuousAt
  -- `x₀` is the global minimum, hence a critical point.
  have hMin : ∀ x, f x₀ ≤ f x := by
    intro x
    rcases eq_or_ne x x₀ with rfl | hne
    · exact le_rfl
    · obtain ⟨η, hη, hFar⟩ := hSep |x - x₀| (abs_pos.2 (sub_ne_zero.2 hne))
      linarith [hFar x le_rfl]
  have hCrit : f' x₀ = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hMin) (hfDeriv x₀)
  obtain ⟨δ, hδ, hQuad⟩ := exists_quadratic_lower_bound f f' x₀ f₂ hfDeriv hf'Deriv hCrit hCurv
  obtain ⟨η, hη, hFar⟩ := hSep δ hδ
  have hG : 0 ≤ G := (abs_nonneg _).trans (hgBound x₀)
  set S : Set ℝ := Metric.ball x₀ δ with hS
  have hSMeas : MeasurableSet S := measurableSet_ball
  set φ : ℝ → ℝ → ℝ := fun ħ x => g x * Real.exp (-(f x - f x₀) / ħ) with hφ
  have hφCont : ∀ ħ, Continuous (φ ħ) := fun ħ => by simp only [hφ]; fun_prop
  -- Integrability for `0 < ħ ≤ 1`.
  have hφInt : ∀ ħ, 0 < ħ → ħ ≤ 1 → Integrable (φ ħ) := by
    intro ħ hħ hħ1
    refine (hInt.const_mul G).mono' (hφCont ħ).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hu : 0 ≤ f x - f x₀ := sub_nonneg.2 (hMin x)
    have hExp : Real.exp (-(f x - f x₀) / ħ) ≤ Real.exp (-(f x - f x₀)) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hħ]
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hgBound x) hExp (Real.exp_pos _).le hG
  -- The rescaled near-region integrand.
  set F : ℝ → ℝ → ℝ := fun ħ y => S.indicator (φ ħ) (x₀ + Real.sqrt ħ * y) with hF
  set N : ℝ → ℝ := fun ħ => ∫ y, F ħ y with hN
  set far : ℝ → ℝ := fun ħ => ∫ x in Sᶜ, φ ħ x with hfar
  -- Step 1: splitting and rescaling.
  have hSplit : ∀ ħ, 0 < ħ → ħ ≤ 1 →
      (∫ x, φ ħ x) / Real.sqrt (2 * π * ħ / f₂) =
        (N ħ + far ħ / Real.sqrt ħ) / Real.sqrt (2 * π / f₂) := by
    intro ħ hħ hħ1
    have hsq : 0 < Real.sqrt ħ := Real.sqrt_pos.2 hħ
    have hNear : ∫ x in S, φ ħ x = Real.sqrt ħ * N ħ := by
      rw [← integral_indicator hSMeas]
      simp only [hN, hF]
      rw [Measure.integral_comp_mul_left (fun z => S.indicator (φ ħ) (x₀ + z)) (Real.sqrt ħ),
        integral_add_left_eq_self, abs_inv, abs_of_pos hsq, smul_eq_mul,
        mul_inv_cancel_left₀ hsq.ne']
    have hSqrt : Real.sqrt (2 * π * ħ / f₂) = Real.sqrt ħ * Real.sqrt (2 * π / f₂) := by
      rw [← Real.sqrt_mul hħ.le]
      congr 1
      ring
    rw [← integral_add_compl hSMeas (hφInt ħ hħ hħ1), hNear, hSqrt]
    have hc : 0 < Real.sqrt (2 * π / f₂) := Real.sqrt_pos.2 (by positivity)
    field_simp
    rfl
  -- Step 2: dominated convergence for the near region.
  have hNlim : Tendsto N (𝓝[>] 0) (𝓝 (∫ y, g x₀ * Real.exp (-(f₂ / 2) * y ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => G * Real.exp (-(f₂ / 4) * y ^ 2)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ħ =>
        (((hφCont ħ).measurable.indicator hSMeas).comp
          (by fun_prop : Measurable fun y : ℝ => x₀ + Real.sqrt ħ * y)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
      refine Eventually.of_forall fun y => ?_
      simp only [hF]
      by_cases hIn : x₀ + Real.sqrt ħ * y ∈ S
      · rw [indicator_of_mem hIn]
        simp only [hφ]
        have hh : |Real.sqrt ħ * y| < δ := by
          simpa [hS, Metric.mem_ball, Real.dist_eq] using hIn
        have hLow := hQuad _ hh
        have hSq : (Real.sqrt ħ * y) ^ 2 = ħ * y ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hħ.1.le]
        rw [hSq] at hLow
        have hExp : Real.exp (-(f (x₀ + Real.sqrt ħ * y) - f x₀) / ħ) ≤
            Real.exp (-(f₂ / 4) * y ^ 2) := by
          apply Real.exp_le_exp.2
          rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hħ.1]
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hgBound _) hExp (Real.exp_pos _).le hG
      · rw [indicator_of_notMem hIn, norm_zero]
        positivity
    · exact (integrable_exp_neg_mul_sq (by linarith)).const_mul G
    · refine Eventually.of_forall fun y => ?_
      rcases eq_or_ne y 0 with rfl | hy
      · simp only [hF, mul_zero, add_zero]
        simp only [indicator_of_mem (show x₀ ∈ S from Metric.mem_ball_self hδ)]
        simp [hφ]
      · -- `h = √ħ y → 0` through nonzero values.
        have hTend : Tendsto (fun ħ : ℝ => Real.sqrt ħ * y) (𝓝[>] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have hC : Continuous fun ħ : ℝ => Real.sqrt ħ * y := by fun_prop
            simpa using (hC.tendsto 0).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ħ hħ
            exact mul_ne_zero (Real.sqrt_pos.2 hħ).ne' hy
        have hRatio := (tendsto_sub_div_sq_of_critical f f' x₀ f₂ hfDeriv hf'Deriv
          hCrit).comp hTend
        have hgLim : Tendsto (fun ħ : ℝ => g (x₀ + Real.sqrt ħ * y)) (𝓝[>] 0) (𝓝 (g x₀)) := by
          have hC := hgCont.tendsto x₀
          have hArg : Tendsto (fun ħ : ℝ => x₀ + Real.sqrt ħ * y) (𝓝[>] 0) (𝓝 x₀) := by
            simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds (x := x₀))).add
              (tendsto_nhdsWithin_iff.1 hTend).1
          exact hC.comp hArg
        have hLim := hgLim.mul (Real.continuous_exp.tendsto _ |>.comp
          ((hRatio.const_mul (y ^ 2)).neg))
        have hTarget : g x₀ * Real.exp (-(y ^ 2 * (f₂ / 2))) =
            g x₀ * Real.exp (-(f₂ / 2) * y ^ 2) := by ring_nf
        rw [hTarget] at hLim
        refine hLim.congr' ?_
        -- Eventually `√ħ |y| < δ`, so the indicator is `1`.
        have hSmall : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), |Real.sqrt ħ * y| < δ := by
          have hC : Continuous fun ħ : ℝ => |Real.sqrt ħ * y| := by fun_prop
          have h0 : Tendsto (fun ħ : ℝ => |Real.sqrt ħ * y|) (𝓝 0) (𝓝 0) := by
            simpa using hC.tendsto 0
          exact (h0.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)
        filter_upwards [hSmall, self_mem_nhdsWithin] with ħ hSm hħ
        have hħ' : (0 : ℝ) < ħ := hħ
        have hIn : x₀ + Real.sqrt ħ * y ∈ S := by
          simpa [hS, Metric.mem_ball, Real.dist_eq] using hSm
        simp only [hF, indicator_of_mem hIn, hφ, Function.comp]
        congr 2
        have hSq : (Real.sqrt ħ * y) ^ 2 = ħ * y ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hħ'.le]
        rw [hSq]
        field_simp
  -- Step 3: the far region is exponentially small.
  set K : ℝ := ∫ x, Real.exp (-(f x - f x₀)) with hK
  have hFarBound : ∀ ħ, 0 < ħ → ħ ≤ 1 →
      ‖far ħ / Real.sqrt ħ‖ ≤ G * Real.exp η * K * (Real.exp (-η / ħ) / Real.sqrt ħ) := by
    intro ħ hħ hħ1
    have hBoundInt : Integrable (fun x => G * Real.exp η * Real.exp (-η / ħ) *
        Real.exp (-(f x - f x₀))) := hInt.const_mul _
    have hFarLe : ‖far ħ‖ ≤ G * Real.exp η * Real.exp (-η / ħ) * K := by
      calc ‖far ħ‖ ≤ ∫ x in Sᶜ, G * Real.exp η * Real.exp (-η / ħ) *
              Real.exp (-(f x - f x₀)) := by
            refine norm_integral_le_of_norm_le hBoundInt.integrableOn ?_
            refine (ae_restrict_iff' hSMeas.compl).2 (Eventually.of_forall fun x hx => ?_)
            have hxFar : δ ≤ |x - x₀| := by
              simpa [hS, Metric.mem_ball, Real.dist_eq] using hx
            have hu := hFar x hxFar
            have hExp : Real.exp (-(f x - f x₀) / ħ) ≤
                Real.exp η * Real.exp (-η / ħ) * Real.exp (-(f x - f x₀)) := by
              rw [← Real.exp_add, ← Real.exp_add]
              apply Real.exp_le_exp.2
              have hw : 1 ≤ ħ⁻¹ := one_le_inv_iff₀.2 ⟨hħ, hħ1⟩
              simp only [div_eq_mul_inv]
              nlinarith [mul_nonneg (sub_nonneg.2 (show η ≤ f x - f x₀ by linarith))
                (sub_nonneg.2 hw)]
            simp only [hφ]
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            calc |g x| * Real.exp (-(f x - f x₀) / ħ)
                ≤ G * (Real.exp η * Real.exp (-η / ħ) * Real.exp (-(f x - f x₀))) :=
                  mul_le_mul (hgBound x) hExp (Real.exp_pos _).le hG
              _ = _ := by ring
        _ ≤ ∫ x, G * Real.exp η * Real.exp (-η / ħ) * Real.exp (-(f x - f x₀)) :=
            setIntegral_le_integral hBoundInt
              (Eventually.of_forall fun x => by positivity)
        _ = G * Real.exp η * Real.exp (-η / ħ) * K := by
            rw [integral_const_mul]
    have hsq : 0 < Real.sqrt ħ := Real.sqrt_pos.2 hħ
    rw [norm_div, Real.norm_of_nonneg hsq.le, div_le_iff₀ hsq]
    calc ‖far ħ‖ ≤ G * Real.exp η * Real.exp (-η / ħ) * K := hFarLe
      _ = G * Real.exp η * K * (Real.exp (-η / ħ) / Real.sqrt ħ) * Real.sqrt ħ := by
        field_simp
  have hFarLim : Tendsto (fun ħ => far ħ / Real.sqrt ħ) (𝓝[>] 0) (𝓝 0) := by
    have hMaj := (tendsto_exp_neg_div_div_sqrt η hη).const_mul (G * Real.exp η * K)
    rw [mul_zero] at hMaj
    refine squeeze_zero_norm' ?_ hMaj
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
    exact hFarBound ħ hħ.1 hħ.2.le
  -- Step 4: combine.
  have hc : Real.sqrt (2 * π / f₂) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hGauss : ∫ y, g x₀ * Real.exp (-(f₂ / 2) * y ^ 2) = g x₀ * Real.sqrt (2 * π / f₂) := by
    rw [integral_const_mul, integral_gaussian]
    congr 2
    field_simp
  have hAll := (hNlim.add hFarLim).div_const (Real.sqrt (2 * π / f₂))
  rw [hGauss, add_zero, mul_div_cancel_right₀ _ hc] at hAll
  refine hAll.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
  exact (hSplit ħ hħ.1 hħ.2.le).symm

/-- **Gaussian fluctuation determinant.** For a symmetric positive-definite `N × N` matrix `A`
(the Hessian at a nondegenerate minimum), `∫_{ℝᴺ} e^{−xᵀAx/(2ħ)} dx = √((2πħ)ᴺ / det A)`.
Proved by orthogonal diagonalisation (spectral theorem), the volume-preserving change of
variables `y = Uᵀx`, Fubini and the one-dimensional Gaussian integral. -/
theorem gaussian_integral_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (ħ : ℝ) (hħ : 0 < ħ) :
    ∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * ħ)) =
      Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / A.det) := by
  set U : Matrix ι ι ℝ := (hA.1.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set ev : ι → ℝ := hA.1.eigenvalues with hev
  have hSpec : A = U * diagonal ev * Uᵀ := by
    conv_lhs => rw [hA.1.spectral_theorem]
    simp [hU, hev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have hQuad : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) = ∑ i, ev i * (Uᵀ *ᵥ x) i ^ 2 := by
    intro x
    rw [hSpec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hUnit : U ∈ unitaryGroup ι ℝ := (hA.1.eigenvectorUnitary).2
  have hDetU : |det Uᵀ| = 1 := by
    have hd := (det_of_mem_unitary hUnit).1
    rw [star_trivial] at hd
    rw [det_transpose]
    have hSq : |det U| * |det U| = 1 := by rw [← abs_mul, hd, abs_one]
    nlinarith [abs_nonneg (det U)]
  have hDetNe : det Uᵀ ≠ 0 := by
    intro h; rw [h, abs_zero] at hDetU; exact zero_ne_one hDetU
  have hMap : Measure.map (Uᵀ).mulVecLin (volume : Measure (ι → ℝ)) = volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hDetNe, abs_inv, hDetU, inv_one,
      ENNReal.ofReal_one, one_smul]
  have hPos : ∀ i, 0 < ev i := fun i => hA.eigenvalues_pos i
  set H : (ι → ℝ) → ℝ := fun y => ∏ i, Real.exp (-(ev i / (2 * ħ)) * y i ^ 2) with hH
  have hIntegrand : ∀ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * ħ)) = H (Uᵀ *ᵥ x) := by
    intro x
    simp only [hQuad, hH]
    rw [← Real.exp_sum]
    congr 1
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hIntegrand]
  have hHMeas : AEStronglyMeasurable H (Measure.map (Uᵀ).mulVecLin volume) := by
    rw [hMap]; exact (by fun_prop : Continuous H).aestronglyMeasurable
  have hLinMeas : AEMeasurable (Uᵀ).mulVecLin (volume : Measure (ι → ℝ)) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable.aemeasurable
  have hComp := integral_map hLinMeas hHMeas
  rw [hMap] at hComp
  simp only [mulVecLin_apply] at hComp
  rw [← hComp]
  simp only [hH]
  rw [integral_fintype_prod_volume_eq_prod (f := fun i y => Real.exp (-(ev i / (2 * ħ)) * y ^ 2))]
  simp_rw [integral_gaussian]
  rw [← Real.sqrt_prod _ (fun i _ => div_nonneg pi_pos.le (div_pos (hPos i) (by positivity)).le),
    hA.1.det_eq_prod_eigenvalues]
  congr 1
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [← hev, Finset.prod_congr rfl (fun i _ => show π / (ev i / (2 * ħ)) = (2 * π * ħ) / ev i by
    field_simp [(hPos i).ne']), Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]


/-- Reactant-well partition integral `Z₀(ħ) = ∫ e^{−f(x)/ħ} dx`. -/
noncomputable def wellPartition (f : ℝ → ℝ) (ħ : ℝ) : ℝ :=
  ∫ x, Real.exp (-f x / ħ)

/-- **Prescription (an explicit definition, not a theorem).** The contribution of a barrier
saddle with action `Sb` and negative curvature `κ < 0` is one half of the Gaussian integral
about the saddle taken along the steepest-descent contour rotated into the lower half plane,
`x = x_b − i t`: `½ ∫ exp(−(Sb + κ (x − x_b)²/2)/ħ) dx` with `dx = −i dt`. -/
noncomputable def rotatedBarrierContribution (Sb κ ħ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ t : ℝ,
    Complex.exp (-((Sb : ℂ) + (κ : ℂ) * (-(Complex.I * t)) ^ 2 / 2) / ħ) * (-Complex.I)

/-- The rate `Γ = (2/ħ) Im F` with `F = −ħ log Z` and `Z = Z₀ + Z_b`, i.e. `Γ = −2 arg Z`. -/
noncomputable def imFreeEnergyRate (f : ℝ → ℝ) (Sb κ ħ : ℝ) : ℝ :=
  -2 * Complex.arg ((wellPartition f ħ : ℂ) + rotatedBarrierContribution Sb κ ħ)

/-- Evaluation of the rotated-contour barrier contribution: it is purely imaginary,
`Z_b = −i · ½ √(2πħ/|κ|) e^{−Sb/ħ}`. -/
theorem rotatedBarrierContribution_eq (Sb κ ħ : ℝ) (hħ : 0 < ħ) :
    rotatedBarrierContribution Sb κ ħ =
      -Complex.I * ((1 / 2 * Real.sqrt (2 * π * ħ / (-κ)) * Real.exp (-Sb / ħ) : ℝ) : ℂ) := by
  have hPt : ∀ t : ℝ,
      Complex.exp (-((Sb : ℂ) + (κ : ℂ) * (-(Complex.I * t)) ^ 2 / 2) / ħ) * (-Complex.I) =
        ((Real.exp (-Sb / ħ) * Real.exp (-(-κ / (2 * ħ)) * t ^ 2) : ℝ) : ℂ) * (-Complex.I) := by
    intro t
    congr 1
    rw [← Real.exp_add, Complex.ofReal_exp]
    congr 1
    have hSq : (-(Complex.I * (t : ℂ))) ^ 2 = -((t : ℂ) ^ 2) := by
      rw [neg_sq, mul_pow, Complex.I_sq]; ring
    rw [hSq]
    push_cast
    field_simp
    ring
  unfold rotatedBarrierContribution
  simp_rw [hPt]
  rw [integral_mul_const, integral_complex_ofReal, integral_const_mul, integral_gaussian]
  have hArg : π / (-κ / (2 * ħ)) = 2 * π * ħ / (-κ) := by
    field_simp
  rw [hArg]
  push_cast
  ring

/-- **Leading asymptotic of `Γ = (2/ħ) Im F` in one dimension, under the Gaussian barrier
prescription.** With the reactant well a nondegenerate separated minimum of `f` at `x₀`
(curvature `f₂ > 0`) and the barrier contribution given by the rotated-contour prescription
above in **free parameters** `Sb > f(x₀)` and `κ < 0` (not tied to `f`),
`Γ(ħ) / (√(f₂/|κ|) e^{−(Sb − f(x₀))/ħ}) → 1` as `ħ → 0⁺`.
The well partition integral is evaluated by `laplace_asymptotic`, and `arg Z` by the
small-angle behaviour of `arctan`. -/
theorem imFreeEnergyRate_asymptotic (f f' : ℝ → ℝ) (x₀ f₂ Sb κ : ℝ)
    (hfDeriv : ∀ x, HasDerivAt f (f' x) x) (hf'Deriv : HasDerivAt f' f₂ x₀)
    (hCurv : 0 < f₂)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ |x - x₀| → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (hκ : κ < 0) (hBarrier : f x₀ < Sb) :
    Tendsto (fun ħ => imFreeEnergyRate f Sb κ ħ /
      (Real.sqrt (f₂ / (-κ)) * Real.exp (-(Sb - f x₀) / ħ))) (𝓝[>] 0) (𝓝 1) := by
  -- Laplace asymptotics of the well integral.
  set J : ℝ → ℝ := fun ħ => ∫ x, Real.exp (-(f x - f x₀) / ħ) with hJ
  set L : ℝ → ℝ := fun ħ => J ħ / Real.sqrt (2 * π * ħ / f₂) with hLdef
  have hL : Tendsto L (𝓝[>] 0) (𝓝 1) := by
    have h := laplace_asymptotic f f' (fun _ => 1) x₀ f₂ 1 hfDeriv hf'Deriv hCurv hSep hInt
      continuous_const (fun _ => by simp)
    simpa only [one_mul] using h
  -- The exponential scale `E(ħ) = √(f₂/|κ|) e^{−(Sb − f₀)/ħ} → 0`.
  set E : ℝ → ℝ := fun ħ => Real.sqrt (f₂ / (-κ)) * Real.exp (-(Sb - f x₀) / ħ) with hE
  have hEpos : ∀ ħ, 0 < E ħ := fun ħ =>
    mul_pos (Real.sqrt_pos.2 (div_pos hCurv (neg_pos.2 hκ))) (Real.exp_pos _)
  have hE0 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hInv : Tendsto (fun ħ : ℝ => (Sb - f x₀) * ħ⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.2 hBarrier)
    have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hInv
    have h := hExp.const_mul (Real.sqrt (f₂ / (-κ)))
    rw [mul_zero] at h
    refine h.congr fun ħ => ?_
    simp only [hE, Function.comp, div_eq_mul_inv, neg_mul]
  -- `u = E / (2L) → 0` through positive values.
  set u : ℝ → ℝ := fun ħ => E ħ / (2 * L ħ) with hu
  have hLpos : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 0 < L ħ := hL.eventually (lt_mem_nhds one_pos)
  have hu0 : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := hE0.div (hL.const_mul 2) (by norm_num)
      rw [zero_div] at h
      exact h
    · filter_upwards [hLpos] with ħ hLp
      exact (div_pos (hEpos ħ) (by linarith)).ne'
  have hArctan : Tendsto (fun v : ℝ => Real.arctan v / v) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.1 (Real.hasDerivAt_arctan 0)
    simp only [zero_add, Real.arctan_zero, sub_zero, smul_eq_mul] at h
    norm_num at h
    refine h.congr fun v => ?_
    rw [div_eq_inv_mul]
  have hLim := (hArctan.comp hu0).mul (hL.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at hLim
  refine hLim.congr' ?_
  filter_upwards [hLpos, self_mem_nhdsWithin] with ħ hLp hħ
  have hħ' : (0 : ℝ) < ħ := hħ
  have hsqf : 0 < Real.sqrt (2 * π * ħ / f₂) := Real.sqrt_pos.2 (by positivity)
  have hJpos : 0 < J ħ := by
    have := mul_pos hLp hsqf
    simpa [hLdef, div_mul_cancel₀ _ hsqf.ne'] using this
  -- The well integral factorises: `Z₀ = e^{−f₀/ħ} J`.
  have hZ0 : wellPartition f ħ = Real.exp (-f x₀ / ħ) * J ħ := by
    unfold wellPartition
    rw [hJ, ← integral_const_mul]
    congr 1
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  set c : ℝ := 1 / 2 * Real.sqrt (2 * π * ħ / (-κ)) * Real.exp (-Sb / ħ) with hc
  set Z₀ : ℝ := wellPartition f ħ with hZ0def
  have hZ0pos : 0 < Z₀ := by rw [hZ0]; exact mul_pos (Real.exp_pos _) hJpos
  -- `arg (Z₀ − i c) = −arctan (c / Z₀)`.
  have hArg : Complex.arg ((Z₀ : ℂ) + rotatedBarrierContribution Sb κ ħ) =
      -Real.arctan (c / Z₀) := by
    rw [rotatedBarrierContribution_eq Sb κ ħ hħ', ← hc]
    set z : ℂ := (Z₀ : ℂ) + -Complex.I * (c : ℂ) with hz
    have hre : z.re = Z₀ := by simp [hz]
    have him : z.im = -c := by simp [hz]
    have hBound : |Complex.arg z| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hre]; exact hZ0pos))
    have hTan : Real.tan (Complex.arg z) = -c / Z₀ := by rw [Complex.tan_arg, hre, him]
    rw [← Real.arctan_neg, ← neg_div, ← Real.arctan_eq_of_tan_eq hTan
      ⟨(abs_lt.1 hBound).1, (abs_lt.1 hBound).2⟩]
  -- `c / Z₀ = u`.
  have hcu : c / Z₀ = u ħ := by
    have hSplitSqrt : Real.sqrt (2 * π * ħ / (-κ)) =
        Real.sqrt (f₂ / (-κ)) * Real.sqrt (2 * π * ħ / f₂) := by
      rw [← Real.sqrt_mul (div_pos hCurv (neg_pos.2 hκ)).le]
      congr 1
      field_simp
    have hExpSplit : Real.exp (-Sb / ħ) =
        Real.exp (-(Sb - f x₀) / ħ) * Real.exp (-f x₀ / ħ) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hc, hu, hE, hLdef, hZ0, hSplitSqrt, hExpSplit]
    field_simp
  simp only [imFreeEnergyRate, ← hZ0def, hArg, hcu, Function.comp]
  have huPos : 0 < u ħ := div_pos (hEpos ħ) (by linarith)
  have hEq : Real.sqrt (f₂ / (-κ)) * Real.exp (-(Sb - f x₀) / ħ) = 2 * L ħ * u ħ := by
    have h2L : 2 * L ħ ≠ 0 := by positivity
    simp only [hu]
    rw [mul_div_cancel₀ _ h2L]
  rw [hEq]
  field_simp

end Coelestis.RateTheory
