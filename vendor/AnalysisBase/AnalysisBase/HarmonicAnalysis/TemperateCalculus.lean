import Mathlib.Analysis.Distribution.TemperateGrowth
import AnalysisBase.HarmonicAnalysis.GevreyGaussianSchwartz

/-!
# Temperate-growth calculus: derivatives, translated Gaussians, and the Gaussian shift split

Four small facts about `Function.HasTemperateGrowth` that Mathlib does not carry, collected here
because every one of them is used to show that a *class* of velocity profiles is closed under the
operations a Fourier-multiplier bundle applies to it.

## The four facts

* `Function.HasTemperateGrowth.fderiv` — if `f` has temperate growth then so does `fderiv ℝ f`.
  Mathlib has only the converse (`Function.HasTemperateGrowth.of_fderiv`), which is the direction
  used to *build* temperate functions; this is the direction used to *differentiate* them. Both are
  one line from `iteratedFDeriv_succ_eq_comp_right`; only one was there.
* `Function.HasTemperateGrowth.lineDeriv` — the directional form, `x ↦ fderiv ℝ f x w`, obtained by
  post-composing with the evaluation `ContinuousLinearMap.apply ℝ F w`.
* `GaussianSchwartz.hasTemperateGrowth_gaussian_shift` — `η ↦ exp (-a‖η - b‖²)` has temperate
  growth for every `a ≥ 0` and every centre `b`. This is the one genuinely analytic statement of
  the file, and it is obtained by *composition* rather than by redoing the derivative tower of a
  translated Gaussian: the translation `η ↦ η - b` is itself temperate, and the centred Gaussian
  is temperate because it is a `SchwartzMap` (the `σ = λ = s = 0` case of
  `CylinderFourier.sobolevGevreyGaussianSchwartz`, whose weight is then identically `1`).
* `GaussianSchwartz.gaussian_shift_split` — the algebraic identity

  `exp (-τ‖η - c‖²) = exp (τ‖c‖²) · exp (-(τ/2)‖η - 2c‖²) · exp (-(τ/2)‖η‖²)`,

  valid in any real inner-product space and for every real `τ` (no positivity needed). It is the
  reason the class `{μ · exp(-τ‖·‖²) : μ temperate}` is **closed under translation**, at the price
  of halving the width: the translated Gaussian is a temperate factor times a Gaussian of width
  `τ/2`. Checked independently with `sympy` (residual `0`).

## Regime

`Function.HasTemperateGrowth.fderiv` and `.lineDeriv` hold on arbitrary real normed spaces.
`hasTemperateGrowth_gaussian` and `hasTemperateGrowth_gaussian_shift` are stated on
`EuclideanSpace ℝ (Fin n)`, because that is where the Schwartz-map input they consume lives; the
width hypothesis is `0 ≤ a`, **not** `0 < a`, so the degenerate constant case `a = 0` is included
(that case is what lets a width be relaxed to itself). `gaussian_shift_split` needs only a real
inner-product space and no hypothesis at all.
-/

open scoped SchwartzMap

namespace Function

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The derivative of a temperate function is temperate.**

Mathlib carries only the converse, `Function.HasTemperateGrowth.of_fderiv`
(`Mathlib/Analysis/Distribution/TemperateGrowth.lean`), which builds temperate growth *from* a
bound on `fderiv`; this is the elimination direction. The `n`-th derivative of `fderiv ℝ f` is the
`(n+1)`-st derivative of `f` up to the curry isometry, so the bound is inherited verbatim. -/
theorem HasTemperateGrowth.fderiv {f : E → F} (hf : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (_root_.fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_right le_rfl, fun n => ?_⟩
  obtain ⟨k, C, h⟩ := hf.2 (n + 1)
  exact ⟨k, C, fun x => by simpa [iteratedFDeriv_succ_eq_comp_right] using h x⟩

/-- **The directional derivative of a temperate function is temperate**, in every fixed
direction `w`. -/
theorem HasTemperateGrowth.lineDeriv {f : E → F} (hf : Function.HasTemperateGrowth f) (w : E) :
    Function.HasTemperateGrowth (fun x => _root_.fderiv ℝ f x w) :=
  (ContinuousLinearMap.hasTemperateGrowth (ContinuousLinearMap.apply ℝ F w)).comp hf.fderiv

/-- A real temperate function stays temperate after `ℝ → ℂ`. -/
theorem HasTemperateGrowth.ofReal {g : E → ℝ} (hg : Function.HasTemperateGrowth g) :
    Function.HasTemperateGrowth (fun x => ((g x : ℝ) : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp hg

/-- Translation by a fixed vector is temperate. -/
theorem hasTemperateGrowth_sub_const (b : E) :
    Function.HasTemperateGrowth (fun x : E => x - b) :=
  Function.HasTemperateGrowth.sub Function.HasTemperateGrowth.id'
    (Function.HasTemperateGrowth.const b)

end Function

namespace GaussianSchwartz

open CylinderFourier

variable {n : ℕ}

/-- **The centred Gaussian `η ↦ exp (-a‖η‖²)` has temperate growth**, for every `a ≥ 0`.

The degenerate case `a = 0` (the constant `1`) is included on purpose: it is what makes
`GaussProfile.mono` total, i.e. what lets a profile of width `τ` be reread at any width `τ' ≤ τ`
including `τ' = τ`. For `a > 0` this is the `σ = λ = s = 0` instance of Stage A's
`CylinderFourier.sobolevGevreyGaussianSchwartz`, whose weight `⟨k, η⟩^0 · exp(0)` is identically
`1`. -/
theorem hasTemperateGrowth_gaussian (a : ℝ) (ha : 0 ≤ a) :
    Function.HasTemperateGrowth
      (fun η : EuclideanSpace ℝ (Fin n) => Real.exp (-a * ‖η‖ ^ 2)) := by
  rcases ha.lt_or_eq with ha' | ha'
  · have h := hasTemperateGrowth_sobolevGevreyWeight_mul_gaussian (d := 0) (n := n)
      0 0 0 a le_rfl (by norm_num) ha' 0
    have heq : (fun η : EuclideanSpace ℝ (Fin n) =>
        sobolevGevreyWeight (d := 0) 0 0 0 0 η * Real.exp (-a * ‖η‖ ^ 2))
        = fun η : EuclideanSpace ℝ (Fin n) => Real.exp (-a * ‖η‖ ^ 2) := by
      funext η
      rw [sobolevGevreyWeight]
      simp
    rwa [heq] at h
  · subst ha'
    simp only [neg_zero, zero_mul, Real.exp_zero]
    exact Function.HasTemperateGrowth.const (E := EuclideanSpace ℝ (Fin n)) (1 : ℝ)

/-- **The translated Gaussian `η ↦ exp (-a‖η - b‖²)` has temperate growth**, for every `a ≥ 0` and
every centre `b`.

Proved by composition — `hasTemperateGrowth_gaussian` after the temperate translation
`η ↦ η - b` — rather than by transporting the derivative tower along the translation. -/
theorem hasTemperateGrowth_gaussian_shift (a : ℝ) (ha : 0 ≤ a)
    (b : EuclideanSpace ℝ (Fin n)) :
    Function.HasTemperateGrowth
      (fun η : EuclideanSpace ℝ (Fin n) => Real.exp (-a * ‖η - b‖ ^ 2)) :=
  (hasTemperateGrowth_gaussian (n := n) a ha).comp (Function.hasTemperateGrowth_sub_const b)

/-- **The Gaussian translation split.**

`exp (-τ‖η - c‖²) = exp (τ‖c‖²) · exp (-(τ/2)‖η - 2c‖²) · exp (-(τ/2)‖η‖²)`.

Reading right to left: a Gaussian of width `τ` translated by `c` is (a constant times a translated
Gaussian of width `τ/2`) times a *centred* Gaussian of width `τ/2`. The bracketed first two factors
have temperate growth by `hasTemperateGrowth_gaussian_shift`, so the class
`{μ · exp(-τ‖·‖²) : μ temperate}` is closed under translation with `τ ↦ τ/2` — which is exactly
what makes a transport chirp affordable on the Fourier side.

Holds for every real `τ` and in every real inner-product space; no positivity is used. -/
theorem gaussian_shift_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (τ : ℝ) (c η : H) :
    Real.exp (-τ * ‖η - c‖ ^ 2)
      = Real.exp (τ * ‖c‖ ^ 2) * Real.exp (-(τ / 2) * ‖η - (2 : ℝ) • c‖ ^ 2)
          * Real.exp (-(τ / 2) * ‖η‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [@norm_sub_sq_real, @norm_sub_sq_real, real_inner_smul_right, norm_smul]
  simp only [Real.norm_ofNat, mul_pow]
  ring

end GaussianSchwartz
