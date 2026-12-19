import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.CoeffSq
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hölder interpolation between two mixed weights

One lemma: if a third mixed weight `W_θ` is the geometric interpolant of `W₀` and `W₁` at
`θ ∈ [0,1]` — meaning `W_θ² = (W₀²)^{1−θ}(W₁²)^θ` pointwise — then the weighted coefficient
square functional interpolates,

    𝓜(W_θ a) ≤ 𝓜(W₀ a)^{1−θ} · 𝓜(W₁ a)^θ .

This is Hölder's inequality on `coeffMeasure d n` at the conjugate pair `((1−θ)⁻¹, θ⁻¹)`,
applied to the splitting

    W_θ(k,η)²|a(k,η)|² = (W₀(k,η)²|a(k,η)|²)^{1−θ} · (W₁(k,η)²|a(k,η)|²)^θ .

## Why it lives here and not in a paper layer

Nothing in the statement mentions a Sobolev order, a Gevrey radius, a transport symbol or a
kinetic equation: it is a fact about *two arbitrary weights* on the cylinder coefficient space,
the exact analogue of `weightedCoeffSq_mono_weight` one rung up. Consumers pick `W₀`, `W₁` and
`θ` themselves; a low-order Sobolev weight against a Gevrey weight is only the first of them.

## `ℝ≥0∞` throughout, and the two endpoints

`weightedCoeffSq` is `ℝ≥0∞`-valued and total, so the statement needs **no** finiteness
hypothesis: at `𝓜(W₁ a) = ⊤` and `θ > 0` the right-hand side is `⊤` and the bound is vacuous,
which is the honest reading. The endpoints `θ = 0` and `θ = 1` are **not** instances of Hölder
(the conjugate exponent degenerates); they are closed directly from the pointwise bound, which
is why that bound is isolated as `ofReal_sq_le_interp` below.

`W_θ` itself is not assumed measurable and not assumed nonnegative: the functional reads a weight
only through `ENNReal.ofReal (·)²`, which is dominated by `ENNReal.ofReal ((·)²)` for every real.
-/

namespace CylinderFourier

open MeasureTheory ENNReal

variable {d n : ℕ}

/-- The pointwise half of `weightedCoeffSq_interp`, in `ℝ≥0∞`.

`ENNReal.ofReal` of a possibly-negative weight is dominated by `ENNReal.ofReal` of its square's
square root, so no sign hypothesis on `Wθ` is needed; `W₀` and `W₁` are assumed nonnegative
because their squares must be split as `rpow`s. -/
theorem ofReal_sq_le_interp {W₀ W₁ Wθ : MixedWeight d n} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hW₀nn : ∀ k η, 0 ≤ W₀ k η) (hW₁nn : ∀ k η, 0 ≤ W₁ k η)
    (hw : ∀ k η, Wθ k η ^ 2 = (W₀ k η ^ 2) ^ (1 - θ) * (W₁ k η ^ 2) ^ θ)
    (a : CoeffIndex d n → ℂ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (Wθ k η) ^ 2 * ‖a (k, η)‖ₑ ^ 2
      ≤ (ENNReal.ofReal (W₀ k η) ^ 2 * ‖a (k, η)‖ₑ ^ 2) ^ (1 - θ)
          * (ENNReal.ofReal (W₁ k η) ^ 2 * ‖a (k, η)‖ₑ ^ 2) ^ θ := by
  have h1θ : (0 : ℝ) ≤ 1 - θ := by linarith
  have habs : ENNReal.ofReal (Wθ k η) ^ 2 ≤ ENNReal.ofReal (Wθ k η ^ 2) := by
    have h1 : ENNReal.ofReal (Wθ k η) ≤ ENNReal.ofReal |Wθ k η| :=
      ENNReal.ofReal_le_ofReal (le_abs_self _)
    calc ENNReal.ofReal (Wθ k η) ^ 2 ≤ ENNReal.ofReal |Wθ k η| ^ 2 := by gcongr
      _ = ENNReal.ofReal (|Wθ k η| ^ 2) := (ENNReal.ofReal_pow (abs_nonneg _) 2).symm
      _ = ENNReal.ofReal (Wθ k η ^ 2) := by rw [sq_abs]
  -- split the weight square
  have hsplit : ENNReal.ofReal (Wθ k η ^ 2)
      = (ENNReal.ofReal (W₀ k η) ^ 2) ^ (1 - θ) * (ENNReal.ofReal (W₁ k η) ^ 2) ^ θ := by
    rw [hw k η,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ← ENNReal.ofReal_rpow_of_nonneg (x := W₀ k η ^ 2) (by positivity) h1θ,
      ← ENNReal.ofReal_rpow_of_nonneg (x := W₁ k η ^ 2) (by positivity) hθ0,
      ENNReal.ofReal_pow (hW₀nn k η), ENNReal.ofReal_pow (hW₁nn k η)]
  -- split the coefficient square
  have hsplitA : ‖a (k, η)‖ₑ ^ 2
      = (‖a (k, η)‖ₑ ^ 2) ^ (1 - θ) * (‖a (k, η)‖ₑ ^ 2) ^ θ := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ h1θ hθ0]
    norm_num
  calc ENNReal.ofReal (Wθ k η) ^ 2 * ‖a (k, η)‖ₑ ^ 2
      ≤ ENNReal.ofReal (Wθ k η ^ 2) * ‖a (k, η)‖ₑ ^ 2 := by gcongr
    _ = ((ENNReal.ofReal (W₀ k η) ^ 2) ^ (1 - θ) * (ENNReal.ofReal (W₁ k η) ^ 2) ^ θ)
          * ((‖a (k, η)‖ₑ ^ 2) ^ (1 - θ) * (‖a (k, η)‖ₑ ^ 2) ^ θ) := by
        rw [hsplit, ← hsplitA]
    _ = (ENNReal.ofReal (W₀ k η) ^ 2 * ‖a (k, η)‖ₑ ^ 2) ^ (1 - θ)
          * (ENNReal.ofReal (W₁ k η) ^ 2 * ‖a (k, η)‖ₑ ^ 2) ^ θ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ hθ0]
        ring

/-- **Hölder interpolation of the weighted coefficient square functional.**

If `W_θ² = (W₀²)^{1−θ}(W₁²)^θ` pointwise with `θ ∈ [0,1]`, then

    𝓜(W_θ a) ≤ 𝓜(W₀ a)^{1−θ} · 𝓜(W₁ a)^θ .

The constant is `1`. -/
theorem weightedCoeffSq_interp {W₀ W₁ Wθ : MixedWeight d n} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hW₀ : ∀ k, Measurable (W₀ k)) (hW₁ : ∀ k, Measurable (W₁ k))
    (hW₀nn : ∀ k η, 0 ≤ W₀ k η) (hW₁nn : ∀ k η, 0 ≤ W₁ k η)
    (hw : ∀ k η, Wθ k η ^ 2 = (W₀ k η ^ 2) ^ (1 - θ) * (W₁ k η ^ 2) ^ θ)
    {a : CoeffIndex d n → ℂ} (ha : AEStronglyMeasurable a (coeffMeasure d n)) :
    weightedCoeffSq Wθ a
      ≤ weightedCoeffSq W₀ a ^ (1 - θ) * weightedCoeffSq W₁ a ^ θ := by
  have h1θ : (0 : ℝ) ≤ 1 - θ := by linarith
  set F : CoeffIndex d n → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (W₀ p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2 with hF
  set G : CoeffIndex d n → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (W₁ p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2 with hG
  have hFm : AEMeasurable F (coeffMeasure d n) :=
    ((((measurable_weight_uncurry hW₀).ennreal_ofReal).pow_const 2).aemeasurable).mul
      (ha.enorm.pow_const 2)
  have hGm : AEMeasurable G (coeffMeasure d n) :=
    ((((measurable_weight_uncurry hW₁).ennreal_ofReal).pow_const 2).aemeasurable).mul
      (ha.enorm.pow_const 2)
  have hFint : ∫⁻ p, F p ∂(coeffMeasure d n) = weightedCoeffSq W₀ a :=
    (weightedCoeffSq_eq_lintegral hW₀ ha).symm
  have hGint : ∫⁻ p, G p ∂(coeffMeasure d n) = weightedCoeffSq W₁ a :=
    (weightedCoeffSq_eq_lintegral hW₁ ha).symm
  -- the pointwise bound, transported to the product measure
  have hpt : ∀ p : CoeffIndex d n,
      ENNReal.ofReal (Wθ p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2 ≤ F p ^ (1 - θ) * G p ^ θ := by
    rintro ⟨k, η⟩
    exact ofReal_sq_le_interp hθ0 hθ1 hW₀nn hW₁nn hw a k η
  have hmono : weightedCoeffSq Wθ a
      ≤ ∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n),
          F (k, η) ^ (1 - θ) * G (k, η) ^ θ := by
    refine ENNReal.tsum_le_tsum fun k => lintegral_mono fun η => hpt (k, η)
  have hprod : ∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n),
      F (k, η) ^ (1 - θ) * G (k, η) ^ θ
      = ∫⁻ p, F p ^ (1 - θ) * G p ^ θ ∂(coeffMeasure d n) :=
    (lintegral_coeffMeasure_eq_tsum_lintegral
      ((hFm.pow_const _).mul (hGm.pow_const _))).symm
  rw [hprod] at hmono
  refine hmono.trans ?_
  rcases eq_or_lt_of_le hθ0 with hθeq | hθpos
  · -- `θ = 0`: no Hölder, the pointwise bound already gives the whole statement
    subst_vars
    simp only [sub_zero, ENNReal.rpow_zero, ENNReal.rpow_one, mul_one] at *
    rw [hFint]
  rcases eq_or_lt_of_le hθ1 with hθeq | hθlt
  · -- `θ = 1`
    subst_vars
    simp only [sub_self, ENNReal.rpow_zero, ENNReal.rpow_one, one_mul] at *
    rw [hGint]
  -- the generic case `0 < θ < 1`: Hölder at the conjugate pair `((1−θ)⁻¹, θ⁻¹)`
  have hconj : Real.HolderConjugate (1 - θ)⁻¹ θ⁻¹ :=
    Real.HolderConjugate.one_sub_inv_inv hθpos hθlt
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (coeffMeasure d n) hconj
    (f := fun p => F p ^ (1 - θ)) (g := fun p => G p ^ θ)
    (hFm.pow_const _) (hGm.pow_const _)
  have hfp : ∀ p : CoeffIndex d n, (F p ^ (1 - θ)) ^ (1 - θ)⁻¹ = F p := by
    intro p
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (by linarith), ENNReal.rpow_one]
  have hgq : ∀ p : CoeffIndex d n, (G p ^ θ) ^ θ⁻¹ = G p := by
    intro p
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (ne_of_gt hθpos), ENNReal.rpow_one]
  simp only [Pi.mul_apply, hfp, hgq, one_div, inv_inv] at hholder
  rw [hFint, hGint] at hholder
  exact hholder

/-- **Hölder interpolation, stated at the weights rather than at their squares.**

The form consumers actually meet: `W_θ = W₀^{1−θ}W₁^θ` pointwise, with `W₀`, `W₁` nonnegative.
Squaring the hypothesis is `(x^a)² = (x²)^a`, so this is `weightedCoeffSq_interp` verbatim. -/
theorem weightedCoeffSq_interp_of_mul {W₀ W₁ Wθ : MixedWeight d n} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hW₀ : ∀ k, Measurable (W₀ k)) (hW₁ : ∀ k, Measurable (W₁ k))
    (hW₀nn : ∀ k η, 0 ≤ W₀ k η) (hW₁nn : ∀ k η, 0 ≤ W₁ k η)
    (hw : ∀ k η, Wθ k η = W₀ k η ^ (1 - θ) * W₁ k η ^ θ)
    {a : CoeffIndex d n → ℂ} (ha : AEStronglyMeasurable a (coeffMeasure d n)) :
    weightedCoeffSq Wθ a
      ≤ weightedCoeffSq W₀ a ^ (1 - θ) * weightedCoeffSq W₁ a ^ θ := by
  refine weightedCoeffSq_interp hθ0 hθ1 hW₀ hW₁ hW₀nn hW₁nn (fun k η => ?_) ha
  rw [hw k η, mul_pow, ← Real.rpow_natCast (W₀ k η ^ (1 - θ)) 2,
    ← Real.rpow_natCast (W₁ k η ^ θ) 2, ← Real.rpow_mul (hW₀nn k η),
    ← Real.rpow_mul (hW₁nn k η), ← Real.rpow_natCast (W₀ k η) 2,
    ← Real.rpow_natCast (W₁ k η) 2, ← Real.rpow_mul (hW₀nn k η),
    ← Real.rpow_mul (hW₁nn k η)]
  ring_nf

end CylinderFourier
