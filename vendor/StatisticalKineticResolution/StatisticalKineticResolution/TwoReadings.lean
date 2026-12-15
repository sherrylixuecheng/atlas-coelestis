import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TwoReadings
open MeasureTheory Set
noncomputable section

/-- Compactified survival laws. A constructed law with positive nodes is physical. -/
def Fits (μ : Measure ℝ) (x e₁ e₂ : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) ∧
  |(∫ t, t ∂μ)-x| ≤ e₁ ∧ |(∫ t, t^2 ∂μ)-x^2| ≤ e₂

/-- A global certificate on every compatible probability, evaluated on the two
active raw bands. Neither a fitted atom count nor a quadrature is assumed. -/
theorem contactBound {μ : Measure ℝ} {x e₁ e₂ z y : ℝ}
    (hμ : Fits μ x e₁ e₂) (hy : 0 ≤ y) :
    μ.real {z} * (z-y)^2 ≤ x^2+e₂ - 2*y*(x-e₁)+y^2 := by
  obtain ⟨hprob, hs, h₁, h₂⟩ := hμ
  letI := hprob
  have hi : Integrable (fun t : ℝ => t) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) continuous_id.aestronglyMeasurable
    filter_upwards [hs] with t ht
    simpa [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2
  have hj : Integrable (fun t : ℝ => t^2) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (continuous_id.pow 2).aestronglyMeasurable
    filter_upwards [hs] with t ht
    change ‖t^2‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
    exact pow_le_one₀ ht.1 ht.2
  have hlin := hi.const_mul (2*y)
  have up := integral_mono
    ((integrable_const ((z-y)^2)).indicator (measurableSet_singleton z))
    ((hj.sub hlin).add (integrable_const (y^2)))
    (fun t => by
      by_cases h : t=z
      · subst t; simp; ring_nf; rfl
      · simp [h,Set.indicator_of_notMem]; nlinarith [sq_nonneg (t-y)])
  rw [integral_indicator_const _ (measurableSet_singleton z)] at up
  change μ.real {z} • (z-y)^2 ≤ ∫ t, (t^2-(2*y)*t)+y^2 ∂μ at up
  have hdiff : Integrable (fun t : ℝ => t^2-(2*y)*t) μ := hj.sub hlin
  rw [integral_add hdiff (integrable_const _),
      integral_sub hj hlin, integral_const_mul, integral_const] at up
  simp [smul_eq_mul, measureReal_def] at up
  rw [← measureReal_def] at up
  have hb := (abs_le.mp h₁).1
  have hc := (abs_le.mp h₂).2
  nlinarith only [up, hc, mul_nonneg (show 0≤2*y by linarith) (show 0≤(∫ t, t ∂μ)-(x-e₁) by linarith)]




end
end TwoReadings
