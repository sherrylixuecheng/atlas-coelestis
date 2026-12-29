import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# EA-22 · Fixed-load uniqueness from positive normal work

For two unilateral solutions for the same undeformed profile, the gap difference equals the
normal displacement difference minus the scalar approach difference. Equal total loads cancel
the approach term when the pressures are subtracted and tested against that difference.
Nonnegative cross pressure-gap products and complementarity imply that the incremental normal
work is at most zero. If the supplied displacement law has strictly positive incremental work
for different pressures, the two pressures agree almost everywhere.

This is the comparison step for a load-controlled half-space problem. The strict positivity
premise has to be established separately for the physical Boussinesq kernel on the chosen class
of admissible pressures.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Filter

namespace Coelestis.Elasticity

/-- Pressure uniqueness for unilateral contact with a strictly positive incremental work law. -/
theorem contact_pressure_ae_eq_of_positive_work {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p₁ p₂ u₁ u₂ g₁ g₂ : X → ℝ} {δ₁ δ₂ : ℝ}
    (hLoad₁ : Integrable p₁ μ) (hLoad₂ : Integrable p₂ μ)
    (hSameLoad : ∫ x, p₁ x ∂μ = ∫ x, p₂ x ∂μ)
    (hWork : Integrable (fun x => (p₁ x - p₂ x) * (u₁ x - u₂ x)) μ)
    (hContact : ∀ᵐ x ∂μ,
      0 ≤ p₁ x ∧ 0 ≤ p₂ x ∧ 0 ≤ g₁ x ∧ 0 ≤ g₂ x ∧
      p₁ x * g₁ x = 0 ∧ p₂ x * g₂ x = 0 ∧
      g₁ x - g₂ x = u₁ x - u₂ x - (δ₁ - δ₂))
    (hPositive : ¬ (p₁ =ᵐ[μ] p₂) →
      0 < ∫ x, (p₁ x - p₂ x) * (u₁ x - u₂ x) ∂μ) :
    p₁ =ᵐ[μ] p₂ := by
  by_contra hDifferent
  have hCompare : ∀ᵐ x ∂μ,
      (p₁ x - p₂ x) * (u₁ x - u₂ x) ≤ (δ₁ - δ₂) * (p₁ x - p₂ x) := by
    filter_upwards [hContact] with x hx
    rcases hx with ⟨hp₁, hp₂, hg₁, hg₂, hOwn₁, hOwn₂, hGap⟩
    have hCross₁ := mul_nonneg hp₁ hg₂
    have hCross₂ := mul_nonneg hp₂ hg₁
    have hIdentity :
        (p₁ x - p₂ x) * (u₁ x - u₂ x) =
          (δ₁ - δ₂) * (p₁ x - p₂ x) - (p₁ x * g₂ x + p₂ x * g₁ x) := by
      linear_combination -(p₁ x - p₂ x) * hGap + hOwn₁ + hOwn₂
    rw [hIdentity]
    linarith only [hCross₁, hCross₂]
  have hApproachTerm : Integrable (fun x => (δ₁ - δ₂) * (p₁ x - p₂ x)) μ :=
    (hLoad₁.sub hLoad₂).const_mul _
  have hWorkNonpos := integral_mono_ae hWork hApproachTerm hCompare
  rw [integral_const_mul, integral_sub hLoad₁ hLoad₂, hSameLoad, sub_self, mul_zero]
    at hWorkNonpos
  exact (not_lt_of_ge hWorkNonpos) (hPositive hDifferent)

end Coelestis.Elasticity
