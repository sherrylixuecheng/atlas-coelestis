import Mathlib

/-!
# Near–far bound for the Vlasov–Poisson field (PL-15)

For an integrable Coulomb field integrand, split the kernel norm over an
interior neighborhood and its complement. A local density bound multiplies
the near-kernel integral, while the far-kernel bound multiplies total mass.
For the three-dimensional inverse-square kernel the model inputs have the
forms C R and R⁻². The result derives the field estimate from these kernel
bounds. It does not control the density from the evolving phase-space
distribution or construct a classical solution.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory

/-- A near–far split bounds the Coulomb field in terms of density and total mass. -/
theorem vlasovPoisson_field_near_far {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (S : Set X) (hS : MeasurableSet S)
    (K : X → E) (ρ : X → ℝ) (C R ρmax : ℝ)
    (hR : 0 < R) (hMax : 0 ≤ ρmax) (hρ : ∀ x, 0 ≤ ρ x)
    (hNear : ∀ x ∈ S, ρ x ≤ ρmax)
    (hFar : ∀ x ∈ Sᶜ, ‖K x‖ ≤ (R ^ 2)⁻¹)
    (hMass : Integrable ρ μ) (hNearInt : IntegrableOn (fun x => ‖K x‖) S μ)
    (hKernel : (∫ x in S, ‖K x‖ ∂μ) ≤ C * R)
    (hField : Integrable (fun x => ρ x • K x) μ) :
    ‖∫ x, ρ x • K x ∂μ‖ ≤ ρmax * C * R + (∫ x, ρ x ∂μ) / R ^ 2 := by
  let f : X → ℝ := fun x => ‖ρ x • K x‖
  have hf : Integrable f μ := hField.norm
  have hN : (∫ x in S, f x ∂μ) ≤ ρmax * C * R := by
    calc
      _ ≤ ∫ x in S, ρmax * ‖K x‖ ∂μ := by
        apply setIntegral_mono_on hf.integrableOn (hNearInt.const_mul ρmax) hS
        intro x hx
        rw [show f x = ρ x * ‖K x‖ by simp [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ x)]]
        exact mul_le_mul_of_nonneg_right (hNear x hx) (norm_nonneg _)
      _ = ρmax * (∫ x in S, ‖K x‖ ∂μ) := integral_const_mul _ _
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hKernel hMax
  have hF : (∫ x in Sᶜ, f x ∂μ) ≤ (∫ x, ρ x ∂μ) / R ^ 2 := by
    calc
      _ ≤ ∫ x in Sᶜ, ρ x * (R ^ 2)⁻¹ ∂μ := by
        apply setIntegral_mono_on hf.integrableOn
          ((hMass.mul_const ((R ^ 2)⁻¹)).integrableOn) hS.compl
        intro x hx
        rw [show f x = ρ x * ‖K x‖ by simp [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ x)]]
        exact mul_le_mul_of_nonneg_left (hFar x hx) (hρ x)
      _ = (∫ x in Sᶜ, ρ x ∂μ) * (R ^ 2)⁻¹ := integral_mul_const _ _
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (setIntegral_le_integral hMass (Filter.Eventually.of_forall hρ))
          (inv_pos.mpr (pow_pos hR 2)).le
  calc
    _ ≤ ∫ x, f x ∂μ := norm_integral_le_integral_norm _
    _ = (∫ x in S, f x ∂μ) + (∫ x in Sᶜ, f x ∂μ) := (integral_add_compl hS hf).symm
    _ ≤ _ := add_le_add hN hF

theorem vlasovPoisson_field_zero_kernel
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure X) (ρ : X → ℝ) (K : X → E)
    (hρ : ∀ x, 0 ≤ ρ x) (hK : ∀ x, K x = 0)
    (hField : Integrable (fun x => ρ x • K x) μ) :
    ‖∫ x, ρ x • K x ∂μ‖ = 0 := by
  simp [hK]

end Coelestis.Plasma
