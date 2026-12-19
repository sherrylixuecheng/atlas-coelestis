import Coelestis.AMOPhysics.SisyphusCoolingBalance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# AM-24 · Continuous phase averaging in reduced Sisyphus cooling

The continuous wavelength averages of the reduced local friction and
retained force-fluctuation diffusion equal the four-phase averages. This
follows from the exact second and fourth sine moments. Consequently the
balance and threshold of the reduced model persist under continuous
averaging. The optical Bloch reduction, recoil, and full diffusion remain
outside the reduced model.
-/

set_option autoImplicit false
namespace Coelestis.AMOPhysics
open MeasureTheory

/-- Exact averages over a period of the squared sine. -/
theorem sisyphus_continuous_phase_moments :
    (∫ x in (0 : ℝ)..Real.pi, (Real.sin x) ^ 2) = Real.pi / 2 ∧
    (∫ x in (0 : ℝ)..Real.pi, (Real.sin x) ^ 4) = 3 * Real.pi / 8 := by
  have h₂ : (∫ x in (0 : ℝ)..Real.pi, (Real.sin x) ^ 2) = Real.pi / 2 := by
    simp [integral_sin_sq]
  refine ⟨h₂, ?_⟩
  rw [show (4 : ℕ) = 2 + 2 by decide, integral_sin_pow 2, h₂]
  norm_num [Real.sin_pi] <;> ring

/-- The averaged reduced local coefficients coincide with the finite
four-phase coefficients. -/
theorem sisyphus_continuous_phase_coefficients (ℏ k d Γ s : ℝ)
    (hΓ : 0 < Γ) (hs : 0 < s) :
    ((∫ x in (0 : ℝ)..Real.pi,
      ((4 / 3) * ℏ * k ^ 2 * d * s * sisyphusPumpingTime Γ s) * (Real.sin x) ^ 2) /
      Real.pi = sisyphusFriction ℏ k d Γ s) ∧
    ((∫ x in (0 : ℝ)..Real.pi,
      (2 * ℏ ^ 2 * k ^ 2 * d ^ 2 / Γ * s) * (Real.sin x) ^ 4) /
      Real.pi = sisyphusDiffusion ℏ k d Γ s) := by
  obtain ⟨h₂, h₄⟩ := sisyphus_continuous_phase_moments
  obtain ⟨hF, hD⟩ := sisyphus_friction_diffusion ℏ k d Γ s hΓ hs
  constructor
  · rw [intervalIntegral.integral_const_mul, h₂, hF, sisyphusPumpingTime]
    field_simp [Real.pi_ne_zero, hΓ.ne', hs.ne']
    <;> ring
  · rw [intervalIntegral.integral_const_mul, h₄, hD]
    field_simp [Real.pi_ne_zero, hΓ.ne']
    <;> ring

end Coelestis.AMOPhysics
