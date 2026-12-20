import Mathlib

/-!
# FL-20 · Vertical projection onto the free-free sine modes

A twice differentiable Dirichlet profile has its second derivative
project to −(nπ)² times its sine coefficient. The boundary term
vanishes at both plates by differentiating the Wronskian.
The result lets one project a general stationary separated Boussinesq
profile, including the profile of its vertical Helmholtz operator
when the free-free conditions hold. Completeness and the horizontal
Fourier reduction are separate.
-/

set_option autoImplicit false
open MeasureTheory Set intervalIntegral

namespace Coelestis.ContinuumMechanics

noncomputable def rayleighSineCoefficient (n : ℕ) (u : ℝ → ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, u z * Real.sin (n * Real.pi * z)

theorem rayleigh_sine_project_second_derivative (n : ℕ) (u u' u'' : ℝ → ℝ)
    (hU : ∀ z, HasDerivAt u (u' z) z) (hU' : ∀ z, HasDerivAt u' (u'' z) z)
    (hU'' : Continuous u'') (h₀ : u 0 = 0) (h₁ : u 1 = 0) :
    rayleighSineCoefficient n u'' = -(n * Real.pi) ^ 2 * rayleighSineCoefficient n u := by
  let k : ℝ := n * Real.pi
  let W (z : ℝ) := u' z * Real.sin (k * z) - u z * (k * Real.cos (k * z))
  let F (z : ℝ) := u'' z * Real.sin (k * z) - (-k ^ 2) * (u z * Real.sin (k * z))
  have hW (z : ℝ) : HasDerivAt W (F z) z := by
    have hk : HasDerivAt (fun y : ℝ => k * y) k z := by
      simpa using (hasDerivAt_id z).const_mul k
    have hsin : HasDerivAt (fun y => Real.sin (k * y)) (k * Real.cos (k * z)) z := by
      simpa [mul_comm] using hk.sin
    have hcos : HasDerivAt (fun y => k * Real.cos (k * y))
        ((-k ^ 2) * Real.sin (k * z)) z := by
      apply (hk.cos.const_mul k).congr_deriv
      ring
    apply (((hU' z).mul hsin).sub ((hU z).mul hcos)).congr_deriv
    unfold F
    ring
  have hucont : Continuous u := continuous_iff_continuousAt.2 (fun z => (hU z).continuousAt)
  have hF : Continuous F := by unfold F; fun_prop
  have hFTC := integral_eq_sub_of_hasDerivAt (fun z _ => hW z) (hF.intervalIntegrable 0 1)
  have hW₀ : W 0 = 0 := by simp [W, h₀]
  have hW₁ : W 1 = 0 := by
    simp [W, k, h₁, Real.sin_nat_mul_pi]
  have hI : IntervalIntegrable (fun z => u z * Real.sin (k * z)) volume 0 1 :=
    (by fun_prop : Continuous (fun z => u z * Real.sin (k * z))).intervalIntegrable _ _
  have hI' : IntervalIntegrable (fun z => u'' z * Real.sin (k * z)) volume 0 1 :=
    (by fun_prop : Continuous (fun z => u'' z * Real.sin (k * z))).intervalIntegrable _ _
  simp only [F, hW₀, hW₁, sub_self, intervalIntegral.integral_sub hI' (hI.const_mul _),
    intervalIntegral.integral_const_mul] at hFTC
  exact sub_eq_zero.mp hFTC

end Coelestis.ContinuumMechanics
