import Coelestis.SolidElectronic.WannierHermitianTwoBandLocalization

/-! BS-10 · The constant Hamiltonian with distinct energies 1 and −1. -/

set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators

namespace CoelestisTest.SolidElectronic
open Coelestis.SolidElectronic

example :
    ∃ g : ℂ → Fin 2 → ℂ, (∀ x : ℝ, (∑ i, ‖g x i‖ ^ 2) = 1 ∧
      twoBandCentered 1 0 0 *ᵥ g x = (-(1 : ℂ)) • g x) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∃ M : ℝ, ∀ n : ℤ,
      ‖wannierStripCoeff (fun z => g z i) n‖ ≤ M * Real.exp (-δ * |(n : ℝ)|) := by
  obtain ⟨g, _, hg, δ, hδ, hdecay⟩ :=
    wannier_hermitian_two_band_exponential (fun _ => 1) (fun _ => 0)
      (differentiable_const 1) (differentiable_const 0) (fun _ => rfl) (fun _ => rfl)
      (by simp) (by simp)
  refine ⟨g, ?_, δ, hδ, hdecay⟩
  intro x
  have hs : Complex.sqrt 1 = 1 := by simp [Complex.sqrt]
  simpa [wannierHermitianReflection, hs] using hg x

private theorem expNegI_periodic :
    Function.Periodic (fun z : ℂ => Complex.exp (-Complex.I * z)) (2 * Real.pi : ℂ) := by
  intro z
  simp only
  rw [mul_add, Complex.exp_add]
  have h : -Complex.I * (2 * (Real.pi : ℂ)) = -(2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

/-- The dispersing Hermitian model `a ≡ 1`, `b(z) = e^{−iz}` has a global normalized lower-band
gauge with exponentially decaying Wannier coefficients. -/
example := wannier_hermitian_two_band_exponential (fun _ => 1)
  (fun z => Complex.exp (-Complex.I * z))
  (differentiable_const _) (Complex.differentiable_exp.comp (differentiable_id.const_mul _))
  (fun _ => rfl) expNegI_periodic (fun _ => by simp) (fun _ => Or.inl one_ne_zero)

end CoelestisTest.SolidElectronic
