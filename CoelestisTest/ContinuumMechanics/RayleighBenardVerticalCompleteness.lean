import Coelestis.ContinuumMechanics.RayleighBenardVerticalCompleteness

/-! The identically zero profile satisfies the completeness hypotheses. -/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Set Coelestis.ContinuumMechanics

example (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : (fun _ : ℝ => (0 : ℝ)) x = 0 :=
  rayleigh_sine_complete (fun _ => 0) continuous_const rfl rfl
    (fun _ => by simp [rayleighSineCoefficient]) x hx

example (u : ℝ → ℝ) (hu : Continuous u) (h₀ : u 0 = 0) (h₁ : u 1 = 0)
    (hne : u (1 / 2) ≠ 0) : ∃ n : ℕ, rayleighSineCoefficient n u ≠ 0 := by
  by_contra! h
  exact hne (rayleigh_sine_complete u hu h₀ h₁ h _ (by constructor <;> norm_num))

end CoelestisTest.ContinuumMechanics

namespace RBTest
open Coelestis.ContinuumMechanics

-- Rayleigh: the first vertical mode sin(πz) has a nonzero sine coefficient.
example : ∃ n : ℕ, rayleighSineCoefficient n (fun z => Real.sin (Real.pi * z)) ≠ 0 := by
  by_contra! h
  have h0 := rayleigh_sine_complete (fun z => Real.sin (Real.pi * z)) (by fun_prop)
    (by simp) (by simp) h (1 / 2) (by constructor <;> norm_num)
  simp at h0
  rw [show Real.pi * 2⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two] at h0
  exact one_ne_zero h0

end RBTest
