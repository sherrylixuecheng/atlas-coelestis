import Coelestis.AMOPhysics.WeisskopfWignerPositiveFrequency

set_option autoImplicit false

open Coelestis.AMOPhysics Set

/-- A cutoff one width below resonance leaves exactly three quarters of the mass. -/
example : weisskopfWignerPositiveFrequencyKernel 1 1 0 = (3 / 4 : ℂ) := by
  rw [weisskopfWigner_positive_frequency_zero 1 1 (by norm_num)]
  rw [div_self (by norm_num : (1 : ℝ) ≠ 0), Real.arctan_one]
  have h : (1 : ℝ) * (1 / 2 + Real.pi / 4 / Real.pi) = 3 / 4 := by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [h]
  norm_num

/-- The finite-window bound applies with nonzero width, carrier and duration,
and with a unit-modulus complex phase rather than a zero test amplitude. -/
example :
    ‖(∫ s in (0 : ℝ)..1, weisskopfWignerPositiveFrequencyKernel 1 2 (1 - s) *
        Complex.exp (Complex.I * s)) -
      (∫ s in (0 : ℝ)..1, (weisskopfWignerLorentzianBathKernel 1 (1 - s) : ℂ) *
        Complex.exp (Complex.I * s))‖ ≤ 1 / (Real.pi * 2) := by
  have hBound : ∀ s : ℝ, ‖Complex.exp (Complex.I * s)‖ ≤ 1 := by
    intro s
    simp [Complex.norm_exp, Complex.mul_re]
  simpa only [one_pow, one_mul] using weisskopfWigner_positive_frequency_memory_error 1 2 1 1
    (fun s : ℝ => Complex.exp (Complex.I * s)) (by norm_num) (by norm_num)
    (by norm_num) (by fun_prop) (fun s _ => hBound s)
