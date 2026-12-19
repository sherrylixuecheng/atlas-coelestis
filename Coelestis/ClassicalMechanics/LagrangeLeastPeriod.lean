import LagrangeThreeBody.Nondegeneracy
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-!
# Fundamental period of the labelled Lagrange orbit (CM-44)

A recurrence of the labelled equilateral configuration fixes a nonzero position
in its centre-of-mass frame. Its rotation factor is therefore one, so a positive
recurrence time must contain at least one complete rotation. The imported period
is attained and is the least positive recurrence time.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open LagrangeThreeBody

/-- The imported orbital period is the least positive period of the labelled configuration. -/
theorem lagrange_labelled_period_isLeast (p : Parameters) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (trajectory p) T} (orbitPeriod p) := by
  refine ⟨⟨orbitPeriod_pos p, configuration_periodic p⟩, ?_⟩
  rintro T ⟨hT, hPeriod⟩
  obtain ⟨i, hi⟩ := trajectory_exists_ne_zero p 0
  have hi' : initialConfig p i ≠ 0 := by
    simpa [trajectory_eq_rotate] using hi
  have hFixed : rotor (angularSpeed p * T) * initialConfig p i = initialConfig p i := by
    have h := congrFun (hPeriod 0) i
    have hZero : rotor 0 = 1 := by apply Complex.ext <;> simp [rotor]
    simpa only [zero_add, trajectory_eq_rotate, mul_zero, rotate_eq_mul, hZero, one_mul] using h
  have hRotor : rotor (angularSpeed p * T) = 1 :=
    mul_right_cancel₀ hi' (hFixed.trans (one_mul _).symm)
  have hEq : Complex.exp (((angularSpeed p * T : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← hRotor, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp only [rotor, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hEq
  have hAngle : angularSpeed p * T = (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im] using congrArg Complex.im hk
  have hω := angularSpeed_pos p
  have hPos : 0 < (k : ℝ) := by
    have h := mul_pos hω hT
    rw [hAngle] at h
    exact pos_of_mul_pos_left h (by positivity)
  have hInt : 0 < k := by exact_mod_cast hPos
  have hOne : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  apply (div_le_iff₀ hω).mpr
  rw [mul_comm T, hAngle]
  nlinarith [mul_le_mul_of_nonneg_right hOne (show 0 ≤ 2 * Real.pi by positivity)]

end Coelestis.ClassicalMechanics
