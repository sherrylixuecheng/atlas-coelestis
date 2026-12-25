import Coelestis.AdvancedQuantum.MagneticRingFourierBridge

/-! Tests for `MagneticRingFourierBridge` (QA-11).

Known answers: the constant wave has zeroth coefficient `1`, and the mode `e^{iθ}` has first
coefficient `1` (orthonormality of the angular modes).
Witness: `f = e^{iθ}` with `f' = i e^{iθ}` and `f'' = -e^{iθ}` is smooth and `2π`-periodic, so
the derivative and Hamiltonian multiplier theorems apply; at flux `1/2` the first coefficient of
the squared kinetic momentum is the mode energy `(1 - 1/2)^2 = 1/4`. -/

set_option autoImplicit false

open Complex

namespace Coelestis.AdvancedQuantum

example : abAngularCoeff (fun _ => 1) 0 = 1 := by
  rw [abAngularCoeff]
  simp [abRingMode, Complex.real_smul, Real.pi_ne_zero, mul_assoc]

private lemma mode_one_hasDerivAt (x : ℝ) :
    HasDerivAt (abRingMode 1) (I * abRingMode 1 x) x := by
  have h : HasDerivAt (fun t : ℝ => ((1 : ℤ) : ℂ) * (t : ℂ) * I) (((1 : ℤ) : ℂ) * 1 * I) x :=
    ((hasDerivAt_id x).ofReal_comp.const_mul _).mul_const I
  have h2 := h.cexp
  unfold abRingMode
  convert h2 using 1
  ring

private lemma mode_one_continuous : Continuous (abRingMode 1) :=
  continuous_iff_continuousAt.2 fun x => (mode_one_hasDerivAt x).continuousAt

private lemma mode_one_periodic : abRingMode 1 (2 * Real.pi) = abRingMode 1 0 := by
  simpa using abRingMode_periodic 1 0

/-- Known answer: the mode `e^{iθ}` has first Fourier coefficient `1`. -/
private lemma coeff_mode_one : abAngularCoeff (abRingMode 1) 1 = 1 := by
  have hprod : ∀ x : ℝ, abRingMode (-1) x * abRingMode 1 x = 1 := by
    intro x
    simp [abRingMode, ← Complex.exp_add]
  rw [abAngularCoeff]
  simp only [hprod, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- Witness of the derivative multiplier: the first coefficient of `f' = i e^{iθ}` is `i`. -/
example : abAngularCoeff (fun x => I * abRingMode 1 x) 1 = I := by
  rw [ab_angular_coeff_derivative (abRingMode 1) (fun x => I * abRingMode 1 x) 1
    mode_one_continuous (continuous_const.mul mode_one_continuous) mode_one_hasDerivAt
    mode_one_periodic, coeff_mode_one]
  simp

/-- Witness of the Hamiltonian multiplier at flux `1/2`: the first coefficient of
`(p - 1/2)^2 e^{iθ}` equals the energy `1/4`. -/
example : abAngularCoeff (abRingMomentum (1 / 2) (abRingMomentum (1 / 2) (abRingMode 1))) 1 =
    1 / 4 := by
  rw [ab_angular_coeff_hamiltonian (1 / 2) (abRingMode 1) (fun x => I * abRingMode 1 x)
    (fun x => I * (I * abRingMode 1 x)) 1
    mode_one_continuous (continuous_const.mul mode_one_continuous)
    (continuous_const.mul (continuous_const.mul mode_one_continuous))
    mode_one_hasDerivAt (fun x => (mode_one_hasDerivAt x).const_mul I)
    mode_one_periodic (by simp [mode_one_periodic]), coeff_mode_one]
  simp [abRingEnergy]
  norm_num

end Coelestis.AdvancedQuantum
