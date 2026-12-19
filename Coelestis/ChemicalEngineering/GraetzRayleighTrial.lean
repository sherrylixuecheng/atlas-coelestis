import Coelestis.ChemicalEngineering.GraetzSturmOrthogonality

/-!
# CE-10 · An explicit Rayleigh trial for the first Graetz eigenvalue

The wall-vanishing polynomial 1−r² is regular on the axis. With the
circular Graetz energy and weight, its numerator is 1 and denominator
is 1/8. Thus λ₀² ≤ 8 whenever the first eigenvalue is characterized
variationally by the Rayleigh minimum. The spectral existence,
variational characterization and completeness remain inputs.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

/-- Check both radial variational integrals for the polynomial trial. -/
theorem graetz_polynomial_trial_integrals :
    (∫ r in (0 : ℝ)..1, r * (-2 * r) ^ 2) = 1 ∧
    (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (1 - r ^ 2) ^ 2) = 1 / 8 := by
  have e (r : ℝ) : r * (-2 * r) ^ 2 = 4 * r ^ 3 := by ring
  have d (r : ℝ) : graetzRadialWeight r * (1 - r ^ 2) ^ 2 =
      r - 3 * r ^ 3 + 3 * r ^ 5 - r ^ 7 := by unfold graetzRadialWeight; ring
  constructor
  · simp_rw [e]
    norm_num [intervalIntegral.integral_const_mul, integral_pow]
  · rw [show (fun r : ℝ => graetzRadialWeight r * (1 - r ^ 2) ^ 2) =
      (fun r => r - 3 * r ^ 3 + 3 * r ^ 5 - r ^ 7) from funext d]
    have h (r : ℝ) : HasDerivAt
        (fun r : ℝ => r ^ 2 / 2 - 3 * r ^ 4 / 4 + r ^ 6 / 2 - r ^ 8 / 8)
        (r - 3 * r ^ 3 + 3 * r ^ 5 - r ^ 7) r := by
      have h2 := ((hasDerivAt_id' r).pow 2).div_const 2
      have h4 := (((hasDerivAt_id' r).pow 4).const_mul 3).div_const 4
      have h6 := ((hasDerivAt_id' r).pow 6).div_const 2
      have h8 := ((hasDerivAt_id' r).pow 8).div_const 8
      exact (((h2.sub h4).add h6).sub h8).congr_deriv (by ring)
    have hi : Continuous (fun r : ℝ => r - 3 * r ^ 3 + 3 * r ^ 5 - r ^ 7) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r) (hi.intervalIntegrable _ _)]
    norm_num
/-- A Rayleigh lower bound valid on the trial implies the spectral upper bound. -/
theorem graetz_trial_eigenvalue_upper («λ» : ℝ)
    (hRayleigh : «λ» ^ 2 * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (1 - r ^ 2) ^ 2) ≤
      ∫ r in (0 : ℝ)..1, r * (-2 * r) ^ 2) :
    «λ» ^ 2 ≤ 8 := by
  rw [graetz_polynomial_trial_integrals.1, graetz_polynomial_trial_integrals.2] at hRayleigh
  linarith

end Coelestis.ChemicalEngineering
