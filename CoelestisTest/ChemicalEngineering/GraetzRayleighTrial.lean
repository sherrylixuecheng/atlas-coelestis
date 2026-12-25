import Coelestis.ChemicalEngineering.GraetzRayleighTrial

/-! Tests for the explicit Graetz Rayleigh trial (CE-10). -/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

/-- Known answer: the Poiseuille weight `r (1 - r²)` at mid-radius is `3/8`. -/
example : graetzRadialWeight (1 / 2) = 3 / 8 := by
  norm_num [graetzRadialWeight]

/-- Known answer: the weight vanishes on the axis and at the wall. -/
example : graetzRadialWeight 0 = 0 ∧ graetzRadialWeight 1 = 0 := by
  norm_num [graetzRadialWeight]

/-- Witness: `λ = 2` satisfies the Rayleigh hypothesis, since
`λ² · (1/8) = 1/2 ≤ 1`; the theorem then gives `λ² ≤ 8`. -/
example : (2 : ℝ) ^ 2 ≤ 8 := by
  refine graetz_trial_eigenvalue_upper 2 ?_
  rw [graetz_polynomial_trial_integrals.1, graetz_polynomial_trial_integrals.2]
  norm_num

/-- Witness at the edge of the bound: `λ = 2√2` gives `λ² · (1/8) = 1`, equality in
the Rayleigh hypothesis. -/
example : (2 * Real.sqrt 2) ^ 2 ≤ 8 := by
  refine graetz_trial_eigenvalue_upper (2 * Real.sqrt 2) ?_
  rw [graetz_polynomial_trial_integrals.1, graetz_polynomial_trial_integrals.2,
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end Coelestis.ChemicalEngineering
