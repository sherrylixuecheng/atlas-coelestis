import CoelestisStatements.ChemicalEngineering.GraetzSturmOrthogonality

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
  sorry

/-- A Rayleigh lower bound valid on the trial implies the spectral upper bound. -/
theorem graetz_trial_eigenvalue_upper («λ» : ℝ)
    (hRayleigh : «λ» ^ 2 * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (1 - r ^ 2) ^ 2) ≤
      ∫ r in (0 : ℝ)..1, r * (-2 * r) ^ 2) :
    «λ» ^ 2 ≤ 8 := by
  sorry

end Coelestis.ChemicalEngineering
