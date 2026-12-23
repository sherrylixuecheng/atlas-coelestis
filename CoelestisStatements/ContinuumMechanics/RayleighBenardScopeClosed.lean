import CoelestisStatements.ContinuumMechanics.RayleighBenardSineModes
set_option autoImplicit false
namespace Coelestis.ContinuumMechanics
/-! FL-60 · Scope-closed fundamental free-free sine mode at the supplied critical
wavenumber and Rayleigh number. The nondimensional stationary equations and
boundary conditions are explicit. General Boussinesq derivation, completeness,
and initial-value stability are outside this statement. -/
theorem rayleigh_benard_scope_closed_critical :
    let k := Real.pi / Real.sqrt 2
    let Ra := 27 * Real.pi ^ 4 / 4
    ∃ w θ : ℝ,
      w ≠ 0 ∧
      (∀ z : ℝ,
        ((rayleighBenardVertical k (rayleighBenardVertical k
            (rayleighBenardSine 1 w)) z =
          Ra * k ^ 2 * rayleighBenardSine 1 θ z) ∧
        (-rayleighBenardVertical k (rayleighBenardSine 1 θ) z =
          rayleighBenardSine 1 w z))) ∧
      (rayleighBenardSine 1 w 0 = 0 ∧
        rayleighBenardSine 1 w 1 = 0 ∧
          deriv (deriv (rayleighBenardSine 1 w)) 0 = 0 ∧
            deriv (deriv (rayleighBenardSine 1 w)) 1 = 0) ∧
      (rayleighBenardSine 1 θ 0 = 0 ∧
        rayleighBenardSine 1 θ 1 = 0 ∧
          deriv (deriv (rayleighBenardSine 1 θ)) 0 = 0 ∧
            deriv (deriv (rayleighBenardSine 1 θ)) 1 = 0) := by
  sorry
end Coelestis.ContinuumMechanics
