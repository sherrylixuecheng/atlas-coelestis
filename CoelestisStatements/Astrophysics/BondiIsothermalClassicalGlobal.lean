import CoelestisStatements.Astrophysics.BondiPositiveRadiusRegularity
import CoelestisStatements.Astrophysics.BondiIsothermalFarField

/-!
# AC-16 · Classical isothermal Bondi flow on positive radii

Reconstruct the positive physical fields from the selected critical Mach
profile. For every positive radius the velocity and density are
differentiable. The stationary wind equation then follows from the
existing Bernoulli equality and constant mass flux. The selected
isothermal far-field theorem supplies the ambient density and vanishing
speed. The sonic radius belongs to the domain of differentiability.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

/-- The selected isothermal fields realize the global solution record. The
velocity derivative in the record is the actual derivative at every positive
radius, and the density is differentiable there. -/
theorem bondi_isothermal_classical_global_solution (p : BondiPhysicalParameters) :
    ∃ (S : BondiGlobalSolution p) (m : ℝ → ℝ),
      (∀ x > 0, IsBondiIsothermalMach x (m x)) ∧
      S.ρ = (fun r => bondiDensity p (r / p.sonicRadius) (m (r / p.sonicRadius))) ∧
      S.v = (fun r => bondiVelocity p (r / p.sonicRadius) (m (r / p.sonicRadius))) ∧
      (∀ r > 0, DifferentiableAt ℝ S.ρ r ∧ HasDerivAt S.v (S.vPrime r) r) ∧
      HasDerivAt S.v (-p.c / p.sonicRadius) p.sonicRadius := by
  sorry

end Coelestis.Astrophysics
