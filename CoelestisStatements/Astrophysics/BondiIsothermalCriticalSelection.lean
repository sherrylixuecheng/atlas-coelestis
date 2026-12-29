import CoelestisStatements.Astrophysics.BondiIsothermalPositiveAxisUniqueness
import Mathlib.Topology.Order.IntermediateValue

/-!
# AC-16 · Selection of the critical isothermal Bondi flow

A positive differentiable Newtonian flow with a supersonic point and a
prescribed state at rest at infinity lies on the critical accretion branch.
Continuity of speed gives a sonic point, the local sonic relations fix its
radius and the flux, and there are no sonic points elsewhere on the positive axis.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- The steady integrals, ambient limits and a supersonic point force the
critical flux and the selected isothermal branch. -/
theorem bondi_isothermal_critical_of_supersonic (p : BondiPhysicalParameters)
    (Mdot : ℝ) (ρ v : ℝ → ℝ)
    (hFields : ∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r)
    (hFlux : ∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : ∀ r > 0,
      v r ^ 2 / 2 + p.c ^ 2 * Real.log (ρ r) - p.G * p.M / r = p.c ^ 2 * Real.log p.ρinf)
    (hDensityInf : Tendsto ρ atTop (𝓝 p.ρinf)) (hSpeedInf : Tendsto v atTop (𝓝 0))
    (hSupersonic : ∃ r > 0, p.c < v r) :
    Mdot = p.massFlux ∧
      ∃ S : BondiGlobalSolution p, S.ρ = ρ ∧ S.v = v ∧ IsBondiIsothermalTransonic p S.v := by
  sorry

end Coelestis.Astrophysics
