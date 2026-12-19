import CoelestisStatements.ContinuumMechanics.HelmholtzVortexFlow
import CoelestisStatements.Plasma.VlasovCasimirTransport

/-!
# PL-05 · Liouville property for the electrostatic characteristic flow

For one position and one velocity coordinate, the phase vector is
(v, E(t,x)). Its spatial derivative is off-diagonal. Hence the common
material deformation has unit determinant, and Haar change of variables
makes the flow measure-preserving. Applying characteristic transport
then gives mass and Casimir conservation for smooth global bijective
flows. Existence of such flows for a self-consistent Poisson field and
the kinetic/field energy balance are separate here.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Coelestis.ContinuumMechanics MeasureTheory Set

/-- Position and velocity components of the electrostatic phase flow. -/
def vlasovPhaseVector (E : ℝ → ℝ → ℝ) (t : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![z 1, E t (z 0)]

/-- The phase-space derivative is off-diagonal, even for nonuniform fields. -/
theorem vlasov_phase_divergence_zero (E : ℝ → ℝ → ℝ)
    (hE : ∀ t, Differentiable ℝ (E t)) (t : ℝ) (z : Fin 2 → ℝ) :
    materialFlowDivergence (Pi.basisFun ℝ (Fin 2)) (vlasovPhaseVector E) t z = 0 := by
  sorry

/-- A smooth bijective electrostatic characteristic has unit volume
Jacobian and preserves Lebesgue measure in phase space. -/
theorem vlasov_phase_measure_preserving
    (Φ : ℝ → (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ)) (E : ℝ → ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2))
    (hE : ∀ t, Differentiable ℝ (E t)) (h₀ : ∀ x, Φ 0 x = x)
    (hFlow : ∀ t x, fderiv ℝ (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2)
      (t, x) (1, 0) = vlasovPhaseVector E t (Φ t x)) (t : ℝ) :
    MeasurePreserving (Φ t) volume volume := by
  sorry

/-- Each Casimir, in particular mass for `G = id`, is conserved under the
same smooth characteristic and the electrostatic Vlasov transport PDE. -/
theorem vlasov_electrostatic_casimir_of_smooth_flow
    (Φ : ℝ → (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ)) (E : ℝ → ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2))
    (hE : ∀ t, Differentiable ℝ (E t)) (h₀ : ∀ x, Φ 0 x = x)
    (hFlow : ∀ t x, fderiv ℝ (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2)
      (t, x) (1, 0) = vlasovPhaseVector E t (Φ t x))
    (f : ℝ × (Fin 2 → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (hPDE : ∀ t x, fderiv ℝ f (t, x) (1, vlasovPhaseVector E t x) = 0)
    (G : ℝ → ℝ) (t : ℝ) :
    (∫ x, G (f (t, x))) = ∫ x, G (f (0, x)) := by
  sorry

end Coelestis.Plasma
