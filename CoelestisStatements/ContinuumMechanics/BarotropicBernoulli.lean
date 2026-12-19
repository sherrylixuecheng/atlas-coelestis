import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Barotropic Bernoulli invariant within a flow domain (FL-35)

On a spatial domain, assume the steady Euler acceleration is the sum of the
pressure-gradient force divided by density and a conservative force. Density is
a function of pressure, and specific enthalpy has derivative 1/ρ in pressure.
Contracting the Euler equation with the velocity gives zero derivative of the
Bernoulli quantity on any streamline remaining in the domain.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set
open scoped RealInnerProductSpace

/-- Specific enthalpy plus kinetic and potential energy is constant on a steady streamline. -/
theorem barotropic_bernoulli_streamline {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) (I : Set ℝ) (hI : Convex ℝ I) (hUnique : UniqueDiffOn ℝ I)
    (v gradP gradPhi : E → E) (Dv : E → E →L[ℝ] E)
    (p Phi : E → ℝ) (ρ H : ℝ → ℝ) (X : ℝ → E)
    (hv : ∀ x ∈ Ω, HasFDerivWithinAt v (Dv x) Ω x)
    (hp : ∀ x ∈ Ω, HasFDerivWithinAt p (innerSL ℝ (gradP x)) Ω x)
    (hPhi : ∀ x ∈ Ω, HasFDerivWithinAt Phi (innerSL ℝ (gradPhi x)) Ω x)
    (hH : ∀ x ∈ Ω, HasDerivAt H (ρ (p x))⁻¹ (p x))
    (hEuler : ∀ x ∈ Ω, Dv x (v x) = -((ρ (p x))⁻¹ • gradP x) - gradPhi x)
    (hX : MapsTo X I Ω) (hStream : ∀ t ∈ I, HasDerivWithinAt X (v (X t)) I t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    let B := fun t => H (p (X t)) + ⟪v (X t), v (X t)⟫ / 2 + Phi (X t)
    B s = B t := by
  sorry

end Coelestis.ContinuumMechanics
