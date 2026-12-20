import CoelestisStatements.AdvancedQuantum.AharonovBohmHalfFluxRadial

/-!
# QA-11 · Integer flux gauge covariance of the planar polar expression

At fixed positive radius the normalized angular kinetic momentum is
`-i ∂θ - α`. Multiplication by the existing periodic mode `exp(i m θ)`
intertwines the polar magnetic kinetic expressions at fluxes `α` and
`α + m`. The two angular product rules apply at the stated regularity.
The multiplier is independent of radius, so each radial derivative
commutes with it. The identity applies to arbitrary angular dependence.
Self-adjoint domains at the puncture and scattering operators are separate.

Catalogue parent QA-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

theorem ab_polar_integer_gauge (α : ℝ) (m : ℤ) (ψ : ℝ → ℝ → ℂ)
    (r θ : ℝ) (hAngular : Differentiable ℝ (ψ r))
    (hMomentum : DifferentiableAt ℝ (abRingMomentum α (ψ r)) θ) :
    abPolarKinetic (α + (m : ℝ)) (fun s t => abRingMode m t * ψ s t) r θ =
      abRingMode m θ * abPolarKinetic α ψ r θ := by
  sorry

end Coelestis.AdvancedQuantum
