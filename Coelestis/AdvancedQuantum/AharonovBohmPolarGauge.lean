import Coelestis.AdvancedQuantum.AharonovBohmHalfFluxRadial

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
  have hMode (t : ℝ) :
      HasDerivAt (abRingMode m) (abRingMode m t * ((m : ℂ) * Complex.I)) t := by
    have ht := (hasDerivAt_id t).ofReal_comp
    change HasDerivAt (fun x : ℝ => Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I)) _ t
    simpa [abRingMode] using ((ht.const_mul (m : ℂ)).mul_const Complex.I).cexp
  have momentum (v : ℝ → ℂ) (t : ℝ) (hv : DifferentiableAt ℝ v t) :
      abRingMomentum (α + (m : ℝ)) (fun x => abRingMode m x * v x) t =
        abRingMode m t * abRingMomentum α v t := by
    rw [abRingMomentum, abRingMomentum, ((hMode t).fun_mul hv.hasDerivAt).deriv]
    push_cast
    linear_combination -(m : ℂ) * abRingMode m t * v t * Complex.I_sq
  have hFirst :
      abRingMomentum (α + (m : ℝ)) (fun t => abRingMode m t * ψ r t) =
        fun t => abRingMode m t * abRingMomentum α (ψ r) t :=
    funext fun t => momentum (ψ r) t (hAngular t)
  have hSecond :
      abRingMomentum (α + (m : ℝ))
          (abRingMomentum (α + (m : ℝ)) (fun t => abRingMode m t * ψ r t)) θ =
        abRingMode m θ * abRingMomentum α (abRingMomentum α (ψ r)) θ := by
    rw [hFirst]
    exact momentum (abRingMomentum α (ψ r)) θ hMomentum
  simp only [abPolarKinetic, deriv_const_mul_field', deriv_const_mul_field, hSecond]
  ring

end Coelestis.AdvancedQuantum
