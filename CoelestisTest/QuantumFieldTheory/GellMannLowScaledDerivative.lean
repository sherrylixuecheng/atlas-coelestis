import Coelestis.QuantumFieldTheory.GellMannLowScaledDerivative

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-! A scalar incoming amplitude with a nonzero derivative at unit coupling.
Its overlap normalization removes the derivative entirely. -/
example :
    let u := fun g : ℝ => (g : ℂ)
    let ψ := fun g => (⟪(1 : ℂ), u g⟫_ℂ)⁻¹ • u g
    HasDerivAt u 1 1 ∧ deriv ψ 1 = 0 := by
  intro u ψ
  have hd : HasDerivAt u 1 1 := by
    simpa [u] using (hasDerivAt_id (1 : ℝ)).ofReal_comp
  refine ⟨hd, ?_⟩
  have h := gellMannLow_scaled_derivative_eq_residual
    (Complex.I • ContinuousLinearMap.id ℂ ℂ) 1 0 1 u 1 hd
    (by simp [u]) (by simp [u])
  simpa [ψ, u, smul_eq_mul, Complex.I_ne_zero] using h

end Coelestis.QuantumFieldTheory
