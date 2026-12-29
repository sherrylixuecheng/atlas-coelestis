import CoelestisStatements.QuantumFieldTheory.GellMannLowUniformLimit

/-!
# Scaled derivative at the incoming endpoint (QF-85, QF-31)

For bounded operators on a complex Hilbert space, the incoming switching
identity at unit coupling gives the exact residual of the overlap-normalized
state by the quotient rule (Molinari, equations 13–15, with ħ = 1).
With nonzero overlap and uniform convergence on a right-hand coupling interval,
QF-31.1 makes the limiting residual zero. Continuity then gives scaled
derivative decay. This does not establish convergence from a spectral gap
or assert that the limiting eigenstate is the ground state.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The scaled derivative of the normalized state is exactly its eigenvalue residual. -/
theorem gellMannLow_scaled_derivative_eq_residual
    (H : E →L[ℂ] E) (Φ : E) (E₀ : ℂ) (ε : ℝ) (u : ℝ → E) (d : E)
    (hd : HasDerivAt u d 1) (hov : ⟪Φ, u 1⟫_ℂ ≠ 0)
    (hid : (Complex.I * (ε : ℂ)) • d = H (u 1) - E₀ • u 1) :
    let ψ := fun g => (⟪Φ, u g⟫_ℂ)⁻¹ • u g
    (Complex.I * (ε : ℂ)) • deriv ψ 1 =
      H (ψ 1) - ⟪Φ, H (ψ 1)⟫_ℂ • ψ 1 := by
  sorry

/-- Uniform convergence on a one-sided interval implies scaled derivative decay at unit coupling. -/
theorem gellMannLow_scaled_derivative_of_uniform_limit [Nontrivial E]
    (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (Φ₀ : E) (E₀ : ℂ)
    (hΦ₀ : H₀ Φ₀ = E₀ • Φ₀)
    (U : ℝ → ℝ → ℝ → ℝ → E →L[ℂ] E)
    (hU : ∀ ε, 0 < ε → ∀ g, 0 < g → ∀ t₀ ≤ 0,
      IsForwardPropagator (switchedGenerator H₀ V ε g) t₀ 0 (fun t => U ε g t t₀))
    (S : ℝ → ℝ → E →L[ℂ] E)
    (hS : ∀ ε, 0 < ε → ∀ g, 0 < g → Tendsto (fun t₀ => U ε g 0 t₀) atBot (𝓝 (S ε g)))
    {δ : ℝ} (hδ : 0 < δ) (ψ : ℝ → E)
    (hOverlap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g ∈ Icc 1 (1 + δ), ⟪Φ₀, S ε g Φ₀⟫_ℂ ≠ 0)
    (hLimit : TendstoUniformlyOn (fun ε g => (⟪Φ₀, S ε g Φ₀⟫_ℂ)⁻¹ • S ε g Φ₀) ψ
      (𝓝[>] (0 : ℝ)) (Icc 1 (1 + δ))) :
    Tendsto (fun ε : ℝ => (Complex.I * (ε : ℂ)) •
      deriv (fun g => (⟪Φ₀, S ε g Φ₀⟫_ℂ)⁻¹ • S ε g Φ₀) 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

end Coelestis.QuantumFieldTheory
