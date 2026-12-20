import CoelestisStatements.ClassicalMechanics.MoserPullbackTransport
set_option autoImplicit false
namespace Coelestis.ClassicalMechanics
open scoped Matrix Matrix.Norms.Operator
/-- Conditional Darboux assembly from a supplied Moser transport and identity initial Jacobian. -/
theorem moser_darboux_assembly {n : ℕ}
    (J Ω A Ωdot : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hJ : ∀ t, HasDerivAt J (A t * J t) t)
    (hJT : ∀ t, HasDerivAt (fun s => (J s)ᵀ) ((J t)ᵀ * (A t)ᵀ) t)
    (hΩ : ∀ t, HasDerivAt Ω (Ωdot t) t)
    (hMoser : ∀ t, Ωdot t + (A t)ᵀ * Ω t + Ω t * A t = 0)
    (hJ0 : J 0 = 1) (hΩ0 : Ω 0 = 1) (t : ℝ) :
    (J t)ᵀ * Ω t * J t = 1 := by
  simpa [hJ0, hΩ0] using moser_pullback_transport J Ω A Ωdot hJ hJT hΩ hMoser t
end Coelestis.ClassicalMechanics
