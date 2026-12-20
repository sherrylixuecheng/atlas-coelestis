/-! Superharmonic conformal factors have nonnegative linearized box mass. -/
import Coelestis.GeneralRelativity.ConformalADMBoxFlux
set_option autoImplicit false
namespace Coelestis.GeneralRelativity
theorem conformal_linearized_mass_nonnegative_statement
    (u : (Fin 3 → ℝ) → ℝ)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hInt : Integrable (conformalLaplacian u))
    (hSuperharmonic : ∀ x, conformalLaplacian u x ≤ 0) :
    0 ≤ -(∫ x, conformalLaplacian u x) / (2 * Real.pi) := by sorry
end Coelestis.GeneralRelativity
