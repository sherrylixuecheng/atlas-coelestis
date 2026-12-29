import CoelestisStatements.Astrophysics.BondiPolytropicLambdaBounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Order.Field

/-!
# AC-16 · Endpoint limits of the polytropic Bondi mass-flux coefficient

The coefficient from the sonic mass-flux formula is a quarter times
the exponential of three halves of a logarithmic secant slope.
As γ approaches one from above, that slope tends to the derivative
of the logarithm at one. As γ approaches five thirds from below,
the secant argument tends to infinity and the slope tends to zero.
The limits concern the mass-flux coefficient; they do not assert
convergence of the physical transonic fields.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- The polytropic coefficient tends to the isothermal Bondi coefficient. -/
theorem bondi_polytropic_lambda_tendsto_isothermal :
    Tendsto bondiPolytropicLambda (𝓝[>] (1 : ℝ)) (𝓝 isothermalBondiLambda) := by
  sorry

/-- The monatomic endpoint limit of the polytropic coefficient is one quarter. -/
theorem bondi_polytropic_lambda_tendsto_monatomic :
    Tendsto bondiPolytropicLambda (𝓝[<] (5 / 3 : ℝ)) (𝓝 (1 / 4 : ℝ)) := by
  sorry

end Coelestis.Astrophysics
