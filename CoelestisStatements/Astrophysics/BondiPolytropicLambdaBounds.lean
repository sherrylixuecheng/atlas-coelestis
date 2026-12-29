import CoelestisStatements.Astrophysics.BondiAccretion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# AC-16 · Bounds and monotonicity of the polytropic Bondi coefficient

For `1 < γ < 5/3`, the dimensionless coefficient in the normalized
sonic mass flux can be expressed as one quarter of the exponential
of a logarithmic secant slope. The explicit coefficient is strictly
decreasing with the polytropic index and lies between the monatomic
constant `1/4` and the isothermal coefficient. This concerns the
coefficient in the supplied sonic formula, independently of the
construction of a global transonic flow.
-/

set_option autoImplicit false

open Set

namespace Coelestis.Astrophysics

/-- Dimensionless coefficient from the local polytropic sonic mass flux. -/
noncomputable def bondiPolytropicLambda (γ : ℝ) : ℝ :=
  let b := 2 / (5 - 3 * γ)
  b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b

/-- The existing expression depends exponentially on the logarithmic secant slope at `b`. -/
theorem bondi_polytropic_lambda_log_form (γ : ℝ) (hγ : 1 < γ) (hTop : γ < 5 / 3) :
    let b := 2 / (5 - 3 * γ)
    bondiPolytropicLambda γ = Real.exp ((3 / 2) * (Real.log b / (b - 1))) / 4 := by
  sorry

/-- The sonic coefficient decreases strictly as the polytropic index grows. -/
theorem bondi_polytropic_lambda_strictAnti :
    StrictAntiOn bondiPolytropicLambda (Ioo (1 : ℝ) (5 / 3)) := by
  sorry

/-- The open polytropic interval lies strictly between the two endpoint constants. -/
theorem bondi_polytropic_lambda_bounds (γ : ℝ) (hγ : 1 < γ) (hTop : γ < 5 / 3) :
    (1 : ℝ) / 4 < bondiPolytropicLambda γ ∧
      bondiPolytropicLambda γ < isothermalBondiLambda := by
  sorry

end Coelestis.Astrophysics
