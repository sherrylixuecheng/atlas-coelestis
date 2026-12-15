import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CE-13 · Classical one-phase Stefan problem on a half-line

The active phase occupies `0 < x < s(t)` for `t > 0` and has constant thermal
diffusivity `α > 0`. The other phase is at the transition temperature and carries
no heat flux. The normalized temperature difference `u` is one at the fixed wall
and zero at the front. The Stefan number `St > 0` is the ratio of sensible to latent
heat, so the interfacial energy balance is `s' = -α St ∂ₓu`.

The primitive `G(z) = ∫₀ᶻ exp(-y²) dy` is `(√π/2) erf(z)`. The normalization cancels
from the temperature ratio and converts the usual transcendental equation to
`λ exp(λ²) G(λ) = St/2`. Monotonicity and the intermediate value theorem give a
unique positive parameter. Differentiation verifies the heat equation and the
energy balance for the explicit front and profile.

See [Font, §2.2](https://upcommons.upc.edu/server/api/core/bitstreams/30970d48-f98c-4241-9c04-4b8cfe0c4c0c/content#page=4)
for the same one-phase solution in solidification variables with inverse Stefan
number. The heat equation and energy balance are taken as the model. The results
cover the explicit solution and uniqueness of its positive parameter. General
free-boundary uniqueness, two-phase conduction, variable properties and weak
formulations are outside this scope.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set

/-- Gaussian primitive underlying the error-function profile. -/
noncomputable def stefanGaussian (z : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..z, Real.exp (-(y ^ 2))

/-- Neumann similarity front. -/
noncomputable def stefanFront (α lam t : ℝ) : ℝ :=
  2 * lam * Real.sqrt (α * t)

/-- Normalized temperature difference, analytically extended in space for differentiation. -/
noncomputable def stefanTemperature (α lam t x : ℝ) : ℝ :=
  1 - stefanGaussian (x / (2 * Real.sqrt (α * t))) / stefanGaussian lam

/-- The similarity parameter equation has exactly one positive root. -/
theorem stefan_parameter_existsUnique {St : ℝ} (hSt : 0 < St) :
    ∃! lam : ℝ, 0 < lam ∧ lam * Real.exp (lam ^ 2) * stefanGaussian lam = St / 2 := by
  sorry

/-- The front starts at zero, then advances into the half-line, and the temperature
attains the fixed wall and interface values. -/
theorem stefan_boundary {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    stefanFront α lam 0 = 0 ∧ ∀ t : ℝ, 0 < t →
      0 < stefanFront α lam t ∧ stefanTemperature α lam t 0 = 1 ∧
        stefanTemperature α lam t (stefanFront α lam t) = 0 := by
  sorry

/-- The extended temperature profile satisfies the heat equation for positive times,
hence in particular on the open liquid or solid layer. -/
theorem stefan_heat_equation {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (lam x : ℝ) :
    deriv (fun τ => stefanTemperature α lam τ x) t =
      α * deriv (deriv (stefanTemperature α lam t)) x := by
  sorry

/-- For a positive similarity parameter the one-phase energy balance is equivalent
to the scalar parameter equation. The spatial derivative of the smooth extension
at the front equals the derivative approached from the active phase. -/
theorem stefan_interface_balance_iff {α lam St t : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (ht : 0 < t) :
    deriv (stefanFront α lam) t =
      -α * St * deriv (stefanTemperature α lam t) (stefanFront α lam t) ↔
      lam * Real.exp (lam ^ 2) * stefanGaussian lam = St / 2 := by
  sorry

end Coelestis.ChemicalEngineering
