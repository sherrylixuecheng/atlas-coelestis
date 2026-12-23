import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Mean-field Stoner curvature criterion (CD-24)

Use a zero-temperature band energy per spin as a differentiable function of
occupation. The derivative of the chemical potential at the unpolarized
occupation equals the reciprocal of the positive density of states per spin.
At fixed total filling the occupations are shifted by plus and minus half the
polarization, and the exchange term is minus I times its square divided by four.
Differentiation gives the paramagnetic curvature. The criterion concerns negative
quadratic curvature, leaving the zero-curvature case to higher-order terms.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- Stoner energy at fixed total filling in the per-spin DOS convention. -/
noncomputable def stonerEnergy (band : ℝ → ℝ) (n₀ I m : ℝ) : ℝ :=
  band (n₀ + m / 2) + band (n₀ - m / 2) - I * m ^ 2 / 4

/-- The origin is stationary and the sign of its curvature gives the
Stoner criterion for quadratic instability. -/
theorem stoner_curvature {band μ : ℝ → ℝ} {n₀ I g : ℝ}
    (hg : 0 < g) (hband : ∀ n, HasDerivAt band (μ n) n)
    (hμ : HasDerivAt μ (1 / g) n₀) :
    deriv (stonerEnergy band n₀ I) 0 = 0 ∧
    deriv (deriv (stonerEnergy band n₀ I)) 0 = (1 / g - I) / 2 ∧
    (deriv (deriv (stonerEnergy band n₀ I)) 0 < 0 ↔ 1 < I * g) := by
  sorry

end Coelestis.CondensedMatter
