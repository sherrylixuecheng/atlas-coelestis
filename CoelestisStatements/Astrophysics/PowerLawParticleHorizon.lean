import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# AC-35 · Particle horizon of a power-law FLRW universe

Theory: in a spatially flat FLRW universe with scale factor `a(t)`, light emitted at the big bang
`t = 0` has travelled by time `t` the comoving distance `χ(t) = ∫₀ᵗ dτ / a(τ)` (units `c = 1`);
the proper particle horizon is `a(t) χ(t)`. For a power-law expansion `a(t) = t^p` (radiation
`p = 1/2`, matter `p = 2/3`) the horizon is finite exactly when `p < 1`.

Setting and assumptions: the scale factor is the model `a(τ) = τ^p` on `τ ≥ 0` (normalization
`a(1) = 1`, `c = 1`); the Friedmann equations are not used. The comoving horizon is the interval
integral `∫ τ in 0..t, 1 / a τ`; its integrability is part of each statement.
Version: flat power-law scale factor, Lebesgue (improper at `τ = 0`) integral.
Results: for `p < 1` and `t > 0`, the integrand is interval-integrable on `[0, t]`, the comoving
horizon is `t^(1-p) / (1-p)` and the proper horizon is `t / (1-p)` (`2t` for radiation, `3t`
for matter). For `p ≥ 1` the integrand is not integrable near `τ = 0`, so no particle horizon
exists (the comoving distance diverges).
Proof sketch: `1 / τ^p = τ^(-p)` for `τ ≥ 0`; Mathlib's `integral_rpow` and
`integrableOn_Ioo_rpow_iff`.
Not covered: non-flat geometries, mixtures of components, the event horizon, Physlib's general
`FLRW.particleHorizon` (which covers the Einstein–de Sitter case `p = 2/3`).
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open MeasureTheory Set

/-- Power-law scale factor `a(τ) = τ^p`. -/
noncomputable def powerLawScale (p τ : ℝ) : ℝ := τ ^ p

/-- Comoving particle horizon `χ(t) = ∫₀ᵗ dτ / a(τ)` of the power-law universe (`c = 1`). -/
noncomputable def powerLawComovingHorizon (p t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, 1 / powerLawScale p τ

/-- Particle horizon for decelerating power-law expansion: for `p < 1` and `t > 0`, `1/a` is
integrable on `[0, t]`, the comoving horizon is `t^(1-p)/(1-p)` and the proper horizon
`a(t) χ(t)` is `t/(1-p)`. -/
theorem power_law_particle_horizon {p t : ℝ} (hp : p < 1) (ht : 0 < t) :
    IntervalIntegrable (fun τ => 1 / powerLawScale p τ) volume 0 t ∧
      powerLawComovingHorizon p t = t ^ (1 - p) / (1 - p) ∧
      powerLawScale p t * powerLawComovingHorizon p t = t / (1 - p) := by
  sorry

/-- No particle horizon for `p ≥ 1`: `1/a` is not integrable on `[0, t]`, so the comoving
distance travelled by light since `τ = 0` diverges. -/
theorem power_law_horizon_diverges {p t : ℝ} (hp : 1 ≤ p) (ht : 0 < t) :
    ¬ IntervalIntegrable (fun τ => 1 / powerLawScale p τ) volume 0 t := by
  sorry

end Coelestis.Astrophysics
