import CoelestisStatements.ClassicalMechanics.RutherfordScatteringMap

/-!
# CM-12 · Rutherford scattering: the family of repulsive Coulomb trajectories (statement)

**What changes against CM-12.9–CM-12.14.** Those results hold along any global solution of
`m r̈ = κ r/|r|³` with positive energy and nonzero angular momentum, but no such solution was
constructed, so the impact-parameter function `θ ↦ (κ/2E) cot(θ/2)` of the cross section was
only the inverse of the map `b ↦ θ` (CM-12.5). Here, for every mass `m > 0`, force constant
`κ > 0`, energy `E > 0` and impact parameter `b > 0`, a global solution is written down, and the
scattering angle of CM-12.12/CM-12.14 along it is the deflection angle `θ(b)` of CM-12.3.

**Setting.** CM-01 `IsKeplerMotion m (−κ)`: `r, v : ℝ → ℝ³`, `r ≠ 0`, `ṙ = v`,
`m v̇ = κ r/|r|³`, for all real times. Energy and angular momentum are taken at `t = 0`, as in
CM-12.12–CM-12.14.

**Results.**
* CM-12.15 (`repulsive_kepler_exists`): for all `m, κ, E, b > 0` there is a global solution with
  energy `E`, nonzero angular momentum and impact parameter `|L|/√(2mE) = b`.
* CM-12.16 (`repulsive_scattering_family`): along that solution the scattering angle (the angle
  between incoming and outgoing velocities, CM-12.12) is `θ(b) = π − 2 arccos(1/√(1 + (2Eb/κ)²))`.
* CM-12.17 (`repulsive_impactParameter_of_angle`): for every `θ ∈ (0, π)` some trajectory of
  energy `E` is scattered through `θ`, every trajectory of energy `E` and `L ≠ 0` scattered
  through `θ` has impact parameter `(κ/2E) cot(θ/2)`, and the cross section of this
  impact-parameter function at `θ` is `(κ/(4E))²/sin⁴(θ/2)`.

**Construction (proof sketch).** With semi-major axis `a = κ/(2E)`, `s = b/a`, eccentricity
`e = √(1 + s²) > 1` and time scale `τ = √(m a³/κ)`, the hyperbola branch
`x(ξ) = a (cosh ξ + e)`, `y(ξ) = a s sinh ξ`, `z = 0` has `|r(ξ)| = a (e cosh ξ + 1)` and, with the
hyperbolic Kepler equation `t = τ (e sinh ξ + ξ)`,
`dr/dt = (a/τ) (sinh ξ, s cosh ξ, 0)/(e cosh ξ + 1)` and
`d²r/dt² = (a/(τ² (e cosh ξ + 1)³)) (cosh ξ + e, s sinh ξ, 0) = (κ/(m |r|³)) r`.
The map `ξ ↦ τ (e sinh ξ + ξ)` is continuous, strictly increasing and unbounded in both
directions, hence an order isomorphism of `ℝ`; its inverse `ξ(t)` has derivative
`1/(τ (e cosh ξ + 1))` (`HasDerivAt.of_local_left_inverse`). At `t = 0` (`ξ = 0`),
`r = (a(1 + e), 0, 0)` and `v = (0, a s/(τ(e + 1)), 0)`, which give energy `κ/(2a) = E` and
`|L|/√(2mE) = a s = b`. CM-12.16 and CM-12.17 then follow from CM-12.14, CM-12.4, CM-12.5 and
CM-12.7.

**Not covered.** Uniqueness of solutions for given initial data (not needed here: CM-12.14 holds
for every solution); the attractive case; the identification of `dσ/dΩ` with a particle count,
which stays the definition of CM-12.7; finite-time (non-global) solutions.

Catalogue id: CM-12. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix Filter Topology Set Real

/-- **Existence of repulsive Coulomb trajectories (CM-12.15).** For every mass `m > 0`, force
constant `κ > 0`, energy `E > 0` and impact parameter `b > 0` there is a global solution of
Newton's equation `m r̈ = κ r/|r|³` (CM-01 `IsKeplerMotion m (−κ)`) with energy `E`, nonzero
angular momentum and impact parameter `|L|/√(2mE) = b` (CM-12.13). -/
theorem repulsive_kepler_exists {m κ E b : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hE : 0 < E)
    (hb : 0 < b) :
    ∃ r v : ℝ → Fin 3 → ℝ, IsKeplerMotion m (-κ) r v ∧
      keplerEnergy m (-κ) (r 0) (v 0) = E ∧ keplerAngularMomentum m (r 0) (v 0) ≠ 0 ∧
      repulsiveImpactParameter m κ (r 0) (v 0) = b := by
  sorry

/-- **The map `b ↦ θ` along trajectories (CM-12.16).** For every `m, κ, E, b > 0` there is a
global repulsive Coulomb trajectory with energy `E` and impact parameter `b` whose scattering
angle (the angle between incoming and outgoing velocities, CM-12.12) is the deflection angle
`θ(b) = π − 2 arccos(1/√(1 + (2Eb/κ)²))` of CM-12.3. -/
theorem repulsive_scattering_family {m κ E b : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hE : 0 < E)
    (hb : 0 < b) :
    ∃ r v : ℝ → Fin 3 → ℝ, IsKeplerMotion m (-κ) r v ∧
      keplerEnergy m (-κ) (r 0) (v 0) = E ∧ repulsiveImpactParameter m κ (r 0) (v 0) = b ∧
      repulsiveScatteringAngle m κ (r 0) (v 0) = deflectionAngle (√(1 + (2 * E * b / κ) ^ 2)) := by
  sorry

/-- **The map `θ ↦ b` from trajectories (CM-12.17).** Fix `m, κ, E > 0` and `θ ∈ (0, π)`. Some
global repulsive Coulomb trajectory of energy `E` is scattered through `θ`, with impact parameter
`(κ/2E) cot(θ/2)`; every trajectory of energy `E` with nonzero angular momentum scattered
through `θ` has impact parameter `(κ/2E) cot(θ/2)`; and the differential cross section of this
impact-parameter function at `θ` is `(κ/(4E))²/sin⁴(θ/2)` (CM-12.7). -/
theorem repulsive_impactParameter_of_angle {m κ E θ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hE : 0 < E) (hθ0 : 0 < θ) (hθπ : θ < π) :
    (∃ r v : ℝ → Fin 3 → ℝ, IsKeplerMotion m (-κ) r v ∧
        keplerEnergy m (-κ) (r 0) (v 0) = E ∧ repulsiveScatteringAngle m κ (r 0) (v 0) = θ ∧
        repulsiveImpactParameter m κ (r 0) (v 0) = impactParameter κ E θ) ∧
      (∀ r v : ℝ → Fin 3 → ℝ, IsKeplerMotion m (-κ) r v →
        keplerEnergy m (-κ) (r 0) (v 0) = E → keplerAngularMomentum m (r 0) (v 0) ≠ 0 →
        repulsiveScatteringAngle m κ (r 0) (v 0) = θ →
        repulsiveImpactParameter m κ (r 0) (v 0) = impactParameter κ E θ) ∧
      differentialCrossSection (impactParameter κ E) θ = (κ / (4 * E)) ^ 2 / sin (θ / 2) ^ 4 := by
  sorry

end Coelestis.ClassicalMechanics
