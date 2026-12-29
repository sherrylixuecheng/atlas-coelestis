import CoelestisStatements.ClassicalMechanics.RutherfordAsymptoteOrientation

/-!
# CM-12 · Rutherford scattering from the motion: velocity asymptotes, impact parameter, cross section (statement)

**What changes against CM-12.3–CM-12.11.** CM-12.3 computes the deflection angle as the angle
`π − 2 arccos(1/e)` between the asymptotes of the hyperbola, and CM-12.11 shows that the position
direction `r(t)/|r(t)|` tends to the incoming asymptote `u₋` as `t → −∞` and to the outgoing one
`u₊` as `t → +∞`. The scattering angle of the experiment is the angle between the incoming and the
outgoing *velocity*, and the impact parameter is the distance of the centre from the incoming line
of motion. Here both are derived from Newton's equation, and the Rutherford relations of
CM-12.3, CM-12.4 and CM-12.7 are attached to them.

**Setting.** Mass `m > 0`, force constant `κ > 0`, a global solution of `m v̇ = κ r/|r|³`
(CM-01 `IsKeplerMotion m (−κ)`), energy `E > 0` and angular momentum `L ≠ 0`.

**Results.**
* CM-12.12: the velocity direction `v(t)/|v(t)|` tends to `−u₋` as `t → −∞` and to `u₊` as
  `t → +∞`; so the angle between the incoming and outgoing velocities is the angle
  `arccos((−u₋) · u₊)` of CM-12.11 (`repulsiveScatteringAngle`).
* CM-12.13: the distance `|r × v|/|v|` of the centre from the line of motion through `r(t)` with
  direction `v(t)` tends to `b = |L|/√(2 m E)` (`repulsiveImpactParameter`) as `t → ±∞`.
* CM-12.14: with this `θ` and `b`, `θ = π − 2 arccos(1/√(1 + (2Eb/κ)²))`, `0 < θ < π`,
  `tan(θ/2) = κ/(2Eb)`, `b = (κ/2E) cot(θ/2)`, and the cross section of the impact-parameter
  function `θ ↦ (κ/2E) cot(θ/2)` at `θ` is `(κ/(4E))²/sin⁴(θ/2)`.

**Proof sketch.** `r × v = L/m` is constant and `|v|² = 2(E − κ/|r|)/m → 2E/m`. The identity
`|r|² v = (r · v) r + (r × v) × r` gives `v/|v| = c r̂ + (|r||v|)⁻¹ (L/m) × r̂` with
`c = r · v/(|r||v|)`. The second term tends to zero. Lagrange's identity gives
`c² = 1 − (|L|/m)²/(|r||v|)² → 1`, and `d(r · v)/dt ≥ E/m` fixes the sign of `c` at `±∞`.
The eccentricity `|A|/(mκ) = √(1 + 2E|L|²/(mκ²))` (CM-12.8) equals `√(1 + (2Eb/κ)²)`.

Not covered: existence of trajectories, so the impact-parameter function is still the inverse of
the map `b ↦ θ` on `(0, π)` (CM-12.5) and is not obtained from a family of solutions; the
identification of `dσ/dΩ` with a particle count, which stays the definition of CM-12.7.

Catalogue id: CM-12. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix Filter Topology Set Real

/-- Impact parameter `b = |L|/√(2 m E)` of the repulsive Coulomb motion (force constant `κ`)
through the state `(x, y)`: the asymptotic distance of the centre from the line of motion. -/
noncomputable def repulsiveImpactParameter (m κ : ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  keplerNorm (keplerAngularMomentum m x y) / √(2 * m * keplerEnergy m (-κ) x y)

/-- Scattering angle of the repulsive Coulomb motion through `(x, y)`: the angle between the
incoming direction of motion `−u₋` and the outgoing direction `u₊`. -/
noncomputable def repulsiveScatteringAngle (m κ : ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  Real.arccos ((-repulsiveAsymptoteDirection m κ x y (-1)) ⬝ᵥ
    repulsiveAsymptoteDirection m κ x y 1)

/-- **Incoming and outgoing velocity directions (CM-12.12).** Along Newton's equation with the
repulsive Coulomb force `κ r/|r|³`, positive energy and nonzero angular momentum, the velocity
direction `v(t)/|v(t)|` tends to `−u₋` as `t → −∞` and to `u₊` as `t → +∞`, where `u₋`, `u₊`
are the incoming and outgoing asymptote directions of CM-12.11. -/
theorem repulsive_velocity_directions {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hE : 0 < keplerEnergy m (-κ) (r 0) (v 0))
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) :
    Tendsto (fun t => (keplerNorm (v t))⁻¹ • v t) atBot
        (𝓝 (-repulsiveAsymptoteDirection m κ (r 0) (v 0) (-1))) ∧
      Tendsto (fun t => (keplerNorm (v t))⁻¹ • v t) atTop
        (𝓝 (repulsiveAsymptoteDirection m κ (r 0) (v 0) 1)) := by
  sorry

/-- **The impact parameter from the motion (CM-12.13).** Along Newton's equation with the
repulsive Coulomb force, positive energy and nonzero angular momentum, the distance `|r × v|/|v|`
of the centre from the line of motion tends to `b = |L|/√(2 m E) > 0` as `t → −∞` and as
`t → +∞`. -/
theorem repulsive_impactParameter_limit {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hE : 0 < keplerEnergy m (-κ) (r 0) (v 0))
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) :
    0 < repulsiveImpactParameter m κ (r 0) (v 0) ∧
      Tendsto (fun t => keplerNorm (r t ⨯₃ v t) / keplerNorm (v t)) atBot
        (𝓝 (repulsiveImpactParameter m κ (r 0) (v 0))) ∧
      Tendsto (fun t => keplerNorm (r t ⨯₃ v t) / keplerNorm (v t)) atTop
        (𝓝 (repulsiveImpactParameter m κ (r 0) (v 0))) := by
  sorry

/-- **Rutherford scattering along the motion (CM-12.14).** Along Newton's equation with the
repulsive Coulomb force `κ r/|r|³`, positive energy `E` and nonzero angular momentum, let `θ` be
the angle between the incoming and outgoing velocity directions (CM-12.12) and `b` the impact
parameter (CM-12.13). Then `θ` is the deflection angle of the eccentricity `√(1 + (2Eb/κ)²)`,
`0 < θ < π`, `tan(θ/2) = κ/(2Eb)`, `b = (κ/2E) cot(θ/2)`, and the differential cross section of
the impact-parameter function `θ ↦ (κ/2E) cot(θ/2)` at `θ` is `(κ/(4E))²/sin⁴(θ/2)`. -/
theorem repulsive_rutherford_scattering {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hE : 0 < keplerEnergy m (-κ) (r 0) (v 0))
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) :
    repulsiveScatteringAngle m κ (r 0) (v 0) =
        deflectionAngle (√(1 + (2 * keplerEnergy m (-κ) (r 0) (v 0) *
          repulsiveImpactParameter m κ (r 0) (v 0) / κ) ^ 2)) ∧
      0 < repulsiveScatteringAngle m κ (r 0) (v 0) ∧
      repulsiveScatteringAngle m κ (r 0) (v 0) < π ∧
      tan (repulsiveScatteringAngle m κ (r 0) (v 0) / 2) =
        κ / (2 * keplerEnergy m (-κ) (r 0) (v 0) * repulsiveImpactParameter m κ (r 0) (v 0)) ∧
      impactParameter κ (keplerEnergy m (-κ) (r 0) (v 0))
          (repulsiveScatteringAngle m κ (r 0) (v 0)) =
        repulsiveImpactParameter m κ (r 0) (v 0) ∧
      differentialCrossSection (impactParameter κ (keplerEnergy m (-κ) (r 0) (v 0)))
          (repulsiveScatteringAngle m κ (r 0) (v 0)) =
        (κ / (4 * keplerEnergy m (-κ) (r 0) (v 0))) ^ 2 /
          sin (repulsiveScatteringAngle m κ (r 0) (v 0) / 2) ^ 4 := by
  sorry

end Coelestis.ClassicalMechanics
