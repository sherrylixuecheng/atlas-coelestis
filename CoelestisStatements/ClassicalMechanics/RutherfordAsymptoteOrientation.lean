import CoelestisStatements.ClassicalMechanics.Rutherford

/-!
# CM-12 · Orientation of the asymptotes of repulsive Coulomb motion (statement)

**What changes against CM-12.9.** CM-12.9 shows that along Newton's equation with the
repulsive Coulomb force `κ r/|r|³` and positive energy the distance diverges as `t → ±∞` and the
cosine of the angle `φ` between `r(t)` and the Laplace–Runge–Lenz vector `A` tends to `1/e`.
Which of the two asymptotes `φ = ±arccos(1/e)` is incoming and which outgoing was taken, and the
deflection angle was the angle between the asymptotes by definition. Here both are derived.

**Setting.** Mass `m > 0`, force constant `κ > 0`, a global solution of `m v̇ = κ r/|r|³`
(CM-01 `IsKeplerMotion m (−κ)`), conserved angular momentum `L ≠ 0`, Laplace–Runge–Lenz vector
`A`, energy `E > 0`, eccentricity `e = |A|/(m κ)`. In the orbital plane take the orthonormal pair
`Â = A/|A|` and `ŵ = (L × A)/|L × A|`.

**Results.**
* CM-12.10: the transverse coordinate `r · (L × A)/|r|` (that is `|L||A| sin φ`) is strictly
  increasing in time, for every repulsive motion with `L ≠ 0`; the polar angle measured from `A`
  increases monotonically.
* CM-12.11: with `E > 0`, the unit direction `r(t)/|r(t)|` tends to
  `u₋ = (1/e) Â − √(1 − 1/e²) ŵ` as `t → −∞` and to `u₊ = (1/e) Â + √(1 − 1/e²) ŵ` as `t → +∞`,
  and the angle between the incoming direction of motion `−u₋` and the outgoing direction `u₊`
  is `arccos(−u₋ · u₊) = π − 2 arccos(1/e)`, the deflection angle of CM-12.3.

**Proof sketch.** With `w = L × A` the Binet–Cauchy identity and `r × v = L/m`, `r · L = 0`
give `|r|²(v · w) − (r · w)(r · v) = (r · A)|L|²/m`, and the orbit identity
`r · A = |L|² + m κ |r| > 0`, so the derivative of `r · w/|r|` is positive. Because `A`, `w`, `L`
are orthogonal with `|w| = |L||A|`, every vector of the orbital plane decomposes along `Â` and
`ŵ`; hence `C² + S² = 1` for the two direction cosines `C`, `S`. The monotone bounded `S` has
limits at `±∞`, their squares are `1 − 1/e²` by CM-12.9, and strict monotonicity separates them,
so they are `∓√(1 − 1/e²)`.

Not covered: the limits of the velocity direction (the angle here is between the asymptotic
position directions, the asymptotes of the orbit), existence of trajectories, and the
identification of `dσ/dΩ`, which stays the definition of CM-12.7.

Catalogue id: CM-12. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix Filter Topology Set

/-- Unit vector along the asymptote of the repulsive Coulomb orbit through the state `(x, y)`
(position, velocity) for force constant `κ`: `(1/e) Â + σ √(1 − 1/e²) ŵ`, with `Â = A/|A|`,
`ŵ = (L × A)/|L × A|` and `1/e = m κ/|A|`. The choice `σ = −1` is the incoming asymptote and
`σ = 1` the outgoing one. -/
noncomputable def repulsiveAsymptoteDirection (m κ : ℝ) (x y : Fin 3 → ℝ) (σ : ℝ) :
    Fin 3 → ℝ :=
  (m * κ / keplerNorm (laplaceRungeLenz m (-κ) x y)) •
      ((keplerNorm (laplaceRungeLenz m (-κ) x y))⁻¹ • laplaceRungeLenz m (-κ) x y) +
    (σ * √(1 - (m * κ / keplerNorm (laplaceRungeLenz m (-κ) x y)) ^ 2)) •
      ((keplerNorm (keplerAngularMomentum m x y ⨯₃ laplaceRungeLenz m (-κ) x y))⁻¹ •
        (keplerAngularMomentum m x y ⨯₃ laplaceRungeLenz m (-κ) x y))

/-- **The polar angle from `A` increases (CM-12.10).** Along Newton's equation with the
repulsive Coulomb force `κ r/|r|³` and nonzero angular momentum `L`, the transverse coordinate
`r(t) · (L × A)/|r(t)|` is strictly increasing in time. -/
theorem repulsive_transverse_strictMono {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) :
    StrictMono (fun t => r t ⬝ᵥ (keplerAngularMomentum m (r 0) (v 0) ⨯₃
      laplaceRungeLenz m (-κ) (r 0) (v 0)) / keplerNorm (r t)) := by
  sorry

/-- **Incoming and outgoing asymptotes and the deflection angle (CM-12.11).** Along Newton's
equation with the repulsive Coulomb force `κ r/|r|³`, positive energy and nonzero angular
momentum, the direction `r(t)/|r(t)|` tends to the incoming asymptote
`u₋ = (1/e) Â − √(1 − 1/e²) ŵ` as `t → −∞` and to the outgoing asymptote
`u₊ = (1/e) Â + √(1 − 1/e²) ŵ` as `t → +∞`, and the angle between the incoming direction of
motion `−u₋` and `u₊` is the deflection angle `π − 2 arccos(1/e)`, `e = |A|/(m κ)`. -/
theorem repulsive_asymptote_directions {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hE : 0 < keplerEnergy m (-κ) (r 0) (v 0))
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) :
    Tendsto (fun t => (keplerNorm (r t))⁻¹ • r t) atBot
        (𝓝 (repulsiveAsymptoteDirection m κ (r 0) (v 0) (-1))) ∧
      Tendsto (fun t => (keplerNorm (r t))⁻¹ • r t) atTop
        (𝓝 (repulsiveAsymptoteDirection m κ (r 0) (v 0) 1)) ∧
      Real.arccos (-(repulsiveAsymptoteDirection m κ (r 0) (v 0) (-1) ⬝ᵥ
          repulsiveAsymptoteDirection m κ (r 0) (v 0) 1)) =
        deflectionAngle (keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)) / (m * κ)) := by
  sorry

end Coelestis.ClassicalMechanics
