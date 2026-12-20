import CoelestisStatements.ClassicalMechanics.Kepler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CM-01 extension · Kepler's third law for a bound Kepler orbit (statement)

**Theory.** For a bound orbit of the Kepler problem (`k > 0`, `m > 0`, `L ≠ 0`, energy `E < 0`, so
eccentricity `e < 1`), the semi-major axis is `a = -k / (2E)` and the time `T` of one full
revolution satisfies `T² = 4π² m a³ / k`, equivalently `T = 2π √(m a³ / k)` (Kepler's third law
for a particle about a fixed centre of force; with `k = G M m` this reads `T² = 4π² a³ / (G M)`).
As a separate result the file evaluates the integral behind it:
`∫₀^{2π} dφ / (1 + e cos φ)² = 2π / (1 - e²)^{3/2}` for `0 ≤ e < 1`.

**Setting.** That of CM-01 (`Coelestis.ClassicalMechanics.Kepler`): a trajectory `r, v : ℝ → ℝ³`
with `IsKeplerMotion m k r v`, conserved angular momentum `L`, Laplace–Runge–Lenz vector `A` and
energy `E`, all evaluated at `t = 0`.

**What "one full revolution" means here (fixed reading).** A function `θ : ℝ → ℝ` is a continuous
polar angle of the particle in the orbital plane, measured from the pericentre direction `A` and
increasing in the sense of `L`. This is encoded by two hypotheses:
* `hAngle`: `r(t) · A = |r(t)| |A| cos θ(t)` for all `t` (the angle between `r(t)` and `A`, as in
  CM-01's `kepler_orbit_polar`; when `A = 0`, a circular orbit, it constrains nothing);
* `hAngularSpeed`: `θ` is differentiable with `θ'(t) = |r(t) × v(t)| / |r(t)|²`, the kinematic
  angular speed of the position vector (no dynamics is assumed in this hypothesis).
A time `T` is the duration of one full revolution starting at `t₀` when
`θ(t₀ + T) = θ(t₀) + 2π` (hypothesis `hTurn`). Positivity of `T` is proved, not assumed.

**Assumptions** (explicit hypotheses): `0 < m`, `0 < k`, `L ≠ 0`, `E < 0`, `IsKeplerMotion`,
`hAngle`, `hAngularSpeed`, `hTurn`.

**Proof sketch.** CM-01 gives the polar orbit `|r| = p / (1 + e cos θ)`, `p = |L|²/(m k)`, the
areal velocity `|r × v| = |L| / m`, `e² = 1 + 2 E |L|²/(m k²)` and `e < 1`. Hence
`θ' = (|L|/m) (1 + e cos θ)² / p²`. An explicit global primitive `G` of `1/(1 + e cos φ)²`,
built from the eccentric-anomaly function `φ - 2 arctan(β sin φ / (1 + β cos φ))` with
`β = e / (1 + √(1 - e²))` and the derivative of `sin φ / (1 + e cos φ)`, satisfies
`G(φ + 2π) = G(φ) + 2π / (1 - e²)^{3/2}`. Then `G(θ(t)) - (|L| / (m p²)) t` has derivative
zero, so `(|L| / (m p²)) T = 2π / (1 - e²)^{3/2}`; with `1 - e² = -2 E |L|²/(m k²)` this is the
third law.

**Not covered.** That `T` is the least period of the trajectory, or that `(r, v)` itself recurs
after `T` (a different reading of "period": time-periodicity of the state rather than one turn
of the polar angle); the existence of a polar angle `θ` with the two hypotheses for a given motion
(it is assumed, not constructed); Kepler's equation for the time dependence along the orbit; the
two-body problem with reduced mass; unbound (parabolic and hyperbolic) orbits.

Catalogue id: CM-63 (extension of CM-01). Written by Claude Opus 5.5 medium.
Proofs in `Coelestis/ClassicalMechanics/KeplerThirdLaw.lean`.
-/

namespace Coelestis.ClassicalMechanics

open Matrix

/-- Semi-major axis `a = -k / (2 E)` of a bound Kepler orbit with energy `E < 0`. -/
noncomputable def keplerSemiMajorAxis (k E : ℝ) : ℝ := -k / (2 * E)

/-- **The orbit integral.** For `0 ≤ e < 1`,
`∫₀^{2π} dφ / (1 + e cos φ)² = 2π / (1 - e²)^{3/2}` (written with `√(1 - e²)³`). -/
theorem integral_inv_one_add_mul_cos_sq {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, 1 / (1 + e * Real.cos φ) ^ 2 =
      2 * Real.pi / √(1 - e ^ 2) ^ 3 := by
  sorry

/-- **Kepler's third law.** For a bound Kepler orbit (`m, k > 0`, `L ≠ 0`, `E < 0`), let `θ` be a
continuous polar angle in the orbital plane measured from the pericentre direction `A`
(`r · A = |r| |A| cos θ`) and turning with the angular speed `θ' = |r × v| / |r|²` of the
position vector. If `θ` advances by `2π` between `t₀` and `t₀ + T`, then
`T² = 4π² m a³ / k` with semi-major axis `a = -k / (2E)`. -/
theorem kepler_third_law {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0)
    (hBound : keplerEnergy m k (r 0) (v 0) < 0) (θ : ℝ → ℝ)
    (hAngle : ∀ t, r t ⬝ᵥ laplaceRungeLenz m k (r 0) (v 0) =
      keplerNorm (r t) * keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) * Real.cos (θ t))
    (hAngularSpeed : ∀ t, HasDerivAt θ (keplerNorm (r t ⨯₃ v t) / keplerNorm (r t) ^ 2) t)
    (t₀ T : ℝ) (hTurn : θ (t₀ + T) = θ t₀ + 2 * Real.pi) :
    T ^ 2 = 4 * Real.pi ^ 2 * m * keplerSemiMajorAxis k (keplerEnergy m k (r 0) (v 0)) ^ 3 / k := by
  sorry

/-- **Kepler's third law (period form).** Under the hypotheses of `kepler_third_law`, the time of
one revolution is `T = 2π √(m a³ / k)`, with `a = -k / (2E)`. -/
theorem kepler_period_eq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0)
    (hBound : keplerEnergy m k (r 0) (v 0) < 0) (θ : ℝ → ℝ)
    (hAngle : ∀ t, r t ⬝ᵥ laplaceRungeLenz m k (r 0) (v 0) =
      keplerNorm (r t) * keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) * Real.cos (θ t))
    (hAngularSpeed : ∀ t, HasDerivAt θ (keplerNorm (r t ⨯₃ v t) / keplerNorm (r t) ^ 2) t)
    (t₀ T : ℝ) (hTurn : θ (t₀ + T) = θ t₀ + 2 * Real.pi) :
    T = 2 * Real.pi *
      √(m * keplerSemiMajorAxis k (keplerEnergy m k (r 0) (v 0)) ^ 3 / k) := by
  sorry

end Coelestis.ClassicalMechanics
