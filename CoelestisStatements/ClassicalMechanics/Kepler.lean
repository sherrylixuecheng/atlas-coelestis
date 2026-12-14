import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# CM-01 · Kepler problem: conservation laws, conic orbits and the Laplace–Runge–Lenz vector (statement)

**Theory.** A particle of mass `m > 0` moves under the attractive inverse-square central force
`F = -k r / |r|³` (`k > 0`; potential `V = -k / |r|`), the Kepler problem of planetary motion
(and, with `k = Z e² / 4πε₀`, the classical hydrogen atom). Besides the energy
`E = m|v|²/2 - k/|r|`, the motion conserves the angular momentum `L = r × p` (`p = m v`) and the
Laplace–Runge–Lenz vector `A = p × L - m k r̂`. Dotting `A` with `r` gives the orbit equation
`r · A = |L|² - m k |r|`, so with `θ` the angle between `r` and the fixed vector `A`,
`|r| (m k + |A| cos θ) = |L|²`, i.e. `|r| = (|L|² / (m k)) / (1 + e cos θ)` with eccentricity
`e = |A| / (m k)`: the orbit is a conic section with a focus at the centre of force (Kepler's
first law, extended to parabolas and hyperbolas). `A` lies in the orbital plane `r · L = 0` and
points to the pericentre; `e² = 1 + 2 E |L|² / (m k²)`, so for `L ≠ 0` the orbit is an ellipse
(`e < 1`) exactly when `E < 0`. The areal velocity `|r × v| / 2 = |L| / (2 m)` is constant
(Kepler's second law, in differential form).

**Setting.** Finite-dimensional: vectors of `ℝ³` as `Fin 3 → ℝ`, Mathlib's cross product `⨯₃`
and dot product `⬝ᵥ`; `keplerNorm x = √(x ⬝ᵥ x)` is the Euclidean length. A trajectory is a pair
of functions `r, v : ℝ → ℝ³` defined for all times with `HasDerivAt` hypotheses (`ṙ = v`,
`m v̇ = -k r/|r|³`) and `r t ≠ 0` for all `t` (structure `IsKeplerMotion`). Conserved quantities
are compared with their values at `t = 0`. The angle `θ` enters through the hypothesis
`r · A = |r| |A| cos θ` (it is the polar angle in the orbital plane measured from the pericentre
direction; any `θ` works when `A = 0`).

**Assumptions** (explicit hypotheses): `0 < m` where the force law is divided by `m`; `0 < k` and
`L ≠ 0` for the polar form and the eccentricity statements. Angular-momentum conservation and the
orbit identity `r · A = |L|² - m k |r|` hold with no sign assumptions. The existence of solutions
for given initial data is not asserted; the hypotheses are satisfied, e.g., by circular orbits
(see the test file).

**Not covered.** Kepler's third law `T² = 4π² m a³ / k` (no period or semi-major axis is
defined here); the integrated form of the second law (equal areas swept in equal times as an
integral of the areal velocity — immediate from the constant rate, but not stated); the
time dependence along the orbit (Kepler's equation, which the vendored stoodfast-lean and physlib
treat separately); collision orbits (`L = 0`, radial motion through the centre); the two-body
reduction to a fixed centre (reduced mass); the quantum Laplace–Runge–Lenz vector
(physlib `QuantumMechanics.Hydrogen.LaplaceRungeLenzVector`).

**Proof sketch.** Differentiate componentwise: `L̇ = v × p + r × ṗ = 0` because `ṗ ∥ r`;
`Ȧ = ṗ × L - m k d(r̂)/dt = 0` by the vector triple product and `d|r|/dt = r · v / |r|`, using
`|r|² = r · r`; `Ė = 0` likewise. The orbit equation and `|A|² = m²k² + 2 m E |L|²` are algebraic
identities at each instant (`r · (p × L) = L · L`, `p ⊥ L`); conservation then fixes `A` and `L`
along the motion, and dividing by `m k (1 + e cos θ) > 0` gives the polar form.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ClassicalMechanics/Kepler.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id CM-01
(propositions CM-01.1–CM-01.12).
-/

namespace Coelestis.ClassicalMechanics

open Matrix

/-- Euclidean length `|x| = √(x · x)` of a vector of `ℝ³` (`Fin 3 → ℝ` carries the sup norm in
Mathlib, so the Euclidean length is written out). -/
noncomputable def keplerNorm (x : Fin 3 → ℝ) : ℝ := √(x ⬝ᵥ x)

/-- Angular momentum `L = r × p` about the centre of force, with momentum `p = m v`. -/
def keplerAngularMomentum (m : ℝ) (r v : Fin 3 → ℝ) : Fin 3 → ℝ := r ⨯₃ (m • v)

/-- Laplace–Runge–Lenz vector `A = p × L - m k r̂`, with `p = m v`, `L = r × p`, `r̂ = r / |r|`. -/
noncomputable def laplaceRungeLenz (m k : ℝ) (r v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (m • v) ⨯₃ keplerAngularMomentum m r v - (m * k / keplerNorm r) • r

/-- Total energy `E = m |v|² / 2 - k / |r|` in the potential `V(r) = -k / |r|`. -/
noncomputable def keplerEnergy (m k : ℝ) (r v : Fin 3 → ℝ) : ℝ :=
  m * (v ⬝ᵥ v) / 2 - k / keplerNorm r

/-- A Kepler motion of a particle of mass `m` under the central force `F = -k r / |r|³`, defined
for all times: the position `r t` never hits the centre, `ṙ = v` and `m v̇ = -k r / |r|³`
(written `v̇ = -(k / (m |r|³)) r`). -/
structure IsKeplerMotion (m k : ℝ) (r v : ℝ → Fin 3 → ℝ) : Prop where
  /-- The particle never reaches the centre of force. -/
  ne_zero : ∀ t, r t ≠ 0
  /-- The velocity is the time derivative of the position. -/
  hasDerivAt_pos : ∀ t, HasDerivAt r (v t) t
  /-- Newton's second law with the inverse-square central force. -/
  hasDerivAt_vel : ∀ t, HasDerivAt v (-(k / (m * keplerNorm (r t) ^ 3)) • r t) t

/-! ### Conservation laws -/

/-- **Conservation of angular momentum.** Along a Kepler motion, `L = r × p` is constant. -/
theorem kepler_angularMomentum_const {m k : ℝ} {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    keplerAngularMomentum m (r t) (v t) = keplerAngularMomentum m (r 0) (v 0) := by
  sorry

/-- **Conservation of the Laplace–Runge–Lenz vector.** For `m > 0`, along a Kepler motion
`A = p × L - m k r̂` is constant. -/
theorem kepler_laplaceRungeLenz_const {m k : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    laplaceRungeLenz m k (r t) (v t) = laplaceRungeLenz m k (r 0) (v 0) := by
  sorry

/-- **Conservation of energy.** For `m > 0`, along a Kepler motion
`E = m |v|² / 2 - k / |r|` is constant. -/
theorem kepler_energy_const {m k : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    keplerEnergy m k (r t) (v t) = keplerEnergy m k (r 0) (v 0) := by
  sorry

/-! ### Geometry of the orbit -/

/-- **The orbit is planar.** The position stays in the plane through the centre orthogonal to the
(constant) angular momentum: `r(t) · L = 0`. -/
theorem kepler_position_dot_angularMomentum {m k : ℝ} {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    r t ⬝ᵥ keplerAngularMomentum m (r 0) (v 0) = 0 := by
  sorry

/-- **`A` lies in the orbital plane:** `A · L = 0` for every position and velocity. -/
theorem laplaceRungeLenz_dot_angularMomentum (m k : ℝ) (r v : Fin 3 → ℝ) :
    laplaceRungeLenz m k r v ⬝ᵥ keplerAngularMomentum m r v = 0 := by
  sorry

/-- **Orbit identity.** For every position and velocity, `r · A = |L|² - m k |r|`. -/
theorem position_dot_laplaceRungeLenz (m k : ℝ) (r v : Fin 3 → ℝ) :
    r ⬝ᵥ laplaceRungeLenz m k r v =
      keplerNorm (keplerAngularMomentum m r v) ^ 2 - m * k * keplerNorm r := by
  sorry

/-- **Length of the Laplace–Runge–Lenz vector.** For `m ≠ 0` and `r ≠ 0`,
`|A|² = (m k)² + 2 m E |L|²`. -/
theorem laplaceRungeLenz_normSq (m k : ℝ) (hm : m ≠ 0) (r v : Fin 3 → ℝ) (h0 : r ≠ 0) :
    keplerNorm (laplaceRungeLenz m k r v) ^ 2 =
      (m * k) ^ 2 + 2 * m * keplerEnergy m k r v * keplerNorm (keplerAngularMomentum m r v) ^ 2 := by
  sorry

/-! ### Kepler's laws -/

/-- **Conic orbit equation.** Along a Kepler motion with `m > 0`, if `θ` is the angle between
`r(t)` and the constant vector `A` (`r · A = |r| |A| cos θ`), then
`|r| (m k + |A| cos θ) = |L|²`. -/
theorem kepler_orbit_conic {m k : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t θ : ℝ)
    (hθ : r t ⬝ᵥ laplaceRungeLenz m k (r 0) (v 0) =
      keplerNorm (r t) * keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) * Real.cos θ) :
    keplerNorm (r t) * (m * k + keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) * Real.cos θ) =
      keplerNorm (keplerAngularMomentum m (r 0) (v 0)) ^ 2 := by
  sorry

/-- **Kepler's first law (polar form).** For `m, k > 0` and nonzero angular momentum, with `θ`
the angle between `r(t)` and `A` and eccentricity `e = |A| / (m k)`: `1 + e cos θ > 0` and
`|r| = (|L|² / (m k)) / (1 + e cos θ)`, a conic with a focus at the centre of force. -/
theorem kepler_orbit_polar {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) (t θ : ℝ)
    (hθ : r t ⬝ᵥ laplaceRungeLenz m k (r 0) (v 0) =
      keplerNorm (r t) * keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) * Real.cos θ) :
    0 < 1 + keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) / (m * k) * Real.cos θ ∧
    keplerNorm (r t) = (keplerNorm (keplerAngularMomentum m (r 0) (v 0)) ^ 2 / (m * k)) /
      (1 + keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) / (m * k) * Real.cos θ) := by
  sorry

/-- **Eccentricity and energy.** For `m, k > 0`, the eccentricity `e = |A| / (m k)` satisfies
`e² = 1 + 2 E |L|² / (m k²)`. -/
theorem kepler_eccentricity_sq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) :
    (keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) / (m * k)) ^ 2 =
      1 + 2 * keplerEnergy m k (r 0) (v 0) * keplerNorm (keplerAngularMomentum m (r 0) (v 0)) ^ 2 /
        (m * k ^ 2) := by
  sorry

/-- **Bound orbits are ellipses.** For `m, k > 0` and nonzero angular momentum, the eccentricity
is below `1` (an ellipse, or a circle when `A = 0`) exactly when the energy is negative. -/
theorem kepler_eccentricity_lt_one_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m k r v)
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) :
    keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) / (m * k) < 1 ↔
      keplerEnergy m k (r 0) (v 0) < 0 := by
  sorry

/-- **Kepler's second law (differential form).** For `m > 0`, the areal velocity
`|r × v| / 2` is constant along a Kepler motion and equals `|L| / (2 m)`. -/
theorem kepler_arealVelocity_const {m k : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    keplerNorm (r t ⨯₃ v t) / 2 = keplerNorm (keplerAngularMomentum m (r 0) (v 0)) / (2 * m) := by
  sorry

end Coelestis.ClassicalMechanics
