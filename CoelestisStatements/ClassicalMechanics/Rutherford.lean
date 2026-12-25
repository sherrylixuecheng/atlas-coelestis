import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import CoelestisStatements.ClassicalMechanics.Kepler

/-!
# CM-12 · Rutherford scattering cross section for a repulsive Coulomb potential (statement)

**Theory.** A particle of mass `m` with energy `E > 0` comes in from infinity along a straight line
at perpendicular distance `b` (the impact parameter) from a fixed centre that repels it with the
Coulomb force `k r̂ / r²`, `k > 0` (for an α particle on a nucleus, `k = Z₁Z₂e²/(4πε₀)`). Its orbit is
one branch of a hyperbola with the centre at the outer focus, and the particle leaves along the
other asymptote, deflected by the scattering angle `θ`. Rutherford (1911) showed that
`tan(θ/2) = k / (2Eb)`, i.e. `b(θ) = (k/2E) cot(θ/2)`, and that the classical differential cross
section `dσ/dΩ = (b / sin θ) |db/dθ|` equals `(k/4E)² / sin⁴(θ/2)`.

**Setting and what is derived.** Real numbers only; everything is plane geometry and one-variable
calculus. The chain proved here is:
1. *Eccentricity from the impact parameter* (`coulombEccentricity_of_impactParameter`). The
   eccentricity of a Kepler/Coulomb orbit is `e = √(1 + 2EL²/(mk²))` (the energy relation of CM-01,
   proposition CM-01.10, written for either sign of `k` since only `k²` enters). With asymptotic
   speed `v`, `E = mv²/2` and angular momentum `L = mvb`, this is `e = √(1 + (2Eb/k)²)`.
2. *The repulsive branch and its asymptote* (`repulsiveOrbit_asymptote`). For `k > 0` the orbit in
   polar form about the force centre is `r(φ) = p / (e cos φ − 1)` with `p = L²/(mk) > 0`, `e > 1`,
   `φ` measured from the periapsis direction. On the principal branch `|φ| < φ∞`, where
   `φ∞ = arccos(1/e)`, it is positive and `r → ∞` as `φ → φ∞` from below.
3. *Deflection angle* (`tan_half_deflectionAngle`). The incoming and outgoing asymptotes are at
   `φ = ∓φ∞`, so the velocity turns by `θ = π − 2φ∞` (`deflectionAngle`); then `0 < θ < π` and
   `tan(θ/2) = k/(2Eb)`.
4. *b(θ) and its inverse* (`impactParameter_deflectionAngle`, `deflectionAngle_impactParameter`):
   `b = (k/2E) cot(θ/2)` is a bijection between `b > 0` and `θ ∈ (0, π)`.
5. *Derivative* (`hasDerivAt_impactParameter`): `db/dθ = −(k/4E) / sin²(θ/2)` on `(0, π)`.
6. *Rutherford cross section* (`rutherford_crossSection`): with `dσ/dΩ` defined for an impact
   parameter function `b` as `(b(θ)/sin θ) |b'(θ)|` (`differentialCrossSection`, the number of
   particles per unit solid angle for a uniform azimuthally symmetric beam of unit flux), it equals
   `(k/(4E))² / sin⁴(θ/2)`.

7. *The repulsive orbit from Newton's equation* (`repulsive_eccentricity_of_state`,
   `repulsive_orbit_of_state`, `repulsive_orbit_of_motion`, last section, which imports CM-01
   `Kepler`). The Laplace–Runge–Lenz vector `A` and the angular momentum `L` of CM-01 are conserved
   for either sign of the force constant, and `r · A = |L|² + mκ|r|` for `k = −κ`. Hence, with `φ`
   the angle from `A` to `r`, `e cos φ − 1 > 0` and `|r| = p/(e cos φ − 1)` at every time, with
   `p = |L|²/(mκ)` and `e = |A|/(mκ) = √(1 + 2EL²/(mκ²))`.

**Assumptions** (explicit hypotheses): `k > 0` (repulsive), `E > 0` (unbound), `b > 0`, and
`0 < θ < π` where the cross section is evaluated.

**Not derived here, and not covered.** Steps 2–3 start from the polar orbit equation and from the
eccentricity–energy relation as given geometry. Step 7 derives both from Newton's equation
`m r̈ = κ r/|r|³` (CM-01's `IsKeplerMotion` with force constant `k = −κ`) for trajectories with
nonzero angular momentum. Still not derived: that the incoming and outgoing velocity directions are
the asymptotes `φ = ∓φ∞` (the limits of the trajectory as `t → ±∞`), so the deflection angle of
step 3 remains the angle between the asymptotes by definition, and existence of solutions. Also not covered: the attractive Coulomb
case (same formula), the two-body reduction and the centre-of-mass to laboratory frame conversion,
screening, the total cross section (divergent), relativistic and quantum corrections (the quantum
Born and exact Coulomb results happen to coincide with this formula), and the actual counting
argument behind `dσ/dΩ` (it is taken as the definition).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ClassicalMechanics/Rutherford.lean` under the same names.
Catalogue id CM-12 (propositions CM-12.1 to CM-12.7).
-/

namespace Coelestis.ClassicalMechanics

open Real Filter Topology

/-- Eccentricity `e = √(1 + 2EL²/(mk²))` of a Kepler/Coulomb orbit of a particle of mass `m`, energy `E`
and angular momentum `L` in the potential `k/r` (CM-01.10). -/
noncomputable def coulombEccentricity (m k E L : ℝ) : ℝ := √(1 + 2 * E * L ^ 2 / (m * k ^ 2))

/-- Polar equation `r(φ) = p / (e cos φ − 1)` of the repulsive Coulomb orbit (`p = L²/(mk)`, `e > 1`),
with the force centre at the origin and `φ` measured from the periapsis direction. -/
noncomputable def repulsiveOrbitRadius (p e φ : ℝ) : ℝ := p / (e * cos φ - 1)

/-- Polar angle `φ∞ = arccos(1/e)` of the asymptotes of the hyperbola of eccentricity `e`. -/
noncomputable def asymptoteAngle (e : ℝ) : ℝ := arccos (1 / e)

/-- Scattering (deflection) angle `θ = π − 2φ∞` between the incoming and outgoing asymptotes. -/
noncomputable def deflectionAngle (e : ℝ) : ℝ := π - 2 * asymptoteAngle e

/-- Rutherford impact parameter `b(θ) = (k/2E) cot(θ/2)` as a function of the scattering angle. -/
noncomputable def impactParameter (k E θ : ℝ) : ℝ := k / (2 * E) * cot (θ / 2)

/-- Classical differential cross section `dσ/dΩ = (b(θ)/sin θ) |db/dθ|` of an impact-parameter
function `b`. -/
noncomputable def differentialCrossSection (b : ℝ → ℝ) (θ : ℝ) : ℝ := b θ / sin θ * |deriv b θ|

/-- **CM-12.1.** With `E = mv²/2` and `L = mvb`, the orbit eccentricity is `√(1 + (2Eb/k)²)`. -/
theorem coulombEccentricity_of_impactParameter (m k v b : ℝ) (hm : 0 < m) (hk : k ≠ 0) :
    coulombEccentricity m k (m * v ^ 2 / 2) (m * v * b) = √(1 + (2 * (m * v ^ 2 / 2) * b / k) ^ 2) := by
  sorry

/-- **CM-12.2.** The repulsive Coulomb orbit `r = p/(e cos φ − 1)` (`p > 0`, `e > 1`) is positive for
`|φ| < φ∞` and runs off to infinity as `φ → φ∞` from below. -/
theorem repulsiveOrbit_asymptote (p e : ℝ) (hp : 0 < p) (he : 1 < e) :
    (∀ φ, |φ| < asymptoteAngle e → 0 < repulsiveOrbitRadius p e φ) ∧
      Tendsto (repulsiveOrbitRadius p e) (𝓝[<] asymptoteAngle e) atTop := by
  sorry

/-- **CM-12.3. Rutherford deflection formula.** For `k, E, b > 0` the deflection angle of the orbit of
eccentricity `√(1 + (2Eb/k)²)` lies in `(0, π)` and `tan(θ/2) = k/(2Eb)`. -/
theorem tan_half_deflectionAngle (k E b : ℝ) (hk : 0 < k) (hE : 0 < E) (hb : 0 < b) :
    0 < deflectionAngle (√(1 + (2 * E * b / k) ^ 2)) ∧
      deflectionAngle (√(1 + (2 * E * b / k) ^ 2)) < π ∧
      tan (deflectionAngle (√(1 + (2 * E * b / k) ^ 2)) / 2) = k / (2 * E * b) := by
  sorry

/-- **CM-12.4.** The impact parameter is recovered from the deflection angle: `b = (k/2E) cot(θ/2)`. -/
theorem impactParameter_deflectionAngle (k E b : ℝ) (hk : 0 < k) (hE : 0 < E) (hb : 0 < b) :
    impactParameter k E (deflectionAngle (√(1 + (2 * E * b / k) ^ 2))) = b := by
  sorry

/-- **CM-12.5.** Every `θ ∈ (0, π)` is the deflection angle of the impact parameter `(k/2E) cot(θ/2)`. -/
theorem deflectionAngle_impactParameter (k E θ : ℝ) (hk : 0 < k) (hE : 0 < E)
    (hθ0 : 0 < θ) (hθπ : θ < π) :
    deflectionAngle (√(1 + (2 * E * impactParameter k E θ / k) ^ 2)) = θ := by
  sorry

/-- **CM-12.6.** On `(0, π)`, `db/dθ = −(k/(4E)) / sin²(θ/2)`. -/
theorem hasDerivAt_impactParameter (k E θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < π) :
    HasDerivAt (impactParameter k E) (-(k / (4 * E)) / sin (θ / 2) ^ 2) θ := by
  sorry

/-- **CM-12.7. Rutherford cross section.** For `k, E > 0` and `0 < θ < π`,
`dσ/dΩ = (k/(4E))² / sin⁴(θ/2)`. -/
theorem rutherford_crossSection (k E θ : ℝ) (hk : 0 < k) (hE : 0 < E) (hθ0 : 0 < θ) (hθπ : θ < π) :
    differentialCrossSection (impactParameter k E) θ = (k / (4 * E)) ^ 2 / sin (θ / 2) ^ 4 := by
  sorry

end Coelestis.ClassicalMechanics

/-!
## Step 7 · the repulsive orbit from Newton's equation

Reuses the Kepler problem of CM-01 with force constant `k = −κ` (`m v̇ = κ r/|r|³`).
Written by Claude Opus 5.5 medium (built and verified as
`ClassicalMechanics.CM12RepulsiveCoulombOrbit`, merged into this module on 2026-12-25).
-/

namespace Coelestis.ClassicalMechanics

open Matrix

/-- **Repulsive eccentricity from the state.** For `m, κ > 0` and `r ≠ 0`, the reduced length
`|A|/(m κ)` of the Laplace–Runge–Lenz vector for the repulsive force constant `−κ` is
`√(1 + 2 E L²/(m κ²))`. -/
theorem repulsive_eccentricity_of_state {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (x w : Fin 3 → ℝ) (hx : x ≠ 0) :
    keplerNorm (laplaceRungeLenz m (-κ) x w) / (m * κ) =
      coulombEccentricity m κ (keplerEnergy m (-κ) x w)
        (keplerNorm (keplerAngularMomentum m x w)) := by
  sorry


/-- **Repulsive conic from the state.** For a state with nonzero angular momentum and `φ` the
angle between `x` and `A`, `e cos φ − 1 > 0` and `|x| = p/(e cos φ − 1)`. -/
theorem repulsive_orbit_of_state {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (x w : Fin 3 → ℝ) (hx : x ≠ 0) (hL : keplerAngularMomentum m x w ≠ 0) (φ : ℝ)
    (hφ : x ⬝ᵥ laplaceRungeLenz m (-κ) x w =
      keplerNorm x * keplerNorm (laplaceRungeLenz m (-κ) x w) * Real.cos φ) :
    0 < keplerNorm (laplaceRungeLenz m (-κ) x w) / (m * κ) * Real.cos φ - 1 ∧
      keplerNorm x = repulsiveOrbitRadius
        (keplerNorm (keplerAngularMomentum m x w) ^ 2 / (m * κ))
        (keplerNorm (laplaceRungeLenz m (-κ) x w) / (m * κ)) φ := by
  sorry


/-- **Repulsive conic along Newton's equation.** Along a solution of `m v̇ = κ r/|r|³` with
nonzero angular momentum, at every time `|r| = p/(e cos φ − 1)` with `e cos φ > 1`, where `φ`
is the angle from the conserved Laplace–Runge–Lenz vector, `p = |L|²/(m κ)` and
`e = |A|/(m κ) = √(1 + 2 E L²/(m κ²))`. -/
theorem repulsive_orbit_of_motion {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) (t φ : ℝ)
    (hφ : r t ⬝ᵥ laplaceRungeLenz m (-κ) (r 0) (v 0) =
      keplerNorm (r t) * keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)) * Real.cos φ) :
    0 < keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)) / (m * κ) * Real.cos φ - 1 ∧
      keplerNorm (r t) = repulsiveOrbitRadius
        (keplerNorm (keplerAngularMomentum m (r 0) (v 0)) ^ 2 / (m * κ))
        (keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)) / (m * κ)) φ ∧
      keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)) / (m * κ) =
        coulombEccentricity m κ (keplerEnergy m (-κ) (r 0) (v 0))
          (keplerNorm (keplerAngularMomentum m (r 0) (v 0))) := by
  sorry


end Coelestis.ClassicalMechanics

/-!
## CM-12 · Escape and asymptotic directions of the repulsive Coulomb trajectory (CM-12.9)

**What changes against CM-12.8.** CM-12.8 shows that at every time the position lies on the
hyperbola `|r| = p/(e cos φ − 1)`. That the in- and outgoing directions are its asymptotes was
taken, not derived. Here, along Newton's equation with the repulsive force `κ r/|r|³` and
energy `E > 0`, the distance tends to infinity as `t → ±∞` and the cosine of the angle between
`r(t)` and the Laplace–Runge–Lenz vector `A` tends to `m κ/|A| = 1/e` in both limits.

**Proof sketch.** With `g = r · v`, Newton's equation and energy conservation give
`g' = |v|² + κ/(m|r|) = |v|²/2 + E/m ≥ E/m`. Two monotonicity arguments then give
`|r(t)|² ≥ |r(0)|² + 2 g(0) t + (E/m) t²`, which tends to infinity in both directions. The orbit
identity `r · A = |L|² + m κ |r|` gives `cos φ = (|L|²/|r| + m κ)/|A| → m κ/|A|`.

Not covered: which of the two asymptotes is the incoming one (the sign of `sin φ` at `±∞`,
from the monotone polar angle), hence the deflection angle as the angle between the limiting
velocities, and existence of trajectories.

Catalogue id: CM-12. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix Filter Topology Set

/-- Derivative of a dot product of two curves in `ℝ³`. -/
theorem rutherford_hasDerivAt_dot {a b : ℝ → Fin 3 → ℝ} {a' b' : Fin 3 → ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => a s ⬝ᵥ b s) (a' ⬝ᵥ b t + a t ⬝ᵥ b') t := by
  sorry

theorem rutherford_dot_self_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  sorry

theorem rutherford_keplerNorm_sq (x : Fin 3 → ℝ) : keplerNorm x ^ 2 = x ⬝ᵥ x := by
  sorry

/-- **Escape of repulsive Coulomb motion.** Along Newton's equation with the repulsive force
`κ r/|r|³` and positive energy, `|r|² ≥ |r(0)|² + 2 (r(0)·v(0)) t + (E/m) t²` at every time. -/
theorem repulsive_normSq_lower_bound {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v) (t : ℝ) :
    r 0 ⬝ᵥ r 0 + 2 * (r 0 ⬝ᵥ v 0) * t + keplerEnergy m (-κ) (r 0) (v 0) / m * t ^ 2 ≤
      r t ⬝ᵥ r t := by
  sorry

/-- **The repulsive trajectory escapes and approaches the asymptote cone (CM-12.9).** Along
Newton's equation with the repulsive Coulomb force `κ r/|r|³` and positive energy `E`, the
distance tends to infinity as `t → +∞` and as `t → −∞`, and the cosine of the angle between `r(t)`
and the conserved Laplace–Runge–Lenz vector `A` tends to `m κ/|A| = 1/e` in both limits. So the
incoming and outgoing directions lie on the asymptotes `cos φ = 1/e` of the hyperbola. -/
theorem repulsive_escape_asymptote {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hE : 0 < keplerEnergy m (-κ) (r 0) (v 0)) :
    Tendsto (fun t => keplerNorm (r t)) atTop atTop ∧
      Tendsto (fun t => keplerNorm (r t)) atBot atTop ∧
      Tendsto (fun t => r t ⬝ᵥ laplaceRungeLenz m (-κ) (r 0) (v 0) /
          (keplerNorm (r t) * keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)))) atTop
        (𝓝 (m * κ / keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)))) ∧
      Tendsto (fun t => r t ⬝ᵥ laplaceRungeLenz m (-κ) (r 0) (v 0) /
          (keplerNorm (r t) * keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)))) atBot
        (𝓝 (m * κ / keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)))) := by
  sorry

end Coelestis.ClassicalMechanics
