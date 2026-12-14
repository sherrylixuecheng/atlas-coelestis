import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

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

**Assumptions** (explicit hypotheses): `k > 0` (repulsive), `E > 0` (unbound), `b > 0`, and
`0 < θ < π` where the cross section is evaluated.

**Not derived here, and not covered.** That the trajectory of Newton's equation `m r̈ = k r/|r|³`
*is* the hyperbola `r = p/(e cos φ − 1)` with `e` and `p` as above: steps 2–3 start from the polar
orbit equation and from the eccentricity–energy relation, which are the content of CM-01 (proved
there for the attractive case; the repulsive case is the same algebra with `k < 0`, not yet stated
in Lean). This file deliberately does not import CM-01. Also not covered: the attractive Coulomb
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

