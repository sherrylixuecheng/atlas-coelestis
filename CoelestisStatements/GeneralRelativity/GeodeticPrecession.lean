import CoelestisStatements.GeneralRelativity.FermiWalker
import CoelestisStatements.GeneralRelativity.KillingOrbits

/-!
# Geodetic (de Sitter) precession of a gyroscope on a circular Schwarzschild orbit

A gyroscope carried on a freely falling orbit keeps its spin `S` Fermi–Walker transported, and
on a geodesic this is parallel transport. On a circular equatorial orbit of the Schwarzschild
metric the spin, read in the comoving frame (radial direction, direction of motion), turns
backwards at the proper-time rate `ω = √(M/r³)` while the radial direction turns forwards by
`2π` per orbit. One orbit takes proper time `2π√(1 − 3M/r)/ω`, so relative to the radial
direction the spin turns by `2π√(1 − 3M/r)`. After a complete orbit it is therefore rotated, in
the sense of the orbit, by the geodetic precession angle
`δ = 2π(1 − √(1 − 3M/r)) = 3πM/r + O((M/r)²)`.

**Setting.** Units `G = c = 1`. Lightlike's Schwarzschild metric `schMetric M`
`= diag(−(1−2M/r), (1−2M/r)⁻¹, r², r² sin²θ)` in coordinates `(t, r, θ, φ)` (GR-07), its
Christoffel symbols `christoffel_sch`, and GR-24's covariant derivative along a curve and
Fermi–Walker transport `IsFermiWalkerTransported`. Assumptions, all explicit hypotheses:
`0 < M` (`hM`) and `3M < r` (`hr`, outside the photon sphere, where timelike circular orbits
exist by GR-49.8). The orbit is `circularOrbit M r τ = (τ/k, r, π/2, ωτ/k)` in proper time `τ`,
with `ω = geodeticOmega M r = √(M/r³)` and `k = geodeticLapse M r = √(1 − 3M/r)`. The spin
field `V` is differentiable in every component and Fermi–Walker transported along the orbit for
all `τ ∈ ℝ`, and `V(0)` is orthogonal to the four-velocity (`hOrth`).

The comoving frame components are `spinRadial M r v = √(r/(r−2M)) v^r` and
`spinAzimuthal M r v = √(r/(r−2M)) ((r−3M)/k) v^φ`; `geodetic_spin_norm` shows that for `v`
orthogonal to the four-velocity `g(v, v) = spinRadial² + (r v^θ)² + spinAzimuthal²`, so these
are components along unit vectors of an orthonormal spatial frame.

**Results.**
* `circularOrbit_mem_schU`, `circularOrbit_accel_eq_zero`, `circularOrbit_unit`: the orbit lies
  in the exterior chart, is a geodesic (`D_τ u = 0`, from the Christoffel symbols) and is
  parametrised by proper time (`g(u, u) = −1`).
* `circularOrbit_angularVelocity`: `dφ/dτ = ω dt/dτ` and `ω² = M/r³` (coordinate angular
  velocity, Kepler's law in Schwarzschild time).
* `circularOrbit_effectivePotential` (link to GR-49): its Killing charges `E`, `L` make `r` a
  critical point of `V₁` with `E² = V₁(r)`.
* `geodeticSpin_isFermiWalkerTransported`: the explicit rotating field `geodeticSpin` solves the
  transport equation.
* `geodetic_spin_rotation`: every transported spin orthogonal to `u` has
  `(spinRadial, spinAzimuthal)(τ)` equal to the initial pair rotated by `−ωτ`, and constant
  `V^θ`. Proved by the uniqueness of Fermi–Walker transport (GR-24.4).
* `circularOrbit_period`, `geodetic_precession_per_orbit`: after the proper time
  `geodeticOrbitalPeriod M r = 2πk/ω` the angle `φ` has advanced by `2π`, and the frame pair is
  the initial pair rotated by `+δ`, `δ = geodeticPrecessionAngle M r = 2π(1 − k)`.
* `geodeticPrecessionAngle_bounds`: `0 < δ` and `3πM/r ≤ δ ≤ 3πM/r + 9πM²/r²`.

**Proof sketch.** In the equatorial plane the nonzero symbols met along the orbit are
`Γ^t_{tr} = M/(r(r−2M))`, `Γ^r_{tt} = M(r−2M)/r³`, `Γ^r_{φφ} = −(r−2M)`, `Γ^φ_{rφ} = 1/r`
(`Γ^θ_{φφ}` and `Γ^φ_{θφ}` vanish at `θ = π/2`). The radial geodesic equation is
`(r−2M)(M ṫ²/r³ − φ̇²) = 0`, i.e. `φ̇ = ω ṫ`, and the normalisation gives `ṫ = 1/k`. The
transport equations are `Ṡ^t + Γ^t_{tr} ṫ S^r = 0`, `Ṡ^r + Γ^r_{tt} ṫ S^t + Γ^r_{φφ} φ̇ S^φ = 0`,
`Ṡ^θ = 0`, `Ṡ^φ + φ̇ S^r / r = 0`; with `S^t = r³ω S^φ/(r−2M)` (orthogonality) they reduce to
`Ṡ^r = (ω(r−3M)/k) S^φ`, `Ṡ^φ = −(ω/(kr)) S^r`, a rotation at rate `ω`. The explicit solution
is checked component by component; uniqueness identifies any transported spin with it.
The relations `k² r = r − 3M` and `ω² r³ = M` close the algebra.

**Not covered.** Only the equatorial circular geodesic in Schwarzschild coordinates; no Kerr
(frame dragging, Lense–Thirring), no eccentric or inclined orbits, no Thomas precession of
accelerated orbits, no coordinate-independent statement. The angle is the exact one per orbit;
the expansion is given only as the two-sided bound above. Existence of transported fields with
arbitrary initial data is shown only for initial data orthogonal to `u` (via the explicit
solution). The orbit is parametrised so that `t = φ = 0` at `τ = 0`.

Catalogue id: GR-65 (extension of GR-24). Written by Claude Opus 5.5 medium.
Sources to be checked.
-/

open Lightlike Set Real
open scoped ContDiff

noncomputable section

namespace Coelestis.GeneralRelativity

/-! ## The orbit and the comoving frame -/

/-- `ω = √(M/r³)`: the coordinate angular velocity `dφ/dt` of the circular orbit, which is also
the proper-time rotation rate of the spin in the comoving frame. -/
def geodeticOmega (M r : ℝ) : ℝ := Real.sqrt (M / r ^ 3)

/-- `k = √(1 − 3M/r) = dτ/dt` on the circular orbit. -/
def geodeticLapse (M r : ℝ) : ℝ := Real.sqrt (1 - 3 * M / r)

/-- The circular equatorial orbit `τ ↦ (τ/k, r, π/2, ωτ/k)` in Schwarzschild coordinates
`(t, r, θ, φ)`, parametrised by proper time. -/
def circularOrbit (M r : ℝ) (τ : ℝ) : Fin 4 → ℝ :=
  ![τ / geodeticLapse M r, r, π / 2, geodeticOmega M r * τ / geodeticLapse M r]

/-- Component of `v` along the unit radial vector `√(1 − 2M/r) ∂_r`. -/
def spinRadial (M r : ℝ) (v : Fin 4 → ℝ) : ℝ := Real.sqrt (r / (r - 2 * M)) * v 1

/-- Component of `v` along the unit vector of the comoving frame in the direction of motion,
written through `v^φ` (valid for `v` orthogonal to the four-velocity; see
`geodetic_spin_norm`). -/
def spinAzimuthal (M r : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (r / (r - 2 * M)) * ((r - 3 * M) / geodeticLapse M r) * v 3

/-- Proper time of one revolution, `2πk/ω` (`φ` advances by `2π`). -/
def geodeticOrbitalPeriod (M r : ℝ) : ℝ := 2 * π * geodeticLapse M r / geodeticOmega M r

/-- The geodetic precession angle per orbit, `δ = 2π(1 − √(1 − 3M/r))`. -/
def geodeticPrecessionAngle (M r : ℝ) : ℝ := 2 * π * (1 - geodeticLapse M r)

/-- The explicit transported spin with initial frame data `(A, B)` (up to the factor
`√(r/(r−2M))`) and `V^θ = C`:
`S^r = A cos ωτ + B sin ωτ`, `S^φ = k (B cos ωτ − A sin ωτ)/(r − 3M)`, `S^t = r³ω S^φ/(r − 2M)`. -/
def geodeticSpin (M r A B C : ℝ) (τ : ℝ) : Fin 4 → ℝ :=
  ![r ^ 3 * geodeticOmega M r / (r - 2 * M) *
      (geodeticLapse M r * (B * cos (geodeticOmega M r * τ) - A * sin (geodeticOmega M r * τ)) /
        (r - 3 * M)),
    A * cos (geodeticOmega M r * τ) + B * sin (geodeticOmega M r * τ),
    C,
    geodeticLapse M r * (B * cos (geodeticOmega M r * τ) - A * sin (geodeticOmega M r * τ)) /
      (r - 3 * M)]

/-! ## Elementary facts -/

/-- The orbit lies in the exterior Schwarzschild chart `r > 2M`, `0 < θ < π`. -/
theorem circularOrbit_mem_schU {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    circularOrbit M r τ ∈ schU M := by
  sorry

/-! ## The circular orbit is a unit-speed geodesic -/

/-- The circular orbit is a geodesic: its covariant acceleration vanishes. -/
theorem circularOrbit_accel_eq_zero {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    worldlineAccel (schMetric M) (circularOrbit M r) τ = 0 := by
  sorry

/-- The orbit is parametrised by proper time: `g(u, u) = −1`. -/
theorem circularOrbit_unit {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    metricInner (schMetric M) (circularOrbit M r τ) (worldlineVelocity (circularOrbit M r) τ)
      (worldlineVelocity (circularOrbit M r) τ) = -1 := by
  sorry

/-- The coordinate angular velocity is `dφ/dt = ω`, with `ω² = M/r³`. -/
theorem circularOrbit_angularVelocity {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    worldlineVelocity (circularOrbit M r) τ 3 =
        geodeticOmega M r * worldlineVelocity (circularOrbit M r) τ 0 ∧
      geodeticOmega M r ^ 2 = M / r ^ 3 := by
  sorry

/-- Link to GR-49: the Killing charges `E` and `L` of the orbit make `r` a critical point of
the timelike effective potential, with `E² = V₁(r)`. -/
theorem circularOrbit_effectivePotential {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    deriv (schwarzschildVeff M 1 (schwarzschildAngularMomentum (circularOrbit M r τ)
        (worldlineVelocity (circularOrbit M r) τ))) r = 0 ∧
      schwarzschildVeff M 1 (schwarzschildAngularMomentum (circularOrbit M r τ)
          (worldlineVelocity (circularOrbit M r) τ)) r =
        schwarzschildEnergy M (circularOrbit M r τ) (worldlineVelocity (circularOrbit M r) τ) ^ 2 := by
  sorry

/-! ## The explicit transported spin -/

/-- The explicit rotating field `geodeticSpin M r A B C` is Fermi–Walker (here: parallel)
transported along the circular orbit. -/
theorem geodeticSpin_isFermiWalkerTransported {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r)
    (A B C : ℝ) :
    IsFermiWalkerTransported (schMetric M) (circularOrbit M r) (geodeticSpin M r A B C) univ := by
  sorry

/-! ## The comoving frame and the rotation of the spin -/

/-- For `v` orthogonal to the four-velocity, `(spinRadial, r v^θ, spinAzimuthal)` are the
components of `v` in an orthonormal spatial frame: `g(v, v)` is their sum of squares. -/
theorem geodetic_spin_norm {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) (v : Fin 4 → ℝ)
    (hOrth : metricInner (schMetric M) (circularOrbit M r τ)
      (worldlineVelocity (circularOrbit M r) τ) v = 0) :
    metricInner (schMetric M) (circularOrbit M r τ) v v =
      spinRadial M r v ^ 2 + (r * v 2) ^ 2 + spinAzimuthal M r v ^ 2 := by
  sorry

/-- **Rotation of a gyroscope spin on a circular Schwarzschild geodesic.** A Fermi–Walker
transported spin orthogonal to the four-velocity has comoving frame components that rotate
rigidly at the proper-time rate `ω = √(M/r³)`, backwards relative to the radial direction;
its `θ` component is constant. -/
theorem geodetic_spin_rotation {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r)
    {V : ℝ → Fin 4 → ℝ} (hVDiff : ∀ τ k, DifferentiableAt ℝ (fun s => V s k) τ)
    (hV : IsFermiWalkerTransported (schMetric M) (circularOrbit M r) V univ)
    (hOrth : metricInner (schMetric M) (circularOrbit M r 0)
      (worldlineVelocity (circularOrbit M r) 0) (V 0) = 0) (τ : ℝ) :
    spinRadial M r (V τ) = spinRadial M r (V 0) * cos (geodeticOmega M r * τ) +
        spinAzimuthal M r (V 0) * sin (geodeticOmega M r * τ) ∧
      spinAzimuthal M r (V τ) = -(spinRadial M r (V 0) * sin (geodeticOmega M r * τ)) +
        spinAzimuthal M r (V 0) * cos (geodeticOmega M r * τ) ∧
      V τ 2 = V 0 2 := by
  sorry

/-- After the proper time `geodeticOrbitalPeriod M r` the orbit has advanced by `Δφ = 2π`. -/
theorem circularOrbit_period {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    circularOrbit M r (τ + geodeticOrbitalPeriod M r) 3 = circularOrbit M r τ 3 + 2 * π := by
  sorry

/-- **Geodetic precession per orbit.** After one revolution the comoving frame components of a
transported spin orthogonal to the four-velocity are the initial ones rotated, in the sense of
the orbit, by `δ = 2π(1 − √(1 − 3M/r))`. -/
theorem geodetic_precession_per_orbit {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r)
    {V : ℝ → Fin 4 → ℝ} (hVDiff : ∀ τ k, DifferentiableAt ℝ (fun s => V s k) τ)
    (hV : IsFermiWalkerTransported (schMetric M) (circularOrbit M r) V univ)
    (hOrth : metricInner (schMetric M) (circularOrbit M r 0)
      (worldlineVelocity (circularOrbit M r) 0) (V 0) = 0) :
    spinRadial M r (V (geodeticOrbitalPeriod M r)) =
        spinRadial M r (V 0) * cos (geodeticPrecessionAngle M r) -
          spinAzimuthal M r (V 0) * sin (geodeticPrecessionAngle M r) ∧
      spinAzimuthal M r (V (geodeticOrbitalPeriod M r)) =
        spinRadial M r (V 0) * sin (geodeticPrecessionAngle M r) +
          spinAzimuthal M r (V 0) * cos (geodeticPrecessionAngle M r) := by
  sorry

/-- The precession angle is positive and `δ = 3πM/r + O((M/r)²)`:
`3πM/r ≤ δ ≤ 3πM/r + 9πM²/r²`. -/
theorem geodeticPrecessionAngle_bounds {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) :
    0 < geodeticPrecessionAngle M r ∧
      3 * π * M / r ≤ geodeticPrecessionAngle M r ∧
      geodeticPrecessionAngle M r ≤ 3 * π * M / r + 9 * π * M ^ 2 / r ^ 2 := by
  sorry

end Coelestis.GeneralRelativity
