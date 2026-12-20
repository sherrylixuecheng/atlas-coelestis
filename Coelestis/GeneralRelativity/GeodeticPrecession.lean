import Coelestis.GeneralRelativity.FermiWalker
import Coelestis.GeneralRelativity.KillingOrbits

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

private lemma geo_facts {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) :
    0 < r ∧ 0 < geodeticLapse M r ∧ 0 < geodeticOmega M r ∧
      geodeticLapse M r ^ 2 * r = r - 3 * M ∧ geodeticOmega M r ^ 2 * r ^ 3 = M := by
  have hr0 : 0 < r := by linarith
  have hx : 0 < 1 - 3 * M / r := by
    have : 3 * M / r < 1 := (div_lt_one hr0).2 hr
    linarith
  have hq : 0 < M / r ^ 3 := div_pos hM (pow_pos hr0 3)
  refine ⟨hr0, Real.sqrt_pos.2 hx, Real.sqrt_pos.2 hq, ?_, ?_⟩
  · rw [geodeticLapse, Real.sq_sqrt hx.le, sub_mul, div_mul_cancel₀ _ hr0.ne', one_mul]
  · rw [geodeticOmega, Real.sq_sqrt hq.le, div_mul_cancel₀ _ (pow_ne_zero 3 hr0.ne')]

private lemma geo_vec4_eq_zero {a b c d : ℝ} (ha : a = 0) (hb : b = 0) (hc : c = 0)
    (hd : d = 0) : (![a, b, c, d] : Fin 4 → ℝ) = 0 := by
  subst ha hb hc hd
  funext i
  fin_cases i <;> rfl

private lemma geo_vec4_ext {v w : Fin 4 → ℝ} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2)
    (h3 : v 3 = w 3) : v = w := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The orbit lies in the exterior Schwarzschild chart `r > 2M`, `0 < θ < π`. -/
theorem circularOrbit_mem_schU {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    circularOrbit M r τ ∈ schU M := by
  show 2 * M < r ∧ 0 < π / 2 ∧ π / 2 < π
  exact ⟨by linarith, by positivity, by linarith [Real.pi_pos]⟩

private lemma geo_mem_region {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    circularOrbit M r τ ∈ schRegion M :=
  schU_subset M hM (circularOrbit_mem_schU hM hr τ)

private lemma circularOrbit_contDiff (M r : ℝ) : ContDiff ℝ 2 (circularOrbit M r) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ 2 (fun s : ℝ => s / geodeticLapse M r)
    exact contDiff_id.div_const _
  · show ContDiff ℝ 2 (fun _ : ℝ => r)
    exact contDiff_const
  · show ContDiff ℝ 2 (fun _ : ℝ => π / 2)
    exact contDiff_const
  · show ContDiff ℝ 2 (fun s : ℝ => geodeticOmega M r * s / geodeticLapse M r)
    exact (contDiff_const.mul contDiff_id).div_const _

/-! ## Velocity, covariant derivative and metric along the orbit -/

private lemma geo_velocity (M r τ : ℝ) :
    worldlineVelocity (circularOrbit M r) τ =
      ![1 / geodeticLapse M r, 0, 0, geodeticOmega M r / geodeticLapse M r] := by
  funext i
  fin_cases i
  · show deriv (fun s => s / geodeticLapse M r) τ = 1 / geodeticLapse M r
    exact ((hasDerivAt_id' τ).div_const _).deriv
  · show deriv (fun _ : ℝ => r) τ = 0
    exact deriv_const _ _
  · show deriv (fun _ : ℝ => π / 2) τ = 0
    exact deriv_const _ _
  · show deriv (fun s => geodeticOmega M r * s / geodeticLapse M r) τ =
      geodeticOmega M r / geodeticLapse M r
    rw [(((hasDerivAt_id' τ).const_mul (geodeticOmega M r)).div_const
      (geodeticLapse M r)).deriv, mul_one]

private lemma geo_vel0 (M r τ : ℝ) :
    worldlineVelocity (circularOrbit M r) τ 0 = 1 / geodeticLapse M r :=
  congrFun (geo_velocity M r τ) 0

private lemma geo_vel1 (M r τ : ℝ) : worldlineVelocity (circularOrbit M r) τ 1 = 0 :=
  congrFun (geo_velocity M r τ) 1

private lemma geo_vel2 (M r τ : ℝ) : worldlineVelocity (circularOrbit M r) τ 2 = 0 :=
  congrFun (geo_velocity M r τ) 2

private lemma geo_vel3 (M r τ : ℝ) :
    worldlineVelocity (circularOrbit M r) τ 3 = geodeticOmega M r / geodeticLapse M r :=
  congrFun (geo_velocity M r τ) 3

/-- The covariant derivative along the orbit, from the Schwarzschild Christoffel symbols at
`θ = π/2` and `u = (1/k, 0, 0, ω/k)`. -/
private lemma geo_covD {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (V : ℝ → Fin 4 → ℝ) (τ : ℝ) :
    worldlineCovD (schMetric M) (circularOrbit M r) V τ =
      ![deriv (fun s => V s 0) τ + M / (r * (r - 2 * M)) * (1 / geodeticLapse M r) * V τ 1,
        deriv (fun s => V s 1) τ + M * (r - 2 * M) / r ^ 3 * (1 / geodeticLapse M r) * V τ 0 -
          (r - 2 * M) * (geodeticOmega M r / geodeticLapse M r) * V τ 3,
        deriv (fun s => V s 2) τ,
        deriv (fun s => V s 3) τ + 1 / r * (geodeticOmega M r / geodeticLapse M r) * V τ 1] := by
  funext i
  simp only [worldlineCovD, christoffel_sch M (geo_mem_region hM hr τ), geo_velocity M r τ]
  fin_cases i <;>
    simp [Fin.sum_univ_four, schΓ, circularOrbit, Real.sin_pi_div_two, Real.cos_pi_div_two] <;>
    ring

private lemma geo_metricInner (M r τ : ℝ) (v w : Fin 4 → ℝ) :
    metricInner (schMetric M) (circularOrbit M r τ) v w =
      -(1 - 2 * M / r) * v 0 * w 0 + (1 - 2 * M / r)⁻¹ * v 1 * w 1 + r ^ 2 * v 2 * w 2 +
        r ^ 2 * v 3 * w 3 := by
  simp only [metricInner, schMetric, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp [schD, circularOrbit, Real.sin_pi_div_two] <;> ring

/-! ## The circular orbit is a unit-speed geodesic -/

/-- The circular orbit is a geodesic: its covariant acceleration vanishes. -/
theorem circularOrbit_accel_eq_zero {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    worldlineAccel (schMetric M) (circularOrbit M r) τ = 0 := by
  obtain ⟨hr0, hk, -, -, hw2⟩ := geo_facts hM hr
  have hd : ∀ i, deriv (fun s => worldlineVelocity (circularOrbit M r) s i) τ = 0 := by
    intro i
    simp [geo_velocity]
  rw [worldlineAccel, geo_covD hM hr, hd 0, hd 1, hd 2, hd 3, geo_vel0, geo_vel1, geo_vel3]
  refine geo_vec4_eq_zero ?_ ?_ rfl ?_
  · simp
  · have hr0' : r ≠ 0 := hr0.ne'
    have hk0 : geodeticLapse M r ≠ 0 := hk.ne'
    set w := geodeticOmega M r
    set k := geodeticLapse M r
    calc _ = (r - 2 * M) * (M - w ^ 2 * r ^ 3) / (r ^ 3 * k ^ 2) := by field_simp <;> ring
      _ = 0 := by rw [hw2]; ring
  · simp

/-- The orbit is parametrised by proper time: `g(u, u) = −1`. -/
theorem circularOrbit_unit {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    metricInner (schMetric M) (circularOrbit M r τ) (worldlineVelocity (circularOrbit M r) τ)
      (worldlineVelocity (circularOrbit M r) τ) = -1 := by
  obtain ⟨hr0, hk, -, hk2, hw2⟩ := geo_facts hM hr
  have hr0' : r ≠ 0 := hr0.ne'
  have h2 : r - 2 * M ≠ 0 := (by linarith : (0 : ℝ) < r - 2 * M).ne'
  have hk0 : geodeticLapse M r ≠ 0 := hk.ne'
  rw [geo_metricInner, geo_vel0, geo_vel1, geo_vel2, geo_vel3]
  set w := geodeticOmega M r
  set k := geodeticLapse M r
  calc _ = -1 + ((k ^ 2 * r - (r - 3 * M)) + (w ^ 2 * r ^ 3 - M)) / (k ^ 2 * r) := by
        field_simp <;> ring
    _ = -1 := by rw [hk2, hw2]; ring

/-- The coordinate angular velocity is `dφ/dt = ω`, with `ω² = M/r³`. -/
theorem circularOrbit_angularVelocity {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    worldlineVelocity (circularOrbit M r) τ 3 =
        geodeticOmega M r * worldlineVelocity (circularOrbit M r) τ 0 ∧
      geodeticOmega M r ^ 2 = M / r ^ 3 := by
  have hr0 : 0 < r := by linarith
  refine ⟨?_, Real.sq_sqrt (div_pos hM (pow_pos hr0 3)).le⟩
  rw [geo_vel0, geo_vel3]
  ring

/-- Link to GR-49: the Killing charges `E` and `L` of the orbit make `r` a critical point of
the timelike effective potential, with `E² = V₁(r)`. -/
theorem circularOrbit_effectivePotential {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    deriv (schwarzschildVeff M 1 (schwarzschildAngularMomentum (circularOrbit M r τ)
        (worldlineVelocity (circularOrbit M r) τ))) r = 0 ∧
      schwarzschildVeff M 1 (schwarzschildAngularMomentum (circularOrbit M r τ)
          (worldlineVelocity (circularOrbit M r) τ)) r =
        schwarzschildEnergy M (circularOrbit M r τ) (worldlineVelocity (circularOrbit M r) τ) ^ 2 := by
  obtain ⟨hr0, hk, -, hk2, hw2⟩ := geo_facts hM hr
  have hr0' : r ≠ 0 := hr0.ne'
  have hk0 : geodeticLapse M r ≠ 0 := hk.ne'
  have hL : schwarzschildAngularMomentum (circularOrbit M r τ)
      (worldlineVelocity (circularOrbit M r) τ) = r ^ 2 * (geodeticOmega M r / geodeticLapse M r) := by
    show r ^ 2 * sin (π / 2) ^ 2 * worldlineVelocity (circularOrbit M r) τ 3 = _
    rw [geo_vel3, Real.sin_pi_div_two]
    ring
  have hE : schwarzschildEnergy M (circularOrbit M r τ) (worldlineVelocity (circularOrbit M r) τ) =
      (1 - 2 * M / r) * (1 / geodeticLapse M r) := by
    show (1 - 2 * M / r) * worldlineVelocity (circularOrbit M r) τ 0 = _
    rw [geo_vel0]
  rw [hL, hE, timelike_circular_iff hr0, schwarzschildVeff]
  set w := geodeticOmega M r
  set k := geodeticLapse M r
  constructor
  · calc (r ^ 2 * (w / k)) ^ 2 * (r - 3 * M)
        = M * r ^ 2 + r * (w ^ 2 * r ^ 3 * (r - 3 * M) - M * (k ^ 2 * r)) / k ^ 2 := by
          field_simp <;> ring
      _ = M * r ^ 2 := by rw [hw2, hk2]; ring
  · calc (1 - 2 * M / r) * (1 + (r ^ 2 * (w / k)) ^ 2 / r ^ 2)
        = ((1 - 2 * M / r) * (1 / k)) ^ 2 +
            (1 - 2 * M / r) / k ^ 2 * ((k ^ 2 * r - (r - 3 * M)) + (w ^ 2 * r ^ 3 - M)) / r := by
          field_simp <;> ring
      _ = ((1 - 2 * M / r) * (1 / k)) ^ 2 := by rw [hk2, hw2]; ring

/-- Along the geodesic orbit the Fermi–Walker operator vanishes (parallel transport). -/
private lemma geo_fermiWalkerOp_eq_zero {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ)
    (v : Fin 4 → ℝ) : fermiWalkerOp (schMetric M) (circularOrbit M r) τ v = 0 := by
  simp only [fermiWalkerOp, circularOrbit_accel_eq_zero hM hr τ]
  simp [metricInner]

/-- Orthogonality to the four-velocity fixes the time component of a vector. -/
private lemma geo_orth_time {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) (v : Fin 4 → ℝ)
    (hOrth : metricInner (schMetric M) (circularOrbit M r τ)
      (worldlineVelocity (circularOrbit M r) τ) v = 0) :
    v 0 = r ^ 3 * geodeticOmega M r / (r - 2 * M) * v 3 := by
  obtain ⟨hr0, hk, -, -, -⟩ := geo_facts hM hr
  have hr0' : r ≠ 0 := hr0.ne'
  have h2 : r - 2 * M ≠ 0 := (by linarith : (0 : ℝ) < r - 2 * M).ne'
  have hk0 : geodeticLapse M r ≠ 0 := hk.ne'
  rw [geo_metricInner, geo_vel0, geo_vel1, geo_vel2, geo_vel3] at hOrth
  set w := geodeticOmega M r
  set k := geodeticLapse M r
  have e : v 0 - r ^ 3 * w / (r - 2 * M) * v 3 =
      -(k * r / (r - 2 * M)) * (-(1 - 2 * M / r) * (1 / k) * v 0 + (1 - 2 * M / r)⁻¹ * 0 * v 1 +
        r ^ 2 * 0 * v 2 + r ^ 2 * (w / k) * v 3) := by
    field_simp <;> ring
  rw [hOrth, mul_zero, sub_eq_zero] at e
  exact e

/-! ## The explicit transported spin -/

private lemma geodeticSpin_apply (M r A B C τ : ℝ) :
    geodeticSpin M r A B C τ 0 = r ^ 3 * geodeticOmega M r / (r - 2 * M) *
      (geodeticLapse M r * (B * cos (geodeticOmega M r * τ) - A * sin (geodeticOmega M r * τ)) /
        (r - 3 * M)) ∧
    geodeticSpin M r A B C τ 1 =
      A * cos (geodeticOmega M r * τ) + B * sin (geodeticOmega M r * τ) ∧
    geodeticSpin M r A B C τ 2 = C ∧
    geodeticSpin M r A B C τ 3 = geodeticLapse M r *
      (B * cos (geodeticOmega M r * τ) - A * sin (geodeticOmega M r * τ)) / (r - 3 * M) :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma geo_trig (w A B τ : ℝ) :
    HasDerivAt (fun s => A * cos (w * s) + B * sin (w * s))
        (w * (B * cos (w * τ) - A * sin (w * τ))) τ ∧
      HasDerivAt (fun s => B * cos (w * s) - A * sin (w * s))
        (-w * (A * cos (w * τ) + B * sin (w * τ))) τ := by
  have hl : HasDerivAt (fun s => w * s) w τ := by
    simpa using (hasDerivAt_id' τ).const_mul w
  have hc := hl.cos
  have hs := hl.sin
  exact ⟨((hc.const_mul A).fun_add (hs.const_mul B)).congr_deriv (by ring),
    ((hc.const_mul B).fun_sub (hs.const_mul A)).congr_deriv (by ring)⟩

private lemma geodeticSpin_hasDerivAt (M r A B C τ : ℝ) :
    HasDerivAt (fun s => geodeticSpin M r A B C s 0)
        (r ^ 3 * geodeticOmega M r / (r - 2 * M) * (geodeticLapse M r *
          (-geodeticOmega M r * (A * cos (geodeticOmega M r * τ) +
            B * sin (geodeticOmega M r * τ))) / (r - 3 * M))) τ ∧
      HasDerivAt (fun s => geodeticSpin M r A B C s 1)
        (geodeticOmega M r * (B * cos (geodeticOmega M r * τ) -
          A * sin (geodeticOmega M r * τ))) τ ∧
      HasDerivAt (fun s => geodeticSpin M r A B C s 2) 0 τ ∧
      HasDerivAt (fun s => geodeticSpin M r A B C s 3)
        (geodeticLapse M r * (-geodeticOmega M r * (A * cos (geodeticOmega M r * τ) +
          B * sin (geodeticOmega M r * τ))) / (r - 3 * M)) τ := by
  obtain ⟨h1, hP⟩ := geo_trig (geodeticOmega M r) A B τ
  have h3 := (hP.const_mul (geodeticLapse M r)).div_const (r - 3 * M)
  exact ⟨h3.const_mul (r ^ 3 * geodeticOmega M r / (r - 2 * M)), h1, hasDerivAt_const τ C, h3⟩

private lemma geodeticSpin_differentiableAt (M r A B C τ : ℝ) (i : Fin 4) :
    DifferentiableAt ℝ (fun s => geodeticSpin M r A B C s i) τ := by
  obtain ⟨h0, h1, h2, h3⟩ := geodeticSpin_hasDerivAt M r A B C τ
  fin_cases i
  · exact h0.differentiableAt
  · exact h1.differentiableAt
  · exact h2.differentiableAt
  · exact h3.differentiableAt

/-- The explicit rotating field `geodeticSpin M r A B C` is Fermi–Walker (here: parallel)
transported along the circular orbit. -/
theorem geodeticSpin_isFermiWalkerTransported {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r)
    (A B C : ℝ) :
    IsFermiWalkerTransported (schMetric M) (circularOrbit M r) (geodeticSpin M r A B C) univ := by
  intro τ _
  obtain ⟨hr0, hk, -, hk2, hw2⟩ := geo_facts hM hr
  have hr0' : r ≠ 0 := hr0.ne'
  have h2 : r - 2 * M ≠ 0 := (by linarith : (0 : ℝ) < r - 2 * M).ne'
  have h3 : r - 3 * M ≠ 0 := (by linarith : (0 : ℝ) < r - 3 * M).ne'
  have hk0 : geodeticLapse M r ≠ 0 := hk.ne'
  obtain ⟨d0, d1, d2, d3⟩ := geodeticSpin_hasDerivAt M r A B C τ
  obtain ⟨e0, e1, -, e3⟩ := geodeticSpin_apply M r A B C τ
  rw [geo_fermiWalkerOp_eq_zero hM hr, geo_covD hM hr, d0.deriv, d1.deriv, d2.deriv, d3.deriv,
    e0, e1, e3]
  set w := geodeticOmega M r
  set k := geodeticLapse M r
  set c := cos (w * τ)
  set s := sin (w * τ)
  refine geo_vec4_eq_zero ?_ ?_ rfl ?_
  · generalize hD : r - 3 * M = D at h3 hk2 ⊢
    generalize hE : r - 2 * M = E at h2 ⊢
    calc _ = (A * c + B * s) * (M * D - w ^ 2 * r ^ 3 * (k ^ 2 * r)) / (E * r * k * D) := by
          field_simp <;> ring
      _ = 0 := by rw [hw2, hk2]; ring
  · generalize hD : r - 3 * M = D at h3 ⊢
    generalize hE : r - 2 * M = E at h2 ⊢
    calc _ = w * (B * c - A * s) * (D + M - E) / D := by
          field_simp <;> ring
      _ = 0 := by rw [← hD, ← hE]; ring
  · calc _ = w * (A * c + B * s) * ((r - 3 * M) - k ^ 2 * r) / (r * k * (r - 3 * M)) := by
          field_simp <;> ring
      _ = 0 := by rw [hk2]; ring

/-! ## The comoving frame and the rotation of the spin -/

/-- For `v` orthogonal to the four-velocity, `(spinRadial, r v^θ, spinAzimuthal)` are the
components of `v` in an orthonormal spatial frame: `g(v, v)` is their sum of squares. -/
theorem geodetic_spin_norm {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) (v : Fin 4 → ℝ)
    (hOrth : metricInner (schMetric M) (circularOrbit M r τ)
      (worldlineVelocity (circularOrbit M r) τ) v = 0) :
    metricInner (schMetric M) (circularOrbit M r τ) v v =
      spinRadial M r v ^ 2 + (r * v 2) ^ 2 + spinAzimuthal M r v ^ 2 := by
  obtain ⟨hr0, hk, -, hk2, hw2⟩ := geo_facts hM hr
  have hr0' : r ≠ 0 := hr0.ne'
  have hpos2 : (0 : ℝ) < r - 2 * M := by linarith
  have h2 : r - 2 * M ≠ 0 := hpos2.ne'
  have hk0 : geodeticLapse M r ≠ 0 := hk.ne'
  have hv0 := geo_orth_time hM hr τ v hOrth
  have hc2 : Real.sqrt (r / (r - 2 * M)) ^ 2 = r / (r - 2 * M) :=
    Real.sq_sqrt (div_pos hr0 hpos2).le
  rw [geo_metricInner, hv0]
  simp only [spinRadial, spinAzimuthal, mul_pow, hc2]
  set w := geodeticOmega M r
  set k := geodeticLapse M r
  rw [← sub_eq_zero]
  calc _ = v 3 ^ 2 / ((r - 2 * M) * k ^ 2) * (r * (r - 2 * M - w ^ 2 * r ^ 3) *
        (k ^ 2 * r - (r - 3 * M)) + r * (r - 3 * M) * (M - w ^ 2 * r ^ 3)) := by
        field_simp <;> ring
    _ = 0 := by rw [hk2, hw2]; ring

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
  obtain ⟨hr0, hk, -, -, -⟩ := geo_facts hM hr
  have hr0' : r ≠ 0 := hr0.ne'
  have h2 : r - 2 * M ≠ 0 := (by linarith : (0 : ℝ) < r - 2 * M).ne'
  have h3 : r - 3 * M ≠ 0 := (by linarith : (0 : ℝ) < r - 3 * M).ne'
  have hk0 : geodeticLapse M r ≠ 0 := hk.ne'
  have hV00 := geo_orth_time hM hr 0 (V 0) hOrth
  have hS := geodeticSpin_isFermiWalkerTransported hM hr (V 0 1)
    ((r - 3 * M) * V 0 3 / geodeticLapse M r) (V 0 2)
  have hInit : V 0 = geodeticSpin M r (V 0 1) ((r - 3 * M) * V 0 3 / geodeticLapse M r)
      (V 0 2) 0 := by
    obtain ⟨e0, e1, e2, e3⟩ := geodeticSpin_apply M r (V 0 1)
      ((r - 3 * M) * V 0 3 / geodeticLapse M r) (V 0 2) 0
    refine geo_vec4_ext ?_ ?_ e2.symm ?_
    · rw [e0, hV00]
      simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero]
      generalize hD : r - 3 * M = D at h3 ⊢
      field_simp <;> ring
    · rw [e1]
      simp
    · rw [e3]
      simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero]
      generalize hD : r - 3 * M = D at h3 ⊢
      field_simp <;> ring
  have hVS := fermiWalker_unique (isCoordMetric_sch M hM) isOpen_univ isPreconnected_univ
    (fun t _ => circularOrbit_mem_schU hM hr t) (circularOrbit_contDiff M r).contDiffOn
    (fun t _ k => hVDiff t k) (fun t _ k => geodeticSpin_differentiableAt M r _ _ _ t k)
    hV hS (mem_univ 0) hInit τ (mem_univ τ)
  obtain ⟨-, e1, e2, e3⟩ := geodeticSpin_apply M r (V 0 1)
    ((r - 3 * M) * V 0 3 / geodeticLapse M r) (V 0 2) τ
  rw [hVS]
  refine ⟨?_, ?_, e2⟩
  · simp only [spinRadial, spinAzimuthal]
    rw [e1]
    ring
  · simp only [spinRadial, spinAzimuthal]
    rw [e3]
    generalize hD : r - 3 * M = D at h3 ⊢
    field_simp <;> ring

/-- After the proper time `geodeticOrbitalPeriod M r` the orbit has advanced by `Δφ = 2π`. -/
theorem circularOrbit_period {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) (τ : ℝ) :
    circularOrbit M r (τ + geodeticOrbitalPeriod M r) 3 = circularOrbit M r τ 3 + 2 * π := by
  obtain ⟨-, hk, hw, -, -⟩ := geo_facts hM hr
  have hk0 : geodeticLapse M r ≠ 0 := hk.ne'
  have hw0 : geodeticOmega M r ≠ 0 := hw.ne'
  show geodeticOmega M r * (τ + geodeticOrbitalPeriod M r) / geodeticLapse M r =
    geodeticOmega M r * τ / geodeticLapse M r + 2 * π
  rw [geodeticOrbitalPeriod]
  field_simp <;> ring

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
  obtain ⟨-, hk, hw, -, -⟩ := geo_facts hM hr
  have hk0 : geodeticLapse M r ≠ 0 := hk.ne'
  have hw0 : geodeticOmega M r ≠ 0 := hw.ne'
  obtain ⟨h1, h2, -⟩ :=
    geodetic_spin_rotation hM hr hVDiff hV hOrth (geodeticOrbitalPeriod M r)
  have hT : geodeticOmega M r * geodeticOrbitalPeriod M r =
      2 * π - geodeticPrecessionAngle M r := by
    rw [geodeticOrbitalPeriod, geodeticPrecessionAngle]
    field_simp <;> ring
  rw [hT, Real.cos_two_pi_sub, Real.sin_two_pi_sub] at h1 h2
  exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

/-- The precession angle is positive and `δ = 3πM/r + O((M/r)²)`:
`3πM/r ≤ δ ≤ 3πM/r + 9πM²/r²`. -/
theorem geodeticPrecessionAngle_bounds {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) :
    0 < geodeticPrecessionAngle M r ∧
      3 * π * M / r ≤ geodeticPrecessionAngle M r ∧
      geodeticPrecessionAngle M r ≤ 3 * π * M / r + 9 * π * M ^ 2 / r ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < 3 * M / r := by positivity
  have hx1 : 3 * M / r < 1 := (div_lt_one hr0).2 hr
  have e1 : 3 * π * M / r = π * (3 * M / r) := by ring
  have e2 : 9 * π * M ^ 2 / r ^ 2 = π * (3 * M / r) ^ 2 := by ring
  rw [geodeticPrecessionAngle, e1, e2]
  set x := 3 * M / r with hx
  set k := geodeticLapse M r with hkdef
  have hlow : k ≤ 1 - x / 2 := by
    have h := Real.sqrt_le_sqrt (show 1 - x ≤ (1 - x / 2) ^ 2 by nlinarith [sq_nonneg x])
    rw [Real.sqrt_sq (by linarith)] at h
    exact h
  have hup : 1 - x / 2 - x ^ 2 / 2 ≤ k := by
    have e : 1 - x - (1 - x / 2 - x ^ 2 / 2) ^ 2 = x ^ 2 * (1 - x) * (3 + x) / 4 := by ring
    have hnn : 0 ≤ x ^ 2 * (1 - x) * (3 + x) / 4 :=
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by linarith)) (by norm_num)
    have hm2 : (1 - x / 2 - x ^ 2 / 2) ^ 2 ≤ 1 - x := by linarith
    calc 1 - x / 2 - x ^ 2 / 2 ≤ |1 - x / 2 - x ^ 2 / 2| := le_abs_self _
      _ = Real.sqrt ((1 - x / 2 - x ^ 2 / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt hm2
      _ = k := rfl
  have hpl := mul_nonneg Real.pi_pos.le (sub_nonneg.2 hlow)
  have hpu := mul_nonneg Real.pi_pos.le (sub_nonneg.2 hup)
  refine ⟨mul_pos (by positivity) (by linarith), by nlinarith, by nlinarith⟩

end Coelestis.GeneralRelativity
