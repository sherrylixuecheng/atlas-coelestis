import Lightlike.Cosmology.FLRW

import Lightlike.GR.Schwarzschild

/-!
# GR-26 · Oppenheimer–Snyder collapse of a homogeneous dust ball (statement)

**Theory.** A spherically symmetric, homogeneous ball of pressureless dust released from rest
collapses. Its interior is a piece of the closed (`k = +1`) Friedmann dust universe, whose scale
factor is the cycloid `a = (aₘ/2)(1 + cos η)`, `t = (aₘ/2)(η + sin η)`; outside the ball the
spacetime is Schwarzschild with mass `M`. The two are glued along the comoving boundary sphere by
the Israel–Darmois junction conditions (equal induced metrics and equal extrinsic curvatures). The
areal radius `R(τ)` of the surface obeys the equation of a radial timelike Schwarzschild geodesic
released from rest at `R₀`, `(dR/dτ)² = 2M/R − 2M/R₀`, passes `R = 2M` and reaches `R = 0` at
the finite proper time `τ_c = (π/2)√(R₀³/2M)`.

**Units and conventions.** `G = c = 1`, signature `(−, +, +, +)`, `Λ = 0`, Lightlike's
coordinate curvature conventions (`christoffel`, `einsteinTensor`).

**Setting.**
* *Interior.* Lightlike's FLRW chart `flrwMetric a 1`: `−dt² + a(t)² |dx|² / (1 + |x|²/4)²`
  (isotropic coordinates on the unit 3-sphere minus a point) with the dust fluid
  `perfectFluid ρ 0` at rest. For `aₘ > 0` the development angle `osEta aₘ t` is the inverse of
  `η ↦ (aₘ/2)(η + sin η)` (`Function.invFun` of the bijection `η ↦ η + sin η`), the scale factor is
  `osScale aₘ t = (aₘ/2)(1 + cos η(t))` and the density is `osDensity aₘ t = 3aₘ/(8π a³)`, on the
  cosmic-time interval `osInterval aₘ = (−π aₘ/2, π aₘ/2)`. Time `t = 0` is the moment of rest
  (maximal expansion); `t < 0` is the time-reversed expanding branch of the same cycloid arch.
* *Boundary.* The comoving sphere `|x| = r_c` with `0 < r_c < 2` (polar angle `χ₀ < π/2` of the
  3-sphere, `r_c = 2 tan(χ₀/2)`), so `sin χ₀ = r_c/(1 + r_c²/4)` (`osSinChi`) and
  `cos χ₀ = (1 − r_c²/4)/(1 + r_c²/4)` (`osCosChi`). Its areal radius is
  `R(τ) = a(τ) sin χ₀` (`osRadius`); dust worldlines are comoving, so the boundary proper time is
  the cosmic time `τ = t`. The exterior mass is `M = (aₘ/2) sin³χ₀` (`osMass`), and
  `R₀ = R(0) = aₘ sin χ₀`.
* *Exterior.* Lightlike's Schwarzschild chart `schMetric M` in `(t, r, θ, φ)` (the GR-07 metric).
  The boundary is the curve `(T(τ), R(τ), π/2, 0)` (`osExteriorCurve`) on an open set `J` of
  proper times inside `osInterval aₘ` where `R ≠ 2M`. The Schwarzschild time `T` is **assumed** to
  satisfy `dT/dτ = E/(1 − 2M/R)` with energy `E = cos χ₀` on `J` (the tests construct such a `T`
  by integration on `(0, τ_H)`); Schwarzschild coordinates do not cover `R = 2M`.
* *Junction data.* `inducedMetric` is `h_ab = g_μν e_a^μ e_b^ν` and `secondForm` is
  `K_ab = −n_μ (∂_a∂_b X^μ + Γ^μ_νρ e_a^ν e_b^ρ)` (that is `e_a^μ e_b^ν ∇_μ n_ν`) for an embedding
  `X` of the boundary with tangent frame `e_a = ∂_a X` and unit normal covector `n`. They are
  evaluated in the frame `(∂_τ, ∂_θ, ∂_φ)` at the single boundary point `θ = π/2, φ = 0`. The
  interior embedding `(τ, θ, φ) ↦ (τ, r_c sin θ cos φ, r_c sin θ sin φ, r_c cos θ)` enters only
  through its first and second derivatives at that point, written out by hand (`osInFrame`,
  `osInAcc`, normal `osInNormal = (0, a/(1 + r_c²/4), 0, 0)`); the exterior embedding
  `(τ, θ, φ) ↦ (T, R, θ, φ)` enters through `(T′, R′)`, `(T″, R″)` (`osExFrame`, `osExAcc`) and
  normal `(−R′, T′, 0, 0)` (`osExNormal`). Christoffel symbols on both sides are Lightlike's
  `christoffel` of the two chart metrics (via its proved closed forms `christoffel_flrw` and
  `christoffel_sch`).

**Results.**
* `os_cycloid` (GR-26.1): `η(t)` inverts the cycloid time, so
  `(t, a) = ((aₘ/2)(η + sin η), (aₘ/2)(1 + cos η))` for every `η`.
* `os_friedmann` (GR-26.2): on `osInterval aₘ` the scale factor and density satisfy Friedmann's
  first and second equations with `k = 1`, `Λ = 0`, `p = 0`.
* `os_interior_einstein` (GR-26.3): hence (Lightlike's `flrw_einstein_iff_friedmann`, with the
  scale factor proved `C^∞` by the inverse function theorem) the interior metric and dust solve
  `G_μν = 8π T_μν` on the whole FLRW chart over `osInterval aₘ`.
* `os_initial_rest` (GR-26.4): `a(0) = aₘ`, `a′(0) = 0` and `a ≤ aₘ`: the ball starts from rest.
* `os_sphere_areal` (GR-26.5): on the sphere `|x| = r_c` the spatial metric is `(R/r_c)²` times
  the Euclidean one. On the physical interval with positive `a` and `r_c`, this identifies `R`
  as the areal radius of the boundary. The metric components are proved directly.
* `os_mass` (GR-26.6): `M = (4π/3) ρ R³` at all times (Misner–Sharp mass of the ball),
  `0 < 2M < R₀`, and `E² = cos²χ₀ = 1 − 2M/R₀` with `E > 0`.
* `os_boundary_radial` (GR-26.7): `(dR/dτ)² = 2M/R − 2M/R₀` and `d²R/dτ² = −M/R²`.
* `os_exterior_geodesic` (GR-26.8): the exterior boundary curve has unit timelike velocity,
  `g(γ′, γ′) = −1`, and solves the Schwarzschild geodesic equation on `J`.
* `os_unit_normals` (GR-26.9): both normals are unit (`g^μν n_μ n_ν = 1`) and annihilate the
  frames.
* `os_first_junction` (GR-26.10): the induced metrics agree, both `diag(−1, R², R²)`.
* `os_second_junction` (GR-26.11): the extrinsic curvatures agree, both
  `diag(0, R cos χ₀, R cos χ₀)`.
* `os_mass_forced` (GR-26.12): conversely, for an exterior Schwarzschild mass `M′` and any time
  function `T`, unit normalization of the exterior velocity and equality of the `θθ` extrinsic
  curvature force `M′ = M` and `(1 − 2M′/R) dT/dτ = cos χ₀`.
* `os_collapse` (GR-26.13): `R(τ_c) = 0` at `τ_c = π aₘ/2` (`osCollapseTime`), `R > 0` on
  `[0, τ_c)`, `R` strictly decreasing on `[0, τ_c]`, and `τ_c = (π/2)√(R₀³/(2M))`. The queue
  formula is confirmed.
* `os_horizon_crossing` (GR-26.14): there is a `τ_H ∈ (0, τ_c)` with `R(τ_H) = 2M`, `R > 2M`
  before it and `R < 2M` after it (so it is unique).

**Proof sketch.** `η ↦ η + sin η` is strictly increasing (its derivative `1 + cos η` vanishes only
at isolated points) and surjective, hence an order isomorphism of `ℝ`; its inverse is continuous
and, where `1 + cos η ≠ 0`, smooth with derivative `1/(1 + cos η)` (Mathlib's
`OpenPartialHomeomorph.contDiffAt_symm_deriv`). Then `a′ = −sin η/(1 + cos η)` and
`a″ = −2/(aₘ(1 + cos η)²) = −aₘ/(2a²)`, and both Friedmann equations reduce to
`sin²η + cos²η = 1`. The boundary identities follow from `R = a sin χ₀`, `M = (aₘ/2) sin³χ₀`. The
geodesic equation and junction conditions are component computations with `christoffel_sch` and
`christoffel_flrw`; `K_ττ = 0` on the exterior is the geodesic equation, `K_θθ = T′(R − 2M) = ER`
outside and `a S r_c (1 − r_c² S/2) = R cos χ₀` inside (`S = 1/(1 + r_c²/4)`). The collapse time
and horizon crossing use monotonicity of `cos` on `[0, π]` and the intermediate value theorem.

**Not covered.** The junction conditions are checked at one boundary point in an explicit frame;
rotation invariance (spherical symmetry) of the configuration and the remaining boundary points are
not formalized, and the interior embedding's derivatives are entered by hand rather than computed.
The exterior is described only in Schwarzschild coordinates on proper-time sets avoiding `R = 2M`;
the continuation through the horizon (Eddington–Finkelstein or Kruskal coordinates), a global
time function `T`, event and apparent horizons, trapped surfaces, the curvature singularity at `R = 0`, the
external observer's infinite redshift and light-cone structure, and a distributional or
manifold-level statement of the glued spacetime are not covered. Birkhoff's theorem (that the
exterior must be Schwarzschild) is assumed, not proved. Only the homogeneous, pressureless,
non-rotating ball starting from rest is treated (no Lemaître–Tolman–Bondi, pressure or charge).

Catalogue id: GR-26.
-/

open Real Filter Topology Lightlike Lightlike.Cosmology

open scoped ContDiff

noncomputable section

namespace Coelestis.GeneralRelativity

/-- The cycloid phase `η ↦ η + sin η`. -/
def cycloidPhase (η : ℝ) : ℝ := η + sin η

/-- The development angle `η(t)` of the closed dust Friedmann model with maximal scale factor
`aₘ`: the inverse of `t = (aₘ/2)(η + sin η)`. -/
def osEta (am t : ℝ) : ℝ := Function.invFun cycloidPhase (2 * t / am)

/-- The scale factor `a(t) = (aₘ/2)(1 + cos η(t))`. -/
def osScale (am t : ℝ) : ℝ := am / 2 * (1 + cos (osEta am t))

/-- The dust density `ρ(t) = 3aₘ / (8π a(t)³)` (so `ρ a³` is constant). -/
def osDensity (am t : ℝ) : ℝ := 3 * am / (8 * π * osScale am t ^ 3)

/-- The open interval `(-π aₘ/2, π aₘ/2)` of cosmic time between the two singularities. -/
def osInterval (am : ℝ) : Set ℝ := Set.Ioo (-(π * am / 2)) (π * am / 2)

/-- **GR-26.2.** The closed (`k = 1`) dust cycloid satisfies both Friedmann equations with
`G = 1`, `Λ = 0`, `p = 0` and `ρ = 3aₘ/(8π a³)` on `(−π aₘ/2, π aₘ/2)`. -/
theorem os_friedmann {am : ℝ} (ham : 0 < am) :
    ∀ t ∈ osInterval am,
      FirstFriedmann (osScale am) (osDensity am) 1 0 1 t ∧
        SecondFriedmann (osScale am) (osDensity am) (fun _ => 0) 0 1 t := by
  sorry

/-- **GR-26.3.** The interior closed FLRW metric with the dust fluid solves Einstein's
equations `G_μν = 8π T_μν` on the FLRW chart over `(−π aₘ/2, π aₘ/2)`. -/
theorem os_interior_einstein {am : ℝ} (ham : 0 < am) :
    IsEinsteinSolution 0 1 (flrwMetric (osScale am) 1)
      (perfectFluid (osDensity am) (fun _ => 0) (flrwMetric (osScale am) 1))
      (flrwDomain (osInterval am) 1) := by
  sorry

/-- `sin χ₀ = r_c / (1 + r_c²/4)` for the boundary at isotropic radius `r_c` of the unit
3-sphere. -/
def osSinChi (rc : ℝ) : ℝ := rc / (1 + rc ^ 2 / 4)

/-- `cos χ₀ = (1 - r_c²/4) / (1 + r_c²/4)`. -/
def osCosChi (rc : ℝ) : ℝ := (1 - rc ^ 2 / 4) / (1 + rc ^ 2 / 4)

/-- Areal radius `R(τ) = a(τ) sin χ₀` of the comoving boundary sphere `|x| = r_c`. -/
def osRadius (am rc t : ℝ) : ℝ := osScale am t * osSinChi rc

/-- The exterior Schwarzschild mass `M = (aₘ/2) sin³ χ₀`. -/
def osMass (am rc : ℝ) : ℝ := am / 2 * osSinChi rc ^ 3

/-- The collapse time `π aₘ / 2` from maximal expansion to `a = 0`. -/
def osCollapseTime (am : ℝ) : ℝ := π * am / 2

/-- **GR-26.1.** The development angle inverts the cycloid time: for every `η`, at
`t = (aₘ/2)(η + sin η)` one has `η(t) = η` and `a(t) = (aₘ/2)(1 + cos η)`. -/
theorem os_cycloid {am : ℝ} (ham : am ≠ 0) (η : ℝ) :
    osEta am (am / 2 * (η + sin η)) = η ∧
      osScale am (am / 2 * (η + sin η)) = am / 2 * (1 + cos η) := by
  sorry

/-- **GR-26.4.** The ball starts from rest at maximal expansion: `a(0) = aₘ`, `a′(0) = 0` and
`a ≤ aₘ`. -/
theorem os_initial_rest {am : ℝ} (ham : 0 < am) :
    osScale am 0 = am ∧ deriv (osScale am) 0 = 0 ∧ ∀ t, osScale am t ≤ am := by
  sorry

/-- **GR-26.5.** On the comoving sphere `|x| = r_c` the spatial metric is `(R/r_c)²` times
the Euclidean metric. For positive scale and `r_c > 0`, the sphere has areal radius
`R(t) = a(t) sin χ₀`. -/
theorem os_sphere_areal {am rc : ℝ} (hrc : rc ≠ 0) {x : Fin 4 → ℝ}
    (hx : spatialNormSq x = rc ^ 2) (i j : Fin 3) :
    flrwMetric (osScale am) 1 x i.succ j.succ =
      (osRadius am rc (x 0) / rc) ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  sorry

/-- **GR-26.6.** Mass matching: `M = (4π/3) ρ R³` at all times, `0 < 2M < R₀`, and the
exterior energy `E = cos χ₀ > 0` satisfies `E² = 1 − 2M/R₀`. -/
theorem os_mass {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc) (hrc2 : rc < 2) :
    (∀ t ∈ osInterval am, osMass am rc = 4 * π / 3 * osDensity am t * osRadius am rc t ^ 3) ∧
      0 < osMass am rc ∧ 2 * osMass am rc < osRadius am rc 0 ∧
      osCosChi rc ^ 2 = 1 - 2 * osMass am rc / osRadius am rc 0 ∧ 0 < osCosChi rc := by
  sorry

/-- **GR-26.7.** The boundary areal radius obeys the radial equation of a Schwarzschild
geodesic released from rest at `R₀`: `(dR/dτ)² = 2M/R − 2M/R₀` and `d²R/dτ² = −M/R²`. -/
theorem os_boundary_radial {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc) {t : ℝ}
    (ht : t ∈ osInterval am) :
    deriv (osRadius am rc) t ^ 2 =
        2 * osMass am rc / osRadius am rc t - 2 * osMass am rc / osRadius am rc 0 ∧
      deriv (deriv (osRadius am rc)) t = -(osMass am rc / osRadius am rc t ^ 2) := by
  sorry

/-- **GR-26.13.** The surface reaches `R = 0` at `τ_c = π aₘ/2`, with `R > 0` and strictly
decreasing before, and `τ_c = (π/2)√(R₀³/(2M))`. -/
theorem os_collapse {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc) :
    osRadius am rc (osCollapseTime am) = 0 ∧
      (∀ t ∈ Set.Ico 0 (osCollapseTime am), 0 < osRadius am rc t) ∧
      StrictAntiOn (osRadius am rc) (Set.Icc 0 (osCollapseTime am)) ∧
      osCollapseTime am =
        π / 2 * √(osRadius am rc 0 ^ 3 / (2 * osMass am rc)) := by
  sorry

/-- **GR-26.14.** The surface crosses `R = 2M` exactly once, at some `τ_H ∈ (0, τ_c)`. -/
theorem os_horizon_crossing {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc) (hrc2 : rc < 2) :
    ∃ τH ∈ Set.Ioo 0 (osCollapseTime am), osRadius am rc τH = 2 * osMass am rc ∧
      (∀ t ∈ Set.Ico 0 τH, 2 * osMass am rc < osRadius am rc t) ∧
      ∀ t ∈ Set.Ioc τH (osCollapseTime am), osRadius am rc t < 2 * osMass am rc := by
  sorry

/-! ## Exterior Schwarzschild and the junction conditions -/

/-- The boundary worldline in the exterior Schwarzschild chart `(t, r, θ, φ)`:
`τ ↦ (T(τ), R(τ), π/2, 0)`. -/
def osExteriorCurve (T R : ℝ → ℝ) (τ : ℝ) : Fin 4 → ℝ := ![T τ, R τ, π / 2, 0]

/-- Coordinate velocity `dγ^μ/dτ`. -/
def curveVelocity (γ : ℝ → Fin 4 → ℝ) (τ : ℝ) : Fin 4 → ℝ := fun μ => deriv (fun s => γ s μ) τ

/-- The geodesic equation `d²γ^i/dτ² + Γ^i_{jk} (dγ^j/dτ)(dγ^k/dτ) = 0` at `τ`. -/
def IsGeodesicAt (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (γ : ℝ → Fin 4 → ℝ) (τ : ℝ) : Prop :=
  ∀ i, deriv (deriv fun s => γ s i) τ +
    ∑ j, ∑ k, christoffel g i j k (γ τ) * curveVelocity γ τ j * curveVelocity γ τ k = 0

/-- `g_{μν} v^μ w^ν`. -/
def metricPair (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x v w : Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, g x μ ν * v μ * w ν

/-- `g^{μν} n_μ n_ν` for a covector `n`. -/
def covectorNormSq (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x n : Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, (g x)⁻¹ μ ν * n μ * n ν

/-- `n_μ v^μ`. -/
def covectorPairing (n v : Fin 4 → ℝ) : ℝ := ∑ μ, n μ * v μ

/-- Induced metric `h_{ab} = g_{μν} e_a^μ e_b^ν` of a hypersurface with tangent frame `e`. -/
def inducedMetric (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (e : Fin 3 → Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => metricPair g x (e a) (e b)

/-- Extrinsic curvature `K_{ab} = -n_μ (∂_a ∂_b X^μ + Γ^μ_{νρ} e_a^ν e_b^ρ)` of a hypersurface
`X` with unit normal covector `n`, tangent frame `e_a = ∂_a X` and second derivatives
`acc a b = ∂_a ∂_b X` at the point `x = X(p)`. -/
def secondForm (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x n : Fin 4 → ℝ)
    (e : Fin 3 → Fin 4 → ℝ) (acc : Fin 3 → Fin 3 → Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => -∑ μ, n μ * (acc a b μ + ∑ ν, ∑ ρ, christoffel g μ ν ρ x * e a ν * e b ρ)

/-- Interior boundary point `(t, r_c, 0, 0)` (polar angle `θ = π/2`, azimuth `φ = 0` of the
sphere `|x| = r_c`). -/
def osInPoint (rc t : ℝ) : Fin 4 → ℝ := ![t, rc, 0, 0]

/-- Outward unit normal covector of the interior boundary `|x| = r_c` at `osInPoint`. -/
def osInNormal (am rc t : ℝ) : Fin 4 → ℝ := ![0, osScale am t / (1 + rc ^ 2 / 4), 0, 0]

/-- Interior frame `(∂_τ, ∂_θ, ∂_φ)` of the embedding
`(τ, θ, φ) ↦ (τ, r_c sin θ cos φ, r_c sin θ sin φ, r_c cos θ)` at `θ = π/2, φ = 0`. -/
def osInFrame (rc : ℝ) : Fin 3 → Fin 4 → ℝ := ![![1, 0, 0, 0], ![0, 0, 0, -rc], ![0, 0, rc, 0]]

/-- Second derivatives `∂_a ∂_b` of the same embedding at `θ = π/2, φ = 0`. -/
def osInAcc (rc : ℝ) : Fin 3 → Fin 3 → Fin 4 → ℝ :=
  fun a b => if a = b ∧ a ≠ 0 then ![0, -rc, 0, 0] else 0

/-- Exterior unit normal covector `(-dR/dτ, dT/dτ, 0, 0)` of the boundary `(T(τ), R(τ), θ, φ)`. -/
def osExNormal (T R : ℝ → ℝ) (τ : ℝ) : Fin 4 → ℝ := ![-deriv R τ, deriv T τ, 0, 0]

/-- Exterior frame `(∂_τ, ∂_θ, ∂_φ)` of the embedding `(τ, θ, φ) ↦ (T(τ), R(τ), θ, φ)`. -/
def osExFrame (T R : ℝ → ℝ) (τ : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![deriv T τ, deriv R τ, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Second derivatives of the exterior embedding: only `∂_τ∂_τ = (T'', R'', 0, 0)`. -/
def osExAcc (T R : ℝ → ℝ) (τ : ℝ) : Fin 3 → Fin 3 → Fin 4 → ℝ :=
  fun a b => if a = 0 ∧ b = 0 then ![deriv (deriv T) τ, deriv (deriv R) τ, 0, 0] else 0

/-- **GR-26.8.** With `dT/dτ = cos χ₀/(1 − 2M/R)` on an open set `J` avoiding `R = 2M`, the
exterior boundary curve `(T, R, π/2, 0)` has `g(γ′, γ′) = −1` and solves the Schwarzschild
geodesic equation. -/
theorem os_exterior_geodesic {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc)
    {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ osInterval am)
    (hJH : ∀ τ ∈ J, osRadius am rc τ ≠ 2 * osMass am rc) {T : ℝ → ℝ}
    (hT : ∀ τ ∈ J, HasDerivAt T (osCosChi rc / (1 - 2 * osMass am rc / osRadius am rc τ)) τ)
    {τ : ℝ} (hτ : τ ∈ J) :
    metricPair (schMetric (osMass am rc)) (osExteriorCurve T (osRadius am rc) τ)
        (curveVelocity (osExteriorCurve T (osRadius am rc)) τ)
        (curveVelocity (osExteriorCurve T (osRadius am rc)) τ) = -1 ∧
      IsGeodesicAt (schMetric (osMass am rc)) (osExteriorCurve T (osRadius am rc)) τ := by
  sorry

/-- **GR-26.9.** The interior and exterior normal covectors are unit and annihilate the
tangent frames of the boundary. -/
theorem os_unit_normals {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc)
    {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ osInterval am)
    (hJH : ∀ τ ∈ J, osRadius am rc τ ≠ 2 * osMass am rc) {T : ℝ → ℝ}
    (hT : ∀ τ ∈ J, HasDerivAt T (osCosChi rc / (1 - 2 * osMass am rc / osRadius am rc τ)) τ)
    {τ : ℝ} (hτ : τ ∈ J) :
    covectorNormSq (flrwMetric (osScale am) 1) (osInPoint rc τ) (osInNormal am rc τ) = 1 ∧
      (∀ a, covectorPairing (osInNormal am rc τ) (osInFrame rc a) = 0) ∧
      covectorNormSq (schMetric (osMass am rc)) (osExteriorCurve T (osRadius am rc) τ)
        (osExNormal T (osRadius am rc) τ) = 1 ∧
      ∀ a, covectorPairing (osExNormal T (osRadius am rc) τ)
        (osExFrame T (osRadius am rc) τ a) = 0 := by
  sorry

/-- **GR-26.10.** First junction condition: the induced metrics on the boundary agree, both
`diag(−1, R², R²)` in the frame `(∂_τ, ∂_θ, ∂_φ)`. -/
theorem os_first_junction {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc)
    {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ osInterval am)
    (hJH : ∀ τ ∈ J, osRadius am rc τ ≠ 2 * osMass am rc) {T : ℝ → ℝ}
    (hT : ∀ τ ∈ J, HasDerivAt T (osCosChi rc / (1 - 2 * osMass am rc / osRadius am rc τ)) τ)
    {τ : ℝ} (hτ : τ ∈ J) :
    inducedMetric (flrwMetric (osScale am) 1) (osInPoint rc τ) (osInFrame rc) =
        inducedMetric (schMetric (osMass am rc)) (osExteriorCurve T (osRadius am rc) τ)
          (osExFrame T (osRadius am rc) τ) ∧
      inducedMetric (flrwMetric (osScale am) 1) (osInPoint rc τ) (osInFrame rc) =
        Matrix.diagonal ![-1, osRadius am rc τ ^ 2, osRadius am rc τ ^ 2] := by
  sorry

/-- **GR-26.11.** Second junction condition: the extrinsic curvatures agree, both
`diag(0, R cos χ₀, R cos χ₀)`. -/
theorem os_second_junction {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc)
    {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ osInterval am)
    (hJH : ∀ τ ∈ J, osRadius am rc τ ≠ 2 * osMass am rc) {T : ℝ → ℝ}
    (hT : ∀ τ ∈ J, HasDerivAt T (osCosChi rc / (1 - 2 * osMass am rc / osRadius am rc τ)) τ)
    {τ : ℝ} (hτ : τ ∈ J) :
    secondForm (flrwMetric (osScale am) 1) (osInPoint rc τ) (osInNormal am rc τ) (osInFrame rc)
        (osInAcc rc) =
      secondForm (schMetric (osMass am rc)) (osExteriorCurve T (osRadius am rc) τ)
        (osExNormal T (osRadius am rc) τ) (osExFrame T (osRadius am rc) τ)
        (osExAcc T (osRadius am rc) τ) ∧
    secondForm (flrwMetric (osScale am) 1) (osInPoint rc τ) (osInNormal am rc τ) (osInFrame rc)
        (osInAcc rc) =
      Matrix.diagonal ![0, osRadius am rc τ * osCosChi rc, osRadius am rc τ * osCosChi rc] := by
  sorry

/-- **GR-26.12.** The junction conditions fix the exterior mass: unit normalization of the
exterior boundary velocity and equality of `K_θθ` force `M′ = M` and `(1 − 2M′/R) T′ = cos χ₀`. -/
theorem os_mass_forced {am rc M' : ℝ} (ham : 0 < am) (hrc : 0 < rc) {T : ℝ → ℝ} {τ : ℝ}
    (hτ : τ ∈ osInterval am) (hH : osRadius am rc τ ≠ 2 * M')
    (hnorm : metricPair (schMetric M') (osExteriorCurve T (osRadius am rc) τ)
      (osExFrame T (osRadius am rc) τ 0) (osExFrame T (osRadius am rc) τ 0) = -1)
    (hK : secondForm (schMetric M') (osExteriorCurve T (osRadius am rc) τ)
        (osExNormal T (osRadius am rc) τ) (osExFrame T (osRadius am rc) τ)
        (osExAcc T (osRadius am rc) τ) 1 1 =
      secondForm (flrwMetric (osScale am) 1) (osInPoint rc τ) (osInNormal am rc τ) (osInFrame rc)
        (osInAcc rc) 1 1) :
    M' = osMass am rc ∧ (1 - 2 * M' / osRadius am rc τ) * deriv T τ = osCosChi rc := by
  sorry

end Coelestis.GeneralRelativity
