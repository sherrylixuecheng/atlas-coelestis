import CoelestisStatements.GeneralRelativity.MetricEnergyGeodesic
import Lightlike.Spacetime.RiemannSymmetry
import Lightlike.GR.Schwarzschild
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# GR-49 · Killing conserved quantities and Schwarzschild orbit structure

Units `G = c = 1`, signature `(−,+,+,+)` for the Schwarzschild part.

**Part I (any coordinate chart, any signature).** The setting is that of GR-04: real coordinates
`Fin n → ℝ`, a metric `g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ`, symmetric, whose coefficients
are differentiable along the curve, and Fréchet derivatives `fderiv` in place of partial
derivatives. A vector field `ξ` with components `ξ y i` is *Killing at `x`*
(`IsCoordKillingAt`) when the Lie derivative of the metric vanishes there:
`ξ^i ∂_i g_{jk} + g_{ik} ∂_j ξ^i + g_{ji} ∂_k ξ^i = 0`. A curve `q` with velocity `v` and
acceleration `a` satisfies the *lowered geodesic equation* at `τ` (`IsLoweredGeodesicAt`) when
`g_{ij} a^j + Γ_{ijk} v^j v^k = 0` with GR-04's first-kind symbols `metricChristoffelLower`; by
GR-04.1 this is the coordinate Euler–Lagrange equation of the metric energy, and by GR-04.2 it is
the affinely parametrized geodesic equation `a^i + Γ^i_{jk} v^j v^k = 0` when `g` is nondegenerate.
* `killingCharge_hasDerivAt_zero` (GR-49.1): along such a curve the Killing charge
  `g(ξ, v) = g_{ij} ξ^i v^j` has derivative `0`.
* `killingCharge_const` (GR-49.2): on a parameter interval `[τ₀, τ₁]` the charge is constant.
* `isCoordKillingAt_of_translationInvariant` (GR-49.3): if `g` does not depend on the coordinate
  `c` (`g (y + s e_c) = g y`), the coordinate field `∂_c` is Killing wherever `g` is differentiable.

**Part II (Schwarzschild).** Lightlike's Schwarzschild metric `schMetric M`
`= diag(−(1−2M/r), (1−2M/r)⁻¹, r², r² sin²θ)` in `(t, r, θ, φ)` (GR-07), on the exterior chart
`schU M` (`r > 2M`, `0 < θ < π`, `M > 0`). `E = (1 − 2M/r) ṫ` and `L = r² sin²θ φ̇`.
* `schwarzschild_energy_angularMomentum_conserved` (GR-49.4): along a curve in the exterior
  satisfying the lowered geodesic equation, `E` and `L` are constant. This is derived from Part I:
  the metric does not depend on `t` or `φ`, so `∂_t` and `∂_φ` are Killing, and `g(∂_t, v) = −E`,
  `g(∂_φ, v) = L`.
* `schwarzschild_radial_equation` (GR-49.5): at an equatorial state (`θ = π/2`, `θ̇ = 0`) with
  `g(v, v) = −κ`, `ṙ² + V_κ(r) = E²` with `V_κ(r) = (1 − 2M/r)(κ + L²/r²)`
  (`schwarzschildVeff`); `κ = 1` is a timelike geodesic in proper time, `κ = 0` a null geodesic.
* `hasDerivAt_schwarzschildVeff`, `deriv_schwarzschildVeff`, `deriv2_schwarzschildVeff` (GR-49.6):
  `V_κ′ = 2(Mκr² − L²r + 3ML²)/r⁴` and `V_κ″ = 2(−2Mκr² + 3L²r − 12ML²)/r⁵` for `r ≠ 0`.
* `timelike_circular_iff` (GR-49.7): for `r > 0`, `V₁′(r) = 0 ⇔ L²(r − 3M) = Mr²`.
* `timelike_circular_exists_iff` (GR-49.8): for `M > 0`, `r > 0`, some `L` makes `r` a critical
  point of `V₁` iff `r > 3M`.
* `timelike_circular_stability` (GR-49.9): for `M > 0`, `r > 3M` and `V₁′(r) = 0`,
  `V₁″(r) > 0 ⇔ r > 6M` and `V₁″(r) = 0 ⇔ r = 6M`: circular orbits are linearly stable exactly for
  `r > 6M`, marginal at the ISCO `r = 6M`, unstable for `3M < r < 6M`.
* `null_circular_iff` (GR-49.10): for `L ≠ 0`, `r > 0`, `V₀′(r) = 0 ⇔ r = 3M` (photon sphere).
* `null_circular_unstable` (GR-49.11): for `M > 0`, `L ≠ 0`, `V₀″(3M) < 0`.

"Circular orbit at `r`" means here a critical point of the effective potential, with
`E² = V(r)`; "stable" means `V″(r) > 0` (linear stability of the radial motion), and at `r = 6M`
where `V″ = 0` the statement records marginality, not a stability claim.

**Proof sketch.** Part I: differentiate `g_{ij}(q) ξ^i(q) v^j` by the chain and product rules;
substitute `g_{ij} a^j = −Γ_{ijk} v^j v^k = −∂_v g_{ij} v^j + ½ ∂_i g_{jk} v^j v^k`; the remainder is
`g_{ij} (∂_v ξ^i) v^j + ½ (ξ·∂ g_{jk}) v^j v^k`, which is half the Killing equation contracted with
`v^j v^k` (symmetry of `g` merges the two `∂ξ` terms). Integration over the interval uses
`constant_of_has_deriv_right_zero`. Translation invariance gives `∂_c g_{jk} = 0` by uniqueness of
the derivative of a constant function. Part II: smoothness of `schMetric` on `schU` is Lightlike's
`isCoordMetric_sch`; the two charges are read off the diagonal metric; the radial equation is
`g(v, v) = −κ` multiplied by `1 − 2M/r`; the potential is written in `u = 1/r` and differentiated
with `hasDerivAt_inv`; the circular and stability conditions are polynomial algebra, the key
identity being `(r − 3M)(−2Mr² + 3L²r − 12ML²) = Mr²(r − 6M)` when `L²(r − 3M) = Mr²`.

**Not covered.** The manifold-level Killing equation and chart independence (the Killing equation
is the coordinate Lie-derivative condition with Fréchet derivatives, not GR-25's covariant form;
the two agree mathematically but no Lean bridge is given); existence of geodesics; confinement of
Schwarzschild orbits to the equatorial plane (the radial equation assumes `θ = π/2`, `θ̇ = 0` at the
instant considered); the derivation `r̈ = −V′(r)/2` and the identification of a critical point of
`V` with an actual circular geodesic; nonlinear stability and the behaviour at `r = 6M` beyond
`V″ = 0`; the null `E/L` impact-parameter form; Kerr. Part II assumes `M > 0`.

Catalogue id: GR-49 (proposed).
-/

open Set Filter Topology Real

noncomputable section

namespace Coelestis.GeneralRelativity

/-! ## Part I: Killing charges in a coordinate chart -/

/-- The Killing charge `g(ξ, w) = g_{ij}(x) ξ^i(x) w^j` at the point `x` with velocity `w`. -/
def killingCharge {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → Fin n → ℝ) (x w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, g x i j * ξ x i * w j

/-- Killing's equation at `x` in coordinates: the Lie derivative of the metric along `ξ` vanishes,
`ξ^i ∂_i g_{jk} + g_{ik} ∂_j ξ^i + g_{ji} ∂_k ξ^i = 0`, with Fréchet derivatives at `x`. -/
def IsCoordKillingAt {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ j k, fderiv ℝ (fun y ↦ g y j k) x (ξ x) +
      ∑ i, g x i k * fderiv ℝ (fun y ↦ ξ y i) x (Pi.single j 1) +
      ∑ i, g x j i * fderiv ℝ (fun y ↦ ξ y i) x (Pi.single k 1) = 0

/-- The lowered geodesic equation `g_{ij} a^j + Γ_{ijk} w^j w^k = 0` at the point `x` with
velocity `w` and acceleration `a`, using GR-04's Christoffel symbols of the first kind built from
the Fréchet derivatives of the metric coefficients at `x`. -/
def IsLoweredGeodesicAt {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x w a : Fin n → ℝ) : Prop :=
  ∀ i, ∑ j, g x i j * a j +
    ∑ j, ∑ k, metricChristoffelLower (fun j k ↦ fderiv ℝ (fun y ↦ g y j k) x) i j k *
      w j * w k = 0

/-! ## Part II: Schwarzschild -/

/-- The Killing energy `E = (1 − 2M/r) ṫ` at `y = (t, r, θ, φ)` with velocity `w`. -/
def schwarzschildEnergy (M : ℝ) (y w : Fin 4 → ℝ) : ℝ :=
  (1 - 2 * M / y 1) * w 0

/-- The Killing angular momentum `L = r² sin²θ φ̇` at `y = (t, r, θ, φ)` with velocity `w`. -/
def schwarzschildAngularMomentum (y w : Fin 4 → ℝ) : ℝ :=
  y 1 ^ 2 * Real.sin (y 2) ^ 2 * w 3

/-- The Schwarzschild effective potential `V_κ(r) = (1 − 2M/r)(κ + L²/r²)`; `κ = 1` for timelike
and `κ = 0` for null geodesics. -/
def schwarzschildVeff (M κ L r : ℝ) : ℝ :=
  (1 - 2 * M / r) * (κ + L ^ 2 / r ^ 2)

/-- GR-49.1: along a curve satisfying the lowered geodesic equation, the charge `g(ξ, v)` of a
field satisfying Killing's equation has derivative zero. -/
theorem killingCharge_hasDerivAt_zero {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → Fin n → ℝ) (q v : ℝ → Fin n → ℝ) (a : Fin n → ℝ) (τ : ℝ)
    (hSymm : ∀ i j, g (q τ) i j = g (q τ) j i)
    (hMetricDiff : ∀ j k, DifferentiableAt ℝ (fun y ↦ g y j k) (q τ))
    (hFieldDiff : ∀ i, DifferentiableAt ℝ (fun y ↦ ξ y i) (q τ))
    (hVelocity : HasDerivAt q (v τ) τ)
    (hAccel : ∀ j, HasDerivAt (fun s ↦ v s j) (a j) τ)
    (hGeodesic : IsLoweredGeodesicAt g (q τ) (v τ) a)
    (hKilling : IsCoordKillingAt g ξ (q τ)) :
    HasDerivAt (fun s ↦ killingCharge g ξ (q s) (v s)) 0 τ := by
  sorry

/-- GR-49.2: the Killing charge is constant along a geodesic segment `[τ₀, τ₁]`. -/
theorem killingCharge_const {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → Fin n → ℝ) (q v a : ℝ → Fin n → ℝ) {τ₀ τ₁ : ℝ}
    (hSymm : ∀ x i j, g x i j = g x j i)
    (hMetricDiff : ∀ τ ∈ Icc τ₀ τ₁, ∀ j k, DifferentiableAt ℝ (fun y ↦ g y j k) (q τ))
    (hFieldDiff : ∀ τ ∈ Icc τ₀ τ₁, ∀ i, DifferentiableAt ℝ (fun y ↦ ξ y i) (q τ))
    (hVelocity : ∀ τ ∈ Icc τ₀ τ₁, HasDerivAt q (v τ) τ)
    (hAccel : ∀ τ ∈ Icc τ₀ τ₁, ∀ j, HasDerivAt (fun s ↦ v s j) (a τ j) τ)
    (hGeodesic : ∀ τ ∈ Icc τ₀ τ₁, IsLoweredGeodesicAt g (q τ) (v τ) (a τ))
    (hKilling : ∀ τ ∈ Icc τ₀ τ₁, IsCoordKillingAt g ξ (q τ)) :
    ∀ τ ∈ Icc τ₀ τ₁, killingCharge g ξ (q τ) (v τ) = killingCharge g ξ (q τ₀) (v τ₀) := by
  sorry

/-- GR-49.3: if the metric does not depend on the coordinate `c`, the coordinate field `∂_c` is a
Killing field wherever the metric coefficients are differentiable. -/
theorem isCoordKillingAt_of_translationInvariant {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (c : Fin n)
    (hInvariant : ∀ (y : Fin n → ℝ) (s : ℝ), g (y + s • Pi.single c 1) = g y)
    (x : Fin n → ℝ) (hMetricDiff : ∀ j k, DifferentiableAt ℝ (fun y ↦ g y j k) x) :
    IsCoordKillingAt g (fun _ ↦ Pi.single c 1) x := by
  sorry

/-- GR-49.4: along a geodesic segment in the Schwarzschild exterior the energy
`E = (1 − 2M/r) ṫ` and the angular momentum `L = r² sin²θ φ̇` are constant. -/
theorem schwarzschild_energy_angularMomentum_conserved {M : ℝ} (hM : 0 < M) {τ₀ τ₁ : ℝ}
    (q v a : ℝ → Fin 4 → ℝ)
    (hExterior : ∀ τ ∈ Icc τ₀ τ₁, q τ ∈ Lightlike.schU M)
    (hVelocity : ∀ τ ∈ Icc τ₀ τ₁, HasDerivAt q (v τ) τ)
    (hAccel : ∀ τ ∈ Icc τ₀ τ₁, ∀ j, HasDerivAt (fun s ↦ v s j) (a τ j) τ)
    (hGeodesic : ∀ τ ∈ Icc τ₀ τ₁,
      IsLoweredGeodesicAt (Lightlike.schMetric M) (q τ) (v τ) (a τ)) :
    ∀ τ ∈ Icc τ₀ τ₁,
      schwarzschildEnergy M (q τ) (v τ) = schwarzschildEnergy M (q τ₀) (v τ₀) ∧
      schwarzschildAngularMomentum (q τ) (v τ) =
        schwarzschildAngularMomentum (q τ₀) (v τ₀) := by
  sorry

/-- GR-49.5: at an equatorial state with `g(v, v) = −κ`, `ṙ² + V_κ(r) = E²`. -/
theorem schwarzschild_radial_equation (M κ : ℝ) (y w : Fin 4 → ℝ) (hr : y 1 ≠ 0)
    (hHorizon : 1 - 2 * M / y 1 ≠ 0) (hEquator : y 2 = π / 2) (hPolar : w 2 = 0)
    (hNorm : ∑ i, ∑ j, Lightlike.schMetric M y i j * w i * w j = -κ) :
    w 1 ^ 2 + schwarzschildVeff M κ (schwarzschildAngularMomentum y w) (y 1) =
      schwarzschildEnergy M y w ^ 2 := by
  sorry

/-- GR-49.6: the radial derivative of the effective potential. -/
theorem hasDerivAt_schwarzschildVeff (M κ L : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (schwarzschildVeff M κ L)
      (2 * (M * κ * r ^ 2 - L ^ 2 * r + 3 * M * L ^ 2) / r ^ 4) r := by
  sorry

theorem deriv_schwarzschildVeff (M κ L : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (schwarzschildVeff M κ L) r =
      2 * (M * κ * r ^ 2 - L ^ 2 * r + 3 * M * L ^ 2) / r ^ 4 := by
  sorry

/-- GR-49.6: the second radial derivative of the effective potential. -/
theorem deriv2_schwarzschildVeff (M κ L : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (schwarzschildVeff M κ L)) r =
      2 * (-2 * M * κ * r ^ 2 + 3 * L ^ 2 * r - 12 * M * L ^ 2) / r ^ 5 := by
  sorry

/-- GR-49.7: the timelike circular-orbit condition `L²(r − 3M) = Mr²`. -/
theorem timelike_circular_iff {M L r : ℝ} (hr : 0 < r) :
    deriv (schwarzschildVeff M 1 L) r = 0 ↔ L ^ 2 * (r - 3 * M) = M * r ^ 2 := by
  sorry

/-- GR-49.8: timelike circular orbits exist exactly at radii `r > 3M`. -/
theorem timelike_circular_exists_iff {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    (∃ L, deriv (schwarzschildVeff M 1 L) r = 0) ↔ 3 * M < r := by
  sorry

/-- GR-49.9: a timelike circular orbit is linearly stable iff `r > 6M` and marginal iff `r = 6M`
(innermost stable circular orbit). -/
theorem timelike_circular_stability {M L r : ℝ} (hM : 0 < M) (hr : 3 * M < r)
    (hCircular : deriv (schwarzschildVeff M 1 L) r = 0) :
    (0 < deriv (deriv (schwarzschildVeff M 1 L)) r ↔ 6 * M < r) ∧
      (deriv (deriv (schwarzschildVeff M 1 L)) r = 0 ↔ r = 6 * M) := by
  sorry

/-- GR-49.10: the only circular null orbit is the photon sphere `r = 3M`. -/
theorem null_circular_iff {M L r : ℝ} (hL : L ≠ 0) (hr : 0 < r) :
    deriv (schwarzschildVeff M 0 L) r = 0 ↔ r = 3 * M := by
  sorry

/-- GR-49.11: the photon sphere is a maximum of the null effective potential. -/
theorem null_circular_unstable {M L : ℝ} (hM : 0 < M) (hL : L ≠ 0) :
    deriv (deriv (schwarzschildVeff M 0 L)) (3 * M) < 0 := by
  sorry

end Coelestis.GeneralRelativity
