import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# GR-20 · Gravitational redshift in a static spacetime and the Shapiro time delay (statement)

**Theory.** (i) *Redshift.* In a static spacetime, light signals sent between two static observers
take the same coordinate time for every emission, while each static observer's clock runs at the
rate `dτ = √(−g_tt) dt`. Hence a periodic signal of proper frequency `ν_e` at the emitter is
received with proper frequency `ν_r = ν_e √(g_tt(e) / g_tt(r))`, exactly; in Schwarzschild,
`ν_r / ν_e = √((1 − 2M/r_e) / (1 − 2M/r_r))`, a redshift for light climbing out of the potential.
(ii) *Shapiro delay.* A radar signal passing a mass `M` at impact parameter `b` and echoed back is
delayed, to first order in `M`, by `4M ln(4 r₁ r₂ / b²)` (units `G = c = 1`; in SI units
`(4GM/c³) ln(4 r₁ r₂ / b²)`) when `b ≪ r₁, r₂`.

**Setting and conventions.** Units `G = c = 1`, signature `(−, +, +, +)`.

* *Static metric.* Coordinates `(t, x)` with `x` in a real normed space `E`; the metric is
  `g_tt(x) dt² + q_x(dx, dx)` with no `dt dx` cross term and coefficients independent of `t`.
  Only the two coefficient functions `g_tt : E → ℝ` and `q : E → E → ℝ` (the spatial quadratic
  form, evaluated on the spatial velocity) enter; `g_tt < 0` along the curves considered.
* *Static observers.* An observer at fixed `x` with `g_tt(x) < 0` reads proper time
  `staticProperTime (g_tt x) t = √(−g_tt x) · t` at coordinate time `t` (the defining relation
  `dτ² = −g_tt dt²` along `dx = 0`, with the clock's zero at `t = 0`).
* *Signals.* A wave crest is a future-directed null curve `λ ↦ (t(λ), x(λ))`, `λ ∈ [0, 1]`, with
  spatial velocity `v(λ)`. GR-20.1 shows its coordinate travel time depends only on the spatial
  path; GR-20.2 takes as hypothesis that every crest arrives after the same coordinate time `D`,
  i.e. all crests follow the same spatial path between the static emitter and receiver.
* *Schwarzschild.* `g_tt(r) = −(1 − 2M/r)` at areal radius `r > 2M`.
* *Shapiro, first order.* The weak-field (linearised) Schwarzschild metric in isotropic
  coordinates, `−(1 − 2M/r) dt² + (1 + 2M/r) |dx|²`. Its light cone gives
  `dt/dl = √((1 + 2M/r)/(1 − 2M/r))`, which equals `1 + 2M/r` up to `8M²/r²` (GR-20.5). The ray
  is taken to be the undeflected straight line `y = b`, `x ∈ [−x₁, x₂]` (deflection changes the
  travel time only at second order in `M`). The emitter (at distance `r₁` from the mass) and the
  reflector (at `r₂`) are at rest, and the echo retraces the same path, so the round-trip
  coordinate time is twice the one-way time. The excess is measured against the flat-space time
  `2 (x₁ + x₂)` along the same line.

**Proof sketch.** GR-20.1: the null condition with `g_tt < 0` and `dt/dλ ≥ 0` gives
`dt/dλ = √(q/(−g_tt))`; integrate by the fundamental theorem of calculus. GR-20.2: crest spacing
`Δt = 1/(ν_e √(−g_e))` is carried unchanged to the receiver, where it becomes
`√(−g_r) Δt`, and `√(g_e/g_r) = √(−g_e)/√(−g_r)`. GR-20.3/20.4 specialise. GR-20.5: square both
sides. GR-20.6: `log(x + √(x² + b²))` is an antiderivative of `1/√(x² + b²)`, and
`(√(x₁² + b²) − x₁)(√(x₁² + b²) + x₁) = b²`. GR-20.7: with `x = √(r² − b²)`,
`1 − b²/(2r²) ≤ (x + r)/(2r) ≤ 1`, and `log y ≥ 1 − 1/y`.

**Not covered.** The existence of null geodesics joining emitter and receiver, the geodesic
equation and light bending; the Killing-vector formulation of staticity (we use adapted
coordinates directly); moving emitters or receivers (Doppler terms); the exact (all-orders)
Shapiro delay, the conversion of coordinate time to the proper time of the Earth clock, and the
second-order corrections; the identification of the isotropic chart of GR-20.8 with the
Schwarzschild manifold of GR-07 (only the metric coefficients are transformed); the bending of the
ray in GR-20.11–GR-20.13 (the ray is taken straight); the Pound–Rebka and radar-echo experiments themselves.

Catalogue: GR-20.1–GR-20.13.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/GeneralRelativity/GravitationalRedshiftShapiro.lean` under the
same names.
-/

namespace Coelestis.GeneralRelativity

open Real intervalIntegral MeasureTheory

/-! ### Redshift -/

/-- Proper time read at coordinate time `t` by a static observer at a point where the metric
coefficient is `g_tt = gtt < 0`: `dτ = √(−g_tt) dt`, zero at `t = 0`. -/
noncomputable def staticProperTime (gtt t : ℝ) : ℝ := √(-gtt) * t

/-- **GR-20.1.** In a static metric `g_tt(x) dt² + q_x(dx, dx)`, a future-directed null curve
`λ ↦ (t(λ), x(λ))`, `λ ∈ [0, 1]`, with spatial velocity `v` has coordinate travel time
`∫₀¹ √(q_x(v, v) / (−g_tt(x))) dλ`, which depends only on the spatial path. -/
theorem static_null_travelTime {E : Type*} (gtt : E → ℝ) (q : E → E → ℝ) (x v : ℝ → E)
    (t t' : ℝ → ℝ) (hgttNeg : ∀ s ∈ Set.Icc (0 : ℝ) 1, gtt (x s) < 0)
    (hDeriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt t (t' s) s)
    (hIntegrable : IntervalIntegrable t' volume 0 1)
    (hNull : ∀ s ∈ Set.Icc (0 : ℝ) 1, gtt (x s) * t' s ^ 2 + q (x s) (v s) = 0)
    (hFuture : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ t' s) :
    t 1 - t 0 = ∫ s in (0 : ℝ)..1, √(q (x s) (v s) / -gtt (x s)) := by
  sorry

/-- **GR-20.2.** Exact gravitational redshift between static observers. The emitter (where
`g_tt = gE < 0`) sends crests one proper period `1/νE` apart at coordinate times `tE k`; every
crest reaches the receiver (where `g_tt = gR < 0`) after the same coordinate time `D`. Then the
receiver's proper time between successive crests is `1/(νE √(gE/gR))`: the received frequency is
`ν_R = ν_E √(g_tt(e)/g_tt(r))`. -/
theorem static_redshift (gE gR νE D : ℝ) (tE tR : ℕ → ℝ) (hgE : gE < 0) (hgR : gR < 0)
    (hνE : 0 < νE)
    (hEmit : ∀ k, staticProperTime gE (tE (k + 1)) - staticProperTime gE (tE k) = 1 / νE)
    (hTravel : ∀ k, tR k = tE k + D) (k : ℕ) :
    staticProperTime gR (tR (k + 1)) - staticProperTime gR (tR k) = 1 / (νE * √(gE / gR)) := by
  sorry

/-- **GR-20.3.** Schwarzschild redshift between static observers at areal radii `rE, rR > 2M`
(`g_tt = −(1 − 2M/r)`, `M ≥ 0`): the receiver's proper period is
`1/(νE √((1 − 2M/rE)/(1 − 2M/rR)))`. -/
theorem schwarzschild_redshift (M rE rR νE D : ℝ) (tE tR : ℕ → ℝ) (hM : 0 ≤ M)
    (hrE : 2 * M < rE) (hrR : 2 * M < rR) (hνE : 0 < νE)
    (hEmit : ∀ k, staticProperTime (-(1 - 2 * M / rE)) (tE (k + 1)) -
      staticProperTime (-(1 - 2 * M / rE)) (tE k) = 1 / νE)
    (hTravel : ∀ k, tR k = tE k + D) (k : ℕ) :
    staticProperTime (-(1 - 2 * M / rR)) (tR (k + 1)) -
      staticProperTime (-(1 - 2 * M / rR)) (tR k) =
      1 / (νE * √((1 - 2 * M / rE) / (1 - 2 * M / rR))) := by
  sorry

/-- **GR-20.4.** For `M > 0` and `2M < rE < rR`, the Schwarzschild frequency ratio
`√((1 − 2M/rE)/(1 − 2M/rR))` is strictly below `1`: light climbing outward is redshifted. -/
theorem schwarzschild_redshift_lt_one (M rE rR : ℝ) (hM : 0 < M) (hrE : 2 * M < rE)
    (hrErR : rE < rR) : √((1 - 2 * M / rE) / (1 - 2 * M / rR)) < 1 := by
  sorry

/-! ### Shapiro delay -/

/-- **GR-20.5.** First-order light-cone speed. In the weak-field metric
`−(1 − 2M/r) dt² + (1 + 2M/r) |dx|²` the null condition gives
`dt/dl = √((1 + 2M/r)/(1 − 2M/r))`; for `0 ≤ M` and `4M ≤ r` this exceeds `1 + 2M/r` by at least
`0` and at most `8M²/r²`. -/
theorem weakField_lightCone_firstOrder (M r : ℝ) (hM : 0 ≤ M) (hr : 0 < r)
    (hFar : 4 * M ≤ r) :
    0 ≤ √((1 + 2 * M / r) / (1 - 2 * M / r)) - (1 + 2 * M / r) ∧
      √((1 + 2 * M / r) / (1 - 2 * M / r)) - (1 + 2 * M / r) ≤ 8 * M ^ 2 / r ^ 2 := by
  sorry

/-- One-way first-order coordinate travel time of light along the straight line at impact
parameter `b` from `x = −x₁` to `x = x₂` past a mass `M` at the origin:
`∫ (1 + 2M/√(x² + b²)) dx`. -/
noncomputable def shapiroOneWay (M b x₁ x₂ : ℝ) : ℝ :=
  ∫ x in (-x₁)..x₂, (1 + 2 * M / √(x ^ 2 + b ^ 2))

/-- Round-trip excess (radar echo retracing the path): twice the one-way time minus the flat-space
time `2 (x₁ + x₂)`. -/
noncomputable def shapiroExcess (M b x₁ x₂ : ℝ) : ℝ :=
  2 * (shapiroOneWay M b x₁ x₂ - (x₁ + x₂))

/-- **GR-20.6.** Closed form of the first-order one-way travel time:
`x₁ + x₂ + 2M ln((x₁ + √(x₁² + b²))(x₂ + √(x₂² + b²))/b²)` for `b > 0`. -/
theorem shapiroOneWay_eq (M b x₁ x₂ : ℝ) (hb : 0 < b) :
    shapiroOneWay M b x₁ x₂ = (x₁ + x₂) +
      2 * M * Real.log ((x₁ + √(x₁ ^ 2 + b ^ 2)) * (x₂ + √(x₂ ^ 2 + b ^ 2)) / b ^ 2) := by
  sorry

/-- **GR-20.7.** Shapiro round-trip delay with an explicit error bound. Emitter and reflector at
distances `r₁, r₂ ≥ b > 0` from the mass `M ≥ 0` sit at `x = −√(r₁² − b²)` and
`x = √(r₂² − b²)` on the line of impact parameter `b`; then
`|Δt_excess − 4M ln(4 r₁ r₂ / b²)| ≤ 4M b² (1/r₁² + 1/r₂²)`. -/
theorem shapiro_delay (M b r₁ r₂ : ℝ) (hM : 0 ≤ M) (hb : 0 < b) (hb₁ : b ≤ r₁) (hb₂ : b ≤ r₂) :
    |shapiroExcess M b (√(r₁ ^ 2 - b ^ 2)) (√(r₂ ^ 2 - b ^ 2)) -
        4 * M * Real.log (4 * r₁ * r₂ / b ^ 2)| ≤
      4 * M * (b ^ 2 / r₁ ^ 2 + b ^ 2 / r₂ ^ 2) := by
  sorry

-- ==== appended: R-GR09-GR20-NE07 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## GR-20.8–GR-20.12 · Weak-field metric derived from Schwarzschild in isotropic coordinates -/

/-- Areal (Schwarzschild) radius `r = ρ (1 + M/(2ρ))²` of the isotropic radius `ρ`. -/
noncomputable def isotropicArealRadius (M ρ : ℝ) : ℝ := ρ * (1 + M / (2 * ρ)) ^ 2

/-- Lapse factor `−g_tt = ((1 − M/(2ρ))/(1 + M/(2ρ)))²` of the Schwarzschild metric in isotropic
coordinates. -/
noncomputable def isotropicLapse (M ρ : ℝ) : ℝ := ((1 - M / (2 * ρ)) / (1 + M / (2 * ρ))) ^ 2

/-- Conformal factor `(1 + M/(2ρ))⁴` of the spatial metric of Schwarzschild in isotropic
coordinates, `(1 + M/(2ρ))⁴ |dx|²`. -/
noncomputable def isotropicConformal (M ρ : ℝ) : ℝ := (1 + M / (2 * ρ)) ^ 4

/-- Light-cone speed `dt/dl = √((1 + M/(2ρ))⁴ / ((1 − M/(2ρ))/(1 + M/(2ρ)))²)` of the
Schwarzschild metric in isotropic coordinates (coordinate time per unit Euclidean length). -/
noncomputable def isotropicSpeed (M ρ : ℝ) : ℝ := √(isotropicConformal M ρ / isotropicLapse M ρ)

/-- **GR-20.8.** Schwarzschild in isotropic coordinates. With `r(ρ) = ρ (1 + M/(2ρ))²`, `ρ > 0`,
`M ≥ 0`: `1 − 2M/r = ((1 − M/(2ρ))/(1 + M/(2ρ)))²`, `dr/dρ = (1 − M/(2ρ))(1 + M/(2ρ))`,
`(dr/dρ)² = (1 + M/(2ρ))⁴ (1 − 2M/r)` and `r² = (1 + M/(2ρ))⁴ ρ²`. Hence
`−(1 − 2M/r) dt² + dr²/(1 − 2M/r) + r² dΩ²` becomes
`−((1 − M/(2ρ))/(1 + M/(2ρ)))² dt² + (1 + M/(2ρ))⁴ (dρ² + ρ² dΩ²)`. -/
theorem isotropic_schwarzschild (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    1 - 2 * M / isotropicArealRadius M ρ = isotropicLapse M ρ ∧
      HasDerivAt (isotropicArealRadius M) ((1 - M / (2 * ρ)) * (1 + M / (2 * ρ))) ρ ∧
      ((1 - M / (2 * ρ)) * (1 + M / (2 * ρ))) ^ 2 =
        isotropicConformal M ρ * (1 - 2 * M / isotropicArealRadius M ρ) ∧
      isotropicArealRadius M ρ ^ 2 = isotropicConformal M ρ * ρ ^ 2 := by
  sorry

/-- **GR-20.9.** The isotropic Schwarzschild coefficients agree with the weak-field metric
`−(1 − 2M/ρ) dt² + (1 + 2M/ρ)|dx|²` up to `3M²/ρ²` when `0 ≤ M` and `4M ≤ ρ`:
`0 ≤ −g_tt − (1 − 2M/ρ) ≤ 3M²/ρ²` and `0 ≤ (1 + M/(2ρ))⁴ − (1 + 2M/ρ) ≤ 3M²/ρ²`. -/
theorem isotropic_weakField_bounds (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) (hFar : 4 * M ≤ ρ) :
    (0 ≤ isotropicLapse M ρ - (1 - 2 * M / ρ) ∧
      isotropicLapse M ρ - (1 - 2 * M / ρ) ≤ 3 * M ^ 2 / ρ ^ 2) ∧
    (0 ≤ isotropicConformal M ρ - (1 + 2 * M / ρ) ∧
      isotropicConformal M ρ - (1 + 2 * M / ρ) ≤ 3 * M ^ 2 / ρ ^ 2) := by
  sorry

/-- **GR-20.10.** Light-cone speed of Schwarzschild in isotropic coordinates:
`dt/dl = (1 + M/(2ρ))³/(1 − M/(2ρ))`, which equals the weak-field `1 + 2M/ρ` up to `3M²/ρ²` for
`0 ≤ M`, `4M ≤ ρ`. -/
theorem isotropicSpeed_firstOrder (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) (hFar : 4 * M ≤ ρ) :
    isotropicSpeed M ρ = (1 + M / (2 * ρ)) ^ 3 / (1 - M / (2 * ρ)) ∧
      0 ≤ isotropicSpeed M ρ - (1 + 2 * M / ρ) ∧
      isotropicSpeed M ρ - (1 + 2 * M / ρ) ≤ 3 * M ^ 2 / ρ ^ 2 := by
  sorry

/-- One-way coordinate travel time along the straight line at impact parameter `b`, from
`x = −x₁` to `x = x₂`, in the Schwarzschild metric in isotropic coordinates (mass at the origin,
isotropic distance `√(x² + b²)`): `∫ (dt/dl) dx`. -/
noncomputable def shapiroOneWayIsotropic (M b x₁ x₂ : ℝ) : ℝ :=
  ∫ x in (-x₁)..x₂, isotropicSpeed M √(x ^ 2 + b ^ 2)

/-- Round-trip excess over the flat time `2 (x₁ + x₂)` in the isotropic Schwarzschild metric. -/
noncomputable def shapiroExcessIsotropic (M b x₁ x₂ : ℝ) : ℝ :=
  2 * (shapiroOneWayIsotropic M b x₁ x₂ - (x₁ + x₂))

/-- **GR-20.11.** The exact straight-line travel time in Schwarzschild (isotropic coordinates)
exceeds the first-order weak-field time `shapiroOneWay` by at least `0` and at most `3π M²/b`,
for `0 ≤ M`, `4M ≤ b` and `−x₁ ≤ x₂`. -/
theorem shapiroOneWayIsotropic_firstOrder (M b x₁ x₂ : ℝ) (hM : 0 ≤ M) (hb : 0 < b)
    (hFar : 4 * M ≤ b) (hx : -x₁ ≤ x₂) :
    0 ≤ shapiroOneWayIsotropic M b x₁ x₂ - shapiroOneWay M b x₁ x₂ ∧
      shapiroOneWayIsotropic M b x₁ x₂ - shapiroOneWay M b x₁ x₂ ≤ 3 * π * M ^ 2 / b := by
  sorry

/-- **GR-20.12.** Shapiro round-trip delay in the Schwarzschild metric (isotropic coordinates,
undeflected straight ray). Emitter and reflector at isotropic distances `r₁, r₂ ≥ b` with
`0 ≤ M`, `4M ≤ b`: `|Δt_excess − 4M ln(4 r₁ r₂/b²)| ≤ 4M b² (1/r₁² + 1/r₂²) + 6π M²/b`. -/
theorem shapiro_delay_schwarzschild (M b r₁ r₂ : ℝ) (hM : 0 ≤ M) (hb : 0 < b)
    (hFar : 4 * M ≤ b) (hb₁ : b ≤ r₁) (hb₂ : b ≤ r₂) :
    |shapiroExcessIsotropic M b (√(r₁ ^ 2 - b ^ 2)) (√(r₂ ^ 2 - b ^ 2)) -
        4 * M * Real.log (4 * r₁ * r₂ / b ^ 2)| ≤
      4 * M * (b ^ 2 / r₁ ^ 2 + b ^ 2 / r₂ ^ 2) + 6 * π * M ^ 2 / b := by
  sorry

/-- **GR-20.13.** Coordinate travel time of light along the straight line in the isotropic
Schwarzschild metric. In the plane `(x, y)` with metric
`−((1 − M/(2ρ))/(1 + M/(2ρ)))² dt² + (1 + M/(2ρ))⁴ (dx² + dy²)`, `ρ = √(x² + y²)`, a
future-directed null curve whose spatial path is `λ ↦ (−x₁ + λ(x₁ + x₂), b)`, `λ ∈ [0, 1]`, has
coordinate travel time `shapiroOneWayIsotropic M b x₁ x₂` (composition with GR-20.1). -/
theorem isotropic_null_travelTime (M b x₁ x₂ : ℝ) (hM : 0 ≤ M) (hb : 0 < b) (hFar : 4 * M ≤ b)
    (t t' : ℝ → ℝ)
    (hDeriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt t (t' s) s)
    (hIntegrable : IntervalIntegrable t' volume 0 1)
    (hNull : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      -isotropicLapse M √((-x₁ + s * (x₁ + x₂)) ^ 2 + b ^ 2) * t' s ^ 2 +
        isotropicConformal M √((-x₁ + s * (x₁ + x₂)) ^ 2 + b ^ 2) * (x₁ + x₂) ^ 2 = 0)
    (hFuture : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ t' s) (hx : 0 ≤ x₁ + x₂) :
    t 1 - t 0 = shapiroOneWayIsotropic M b x₁ x₂ := by
  sorry

end Coelestis.GeneralRelativity
