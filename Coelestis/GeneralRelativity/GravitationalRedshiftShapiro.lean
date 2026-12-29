import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# GR-20 · Gravitational redshift in a static spacetime and the Shapiro time delay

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
  have hIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  rw [← integral_eq_sub_of_hasDerivAt (by rwa [hIcc]) hIntegrable]
  refine integral_congr ?_
  intro s hs
  rw [hIcc] at hs
  have hg := hgttNeg s hs
  have hq : q (x s) (v s) / -gtt (x s) = t' s ^ 2 := by
    rw [div_eq_iff (by linarith)]
    linarith [hNull s hs]
  simp only
  rw [hq, Real.sqrt_sq (hFuture s hs)]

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
  have hE : 0 < √(-gE) := Real.sqrt_pos.2 (by linarith)
  have hR : 0 < √(-gR) := Real.sqrt_pos.2 (by linarith)
  have hratio : √(gE / gR) = √(-gE) / √(-gR) := by
    rw [← neg_div_neg_eq, Real.sqrt_div' _ (by linarith)]
  have hk := hEmit k
  unfold staticProperTime at hk ⊢
  have hΔ : tE (k + 1) - tE k = 1 / (νE * √(-gE)) := by
    field_simp
    field_simp at hk
    linarith
  rw [hTravel, hTravel, hratio]
  have : √(-gR) * (tE (k + 1) + D) - √(-gR) * (tE k + D) = √(-gR) * (tE (k + 1) - tE k) := by
    ring
  rw [this, hΔ]
  field_simp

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
  have hpos : ∀ r, 2 * M < r → 0 < 1 - 2 * M / r := by
    intro r hr
    rw [sub_pos, div_lt_one (by linarith)]; exact hr
  have h := static_redshift (-(1 - 2 * M / rE)) (-(1 - 2 * M / rR)) νE D tE tR
    (by linarith [hpos rE hrE]) (by linarith [hpos rR hrR]) hνE hEmit hTravel k
  rwa [neg_div_neg_eq] at h

/-- **GR-20.4.** For `M > 0` and `2M < rE < rR`, the Schwarzschild frequency ratio
`√((1 − 2M/rE)/(1 − 2M/rR))` is strictly below `1`: light climbing outward is redshifted. -/
theorem schwarzschild_redshift_lt_one (M rE rR : ℝ) (hM : 0 < M) (hrE : 2 * M < rE)
    (hrErR : rE < rR) : √((1 - 2 * M / rE) / (1 - 2 * M / rR)) < 1 := by
  have hrE0 : 0 < rE := by linarith
  have hrR0 : 0 < rR := by linarith
  have hR : 0 < 1 - 2 * M / rR := by
    rw [sub_pos, div_lt_one hrR0]; linarith
  have hlt : 2 * M / rR < 2 * M / rE := div_lt_div_of_pos_left (by linarith) hrE0 hrErR
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hR]
  linarith

/-! ### Shapiro delay -/

/-- **GR-20.5.** First-order light-cone speed. In the weak-field metric
`−(1 − 2M/r) dt² + (1 + 2M/r) |dx|²` the null condition gives
`dt/dl = √((1 + 2M/r)/(1 − 2M/r))`; for `0 ≤ M` and `4M ≤ r` this exceeds `1 + 2M/r` by at least
`0` and at most `8M²/r²`. -/
theorem weakField_lightCone_firstOrder (M r : ℝ) (hM : 0 ≤ M) (hr : 0 < r)
    (hFar : 4 * M ≤ r) :
    0 ≤ √((1 + 2 * M / r) / (1 - 2 * M / r)) - (1 + 2 * M / r) ∧
      √((1 + 2 * M / r) / (1 - 2 * M / r)) - (1 + 2 * M / r) ≤ 8 * M ^ 2 / r ^ 2 := by
  set u := 2 * M / r with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hr.le
  have hu1 : u ≤ 1 / 2 := by
    rw [hu, div_le_iff₀ hr]; linarith
  have hden : 0 < 1 - u := by linarith
  have h8 : 8 * M ^ 2 / r ^ 2 = 2 * u ^ 2 := by
    rw [hu]; field_simp; ring
  rw [h8]
  constructor
  · rw [sub_nonneg, Real.le_sqrt (by linarith) (div_nonneg (by linarith) hden.le),
      le_div_iff₀ hden]
    nlinarith
  · have hle : √((1 + u) / (1 - u)) ≤ (1 + u) * (1 + u ^ 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hden]
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have hu4 : u ^ 4 ≤ u ^ 2 * (1 / 4) := by nlinarith
      nlinarith [mul_nonneg hu0 hu0, pow_nonneg hu0 3, pow_nonneg hu0 4, pow_nonneg hu0 5,
        pow_nonneg hu0 6, pow_nonneg hu0 7]
    nlinarith [pow_nonneg hu0 3]

/-- One-way first-order coordinate travel time of light along the straight line at impact
parameter `b` from `x = −x₁` to `x = x₂` past a mass `M` at the origin:
`∫ (1 + 2M/√(x² + b²)) dx`. -/
noncomputable def shapiroOneWay (M b x₁ x₂ : ℝ) : ℝ :=
  ∫ x in (-x₁)..x₂, (1 + 2 * M / √(x ^ 2 + b ^ 2))

/-- Round-trip excess (radar echo retracing the path): twice the one-way time minus the flat-space
time `2 (x₁ + x₂)`. -/
noncomputable def shapiroExcess (M b x₁ x₂ : ℝ) : ℝ :=
  2 * (shapiroOneWay M b x₁ x₂ - (x₁ + x₂))

private lemma sqrt_sq_add_pos (x b : ℝ) (hb : 0 < b) : 0 < √(x ^ 2 + b ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

private lemma add_sqrt_pos (x b : ℝ) (hb : 0 < b) : 0 < x + √(x ^ 2 + b ^ 2) := by
  have h : |x| < √(x ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith)
  linarith [neg_abs_le x]

/-- **GR-20.6.** Closed form of the first-order one-way travel time:
`x₁ + x₂ + 2M ln((x₁ + √(x₁² + b²))(x₂ + √(x₂² + b²))/b²)` for `b > 0`. -/
theorem shapiroOneWay_eq (M b x₁ x₂ : ℝ) (hb : 0 < b) :
    shapiroOneWay M b x₁ x₂ = (x₁ + x₂) +
      2 * M * Real.log ((x₁ + √(x₁ ^ 2 + b ^ 2)) * (x₂ + √(x₂ ^ 2 + b ^ 2)) / b ^ 2) := by
  have hderiv : ∀ x ∈ Set.uIcc (-x₁) x₂, HasDerivAt
      (fun x => x + 2 * M * Real.log (x + √(x ^ 2 + b ^ 2)))
      (1 + 2 * M / √(x ^ 2 + b ^ 2)) x := by
    intro x _
    have hS := sqrt_sq_add_pos x b hb
    have hA := add_sqrt_pos x b hb
    have hsq : HasDerivAt (fun x => √(x ^ 2 + b ^ 2)) (x / √(x ^ 2 + b ^ 2)) x := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + b ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (b ^ 2)
      convert h1.sqrt (by positivity) using 1
      field_simp
    have hlog : HasDerivAt (fun y => Real.log (y + √(y ^ 2 + b ^ 2)))
        ((1 + x / √(x ^ 2 + b ^ 2)) / (x + √(x ^ 2 + b ^ 2))) x :=
      ((hasDerivAt_id' x).add hsq).log hA.ne'
    have hsum := (hasDerivAt_id' x).add (hlog.const_mul (2 * M))
    have hval : (1 + x / √(x ^ 2 + b ^ 2)) / (x + √(x ^ 2 + b ^ 2)) = 1 / √(x ^ 2 + b ^ 2) := by
      rw [div_eq_div_iff hA.ne' hS.ne']
      field_simp
      ring
    rw [hval] at hsum
    convert hsum using 1
    ring
  have hcont : ContinuousOn (fun x : ℝ => 1 + 2 * M / √(x ^ 2 + b ^ 2)) (Set.uIcc (-x₁) x₂) := by
    refine ContinuousOn.add continuousOn_const (ContinuousOn.div continuousOn_const ?_ ?_)
    · exact (Continuous.sqrt (by continuity)).continuousOn
    · intro x _; exact (sqrt_sq_add_pos x b hb).ne'
  unfold shapiroOneWay
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have h1 := add_sqrt_pos x₁ b hb
  have h2 := add_sqrt_pos x₂ b hb
  have h1' := add_sqrt_pos (-x₁) b hb
  have hprod : (-x₁ + √((-x₁) ^ 2 + b ^ 2)) * (x₁ + √(x₁ ^ 2 + b ^ 2)) = b ^ 2 := by
    rw [neg_sq]
    have := Real.sq_sqrt (show 0 ≤ x₁ ^ 2 + b ^ 2 by positivity)
    nlinarith
  have hb2 : (0 : ℝ) < b ^ 2 := by positivity
  have hneg : -x₁ + √((-x₁) ^ 2 + b ^ 2) = b ^ 2 / (x₁ + √(x₁ ^ 2 + b ^ 2)) := by
    rw [eq_div_iff h1.ne', hprod]
  rw [hneg, Real.log_div hb2.ne' h1.ne', Real.log_div (by positivity) hb2.ne',
    Real.log_mul h1.ne' h2.ne']
  ring

private lemma log_half_add_bound (b r : ℝ) (hb : 0 < b) (hbr : b ≤ r) :
    |Real.log ((√(r ^ 2 - b ^ 2) + r) / (2 * r))| ≤ b ^ 2 / r ^ 2 := by
  have hr : 0 < r := lt_of_lt_of_le hb hbr
  set x := √(r ^ 2 - b ^ 2) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxsq : x ^ 2 = r ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hxr : x ≤ r := by nlinarith
  have hlow : 1 - b ^ 2 / (2 * r ^ 2) ≤ (x + r) / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]
    have : x * r ≥ x ^ 2 := by nlinarith
    field_simp
    nlinarith
  have hup : (x + r) / (2 * r) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hb2 : b ^ 2 / r ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  set y := (x + r) / (2 * r) with hy
  have hyhalf : 1 / 2 ≤ y := by
    have : b ^ 2 / (2 * r ^ 2) = (b ^ 2 / r ^ 2) / 2 := by field_simp
    linarith
  have hy0 : 0 < y := by linarith
  rw [abs_le]
  constructor
  · have hlog := Real.one_sub_inv_le_log_of_pos hy0
    have hinv : 1 - y⁻¹ ≥ -(b ^ 2 / r ^ 2) := by
      have : 1 - y⁻¹ = -((1 - y) / y) := by field_simp; ring
      rw [this, ge_iff_le, neg_le_neg_iff, div_le_iff₀ hy0]
      have : b ^ 2 / (2 * r ^ 2) = (b ^ 2 / r ^ 2) / 2 := by field_simp
      nlinarith
    linarith
  · have := Real.log_le_sub_one_of_pos hy0
    have : 0 ≤ b ^ 2 / r ^ 2 := by positivity
    linarith

/-- **GR-20.7.** Shapiro round-trip delay with an explicit error bound. Emitter and reflector at
distances `r₁, r₂ ≥ b > 0` from the mass `M ≥ 0` sit at `x = −√(r₁² − b²)` and
`x = √(r₂² − b²)` on the line of impact parameter `b`; then
`|Δt_excess − 4M ln(4 r₁ r₂ / b²)| ≤ 4M b² (1/r₁² + 1/r₂²)`. -/
theorem shapiro_delay (M b r₁ r₂ : ℝ) (hM : 0 ≤ M) (hb : 0 < b) (hb₁ : b ≤ r₁) (hb₂ : b ≤ r₂) :
    |shapiroExcess M b (√(r₁ ^ 2 - b ^ 2)) (√(r₂ ^ 2 - b ^ 2)) -
        4 * M * Real.log (4 * r₁ * r₂ / b ^ 2)| ≤
      4 * M * (b ^ 2 / r₁ ^ 2 + b ^ 2 / r₂ ^ 2) := by
  have hr₁ : 0 < r₁ := lt_of_lt_of_le hb hb₁
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hb hb₂
  have hsq : ∀ r, b ≤ r → √(r ^ 2 - b ^ 2) ^ 2 + b ^ 2 = r ^ 2 := by
    intro r hr
    rw [Real.sq_sqrt (by nlinarith)]; ring
  have hpos : ∀ r, b ≤ r → 0 < √(r ^ 2 - b ^ 2) + r := by
    intro r hr; have := Real.sqrt_nonneg (r ^ 2 - b ^ 2); linarith
  unfold shapiroExcess
  rw [shapiroOneWay_eq M b _ _ hb, hsq r₁ hb₁, hsq r₂ hb₂, Real.sqrt_sq hr₁.le,
    Real.sqrt_sq hr₂.le]
  have hb2 : (0 : ℝ) < b ^ 2 := by positivity
  have p1 := hpos r₁ hb₁
  have p2 := hpos r₂ hb₂
  have key : 2 * ((√(r₁ ^ 2 - b ^ 2) + √(r₂ ^ 2 - b ^ 2)) + 2 * M * Real.log
      ((√(r₁ ^ 2 - b ^ 2) + r₁) * (√(r₂ ^ 2 - b ^ 2) + r₂) / b ^ 2) -
      (√(r₁ ^ 2 - b ^ 2) + √(r₂ ^ 2 - b ^ 2))) - 4 * M * Real.log (4 * r₁ * r₂ / b ^ 2) =
      4 * M * (Real.log ((√(r₁ ^ 2 - b ^ 2) + r₁) / (2 * r₁)) +
        Real.log ((√(r₂ ^ 2 - b ^ 2) + r₂) / (2 * r₂))) := by
    rw [Real.log_div (by positivity) hb2.ne', Real.log_mul p1.ne' p2.ne',
      Real.log_div (by positivity) hb2.ne', Real.log_mul (by positivity) hr₂.ne',
      Real.log_mul (by norm_num) hr₁.ne', Real.log_div p1.ne' (by positivity),
      Real.log_div p2.ne' (by positivity), Real.log_mul two_ne_zero hr₁.ne',
      Real.log_mul two_ne_zero hr₂.ne', show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul two_ne_zero two_ne_zero]
    ring
  rw [key, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * M)]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact (abs_add_le _ _).trans
    (add_le_add (log_half_add_bound b r₁ hb hb₁) (log_half_add_bound b r₂ hb hb₂))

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
  have hu : 0 < 1 + M / (2 * ρ) := by positivity
  have hr : 0 < isotropicArealRadius M ρ := by unfold isotropicArealRadius; positivity
  have h1 : 1 - 2 * M / isotropicArealRadius M ρ = isotropicLapse M ρ := by
    unfold isotropicArealRadius isotropicLapse
    field_simp
    ring
  refine ⟨h1, ?_, ?_, ?_⟩
  · have h := (hasDerivAt_id' ρ).mul (((hasDerivAt_const ρ (1 : ℝ)).add
      ((hasDerivAt_const ρ M).div ((hasDerivAt_id' ρ).const_mul 2) (by positivity))).pow 2)
    unfold isotropicArealRadius
    convert h using 1
    simp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat]
    have hρ0 : ρ ≠ 0 := hρ.ne'
    norm_num
    field_simp
    ring
  · rw [h1]
    unfold isotropicConformal isotropicLapse
    field_simp
  · unfold isotropicArealRadius isotropicConformal
    ring

/-- **GR-20.9.** The isotropic Schwarzschild coefficients agree with the weak-field metric
`−(1 − 2M/ρ) dt² + (1 + 2M/ρ)|dx|²` up to `3M²/ρ²` when `0 ≤ M` and `4M ≤ ρ`:
`0 ≤ −g_tt − (1 − 2M/ρ) ≤ 3M²/ρ²` and `0 ≤ (1 + M/(2ρ))⁴ − (1 + 2M/ρ) ≤ 3M²/ρ²`. -/
theorem isotropic_weakField_bounds (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) (hFar : 4 * M ≤ ρ) :
    (0 ≤ isotropicLapse M ρ - (1 - 2 * M / ρ) ∧
      isotropicLapse M ρ - (1 - 2 * M / ρ) ≤ 3 * M ^ 2 / ρ ^ 2) ∧
    (0 ≤ isotropicConformal M ρ - (1 + 2 * M / ρ) ∧
      isotropicConformal M ρ - (1 + 2 * M / ρ) ≤ 3 * M ^ 2 / ρ ^ 2) := by
  set u := M / (2 * ρ) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 8 := by rw [hu, div_le_iff₀ (by positivity)]; linarith
  have h2 : 2 * M / ρ = 4 * u := by rw [hu]; field_simp; ring
  have h3 : 3 * M ^ 2 / ρ ^ 2 = 12 * u ^ 2 := by rw [hu]; field_simp; ring
  have hpos : 0 < 1 + u := by linarith
  have hlapse : isotropicLapse M ρ - (1 - 4 * u) = (8 * u ^ 2 + 4 * u ^ 3) / (1 + u) ^ 2 := by
    unfold isotropicLapse
    rw [← hu]
    field_simp
    ring
  unfold isotropicConformal
  rw [h2, h3, ← hu, hlapse]
  refine ⟨⟨by positivity, ?_⟩, ⟨by nlinarith [pow_nonneg hu0 3, pow_nonneg hu0 4], ?_⟩⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_nonneg hu0 3, pow_nonneg hu0 4, mul_nonneg hu0 hu0]
  · nlinarith [pow_nonneg hu0 3, pow_nonneg hu0 4, mul_nonneg hu0 hu0]

private lemma isotropicSpeed_eq (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) (hFar : 4 * M ≤ ρ) :
    isotropicSpeed M ρ = (1 + M / (2 * ρ)) ^ 3 / (1 - M / (2 * ρ)) := by
  set u := M / (2 * ρ) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 8 := by rw [hu, div_le_iff₀ (by positivity)]; linarith
  have hd : 0 < 1 - u := by linarith
  have hp : 0 < 1 + u := by linarith
  unfold isotropicSpeed isotropicConformal isotropicLapse
  rw [← hu]
  have : (1 + u) ^ 4 / ((1 - u) / (1 + u)) ^ 2 = ((1 + u) ^ 3 / (1 - u)) ^ 2 := by
    field_simp
  rw [this, Real.sqrt_sq (by positivity)]

/-- **GR-20.10.** Light-cone speed of Schwarzschild in isotropic coordinates:
`dt/dl = (1 + M/(2ρ))³/(1 − M/(2ρ))`, which equals the weak-field `1 + 2M/ρ` up to `3M²/ρ²` for
`0 ≤ M`, `4M ≤ ρ`. -/
theorem isotropicSpeed_firstOrder (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) (hFar : 4 * M ≤ ρ) :
    isotropicSpeed M ρ = (1 + M / (2 * ρ)) ^ 3 / (1 - M / (2 * ρ)) ∧
      0 ≤ isotropicSpeed M ρ - (1 + 2 * M / ρ) ∧
      isotropicSpeed M ρ - (1 + 2 * M / ρ) ≤ 3 * M ^ 2 / ρ ^ 2 := by
  rw [isotropicSpeed_eq M ρ hM hρ hFar]
  refine ⟨rfl, ?_⟩
  set u := M / (2 * ρ) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 8 := by rw [hu, div_le_iff₀ (by positivity)]; linarith
  have h2 : 2 * M / ρ = 4 * u := by rw [hu]; field_simp; ring
  have h3 : 3 * M ^ 2 / ρ ^ 2 = 12 * u ^ 2 := by rw [hu]; field_simp; ring
  have hd : 0 < 1 - u := by linarith
  have hdiff : (1 + u) ^ 3 / (1 - u) - (1 + 4 * u) = (7 * u ^ 2 + u ^ 3) / (1 - u) := by
    field_simp
    ring
  rw [h2, h3, hdiff]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hd]
  nlinarith [pow_nonneg hu0 3, mul_nonneg hu0 hu0]

/-- One-way coordinate travel time along the straight line at impact parameter `b`, from
`x = −x₁` to `x = x₂`, in the Schwarzschild metric in isotropic coordinates (mass at the origin,
isotropic distance `√(x² + b²)`): `∫ (dt/dl) dx`. -/
noncomputable def shapiroOneWayIsotropic (M b x₁ x₂ : ℝ) : ℝ :=
  ∫ x in (-x₁)..x₂, isotropicSpeed M √(x ^ 2 + b ^ 2)

/-- Round-trip excess over the flat time `2 (x₁ + x₂)` in the isotropic Schwarzschild metric. -/
noncomputable def shapiroExcessIsotropic (M b x₁ x₂ : ℝ) : ℝ :=
  2 * (shapiroOneWayIsotropic M b x₁ x₂ - (x₁ + x₂))

private lemma isoSqrt_pos (x b : ℝ) (hb : 0 < b) : 0 < √(x ^ 2 + b ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

private lemma isoSqrt_ge (x b : ℝ) (hb : 0 < b) : b ≤ √(x ^ 2 + b ^ 2) := by
  calc b = √(b ^ 2) := (Real.sqrt_sq hb.le).symm
    _ ≤ √(x ^ 2 + b ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

private lemma isoSpeed_continuousOn (M b : ℝ) (hM : 0 ≤ M) (hb : 0 < b) (hFar : 4 * M ≤ b)
    (s : Set ℝ) :
    ContinuousOn (fun x => isotropicSpeed M √(x ^ 2 + b ^ 2)) s := by
  have heq : (fun x => isotropicSpeed M √(x ^ 2 + b ^ 2)) = fun x =>
      (1 + M / (2 * √(x ^ 2 + b ^ 2))) ^ 3 / (1 - M / (2 * √(x ^ 2 + b ^ 2))) := by
    funext x
    exact isotropicSpeed_eq M _ hM (isoSqrt_pos x b hb) (hFar.trans (isoSqrt_ge x b hb))
  rw [heq]
  have hs : Continuous fun x : ℝ => √(x ^ 2 + b ^ 2) := by fun_prop
  refine Continuous.continuousOn (Continuous.div ?_ ?_ ?_)
  · exact (continuous_const.add (continuous_const.div (continuous_const.mul hs)
      (fun x => (mul_pos two_pos (isoSqrt_pos x b hb)).ne'))).pow 3
  · exact continuous_const.sub (continuous_const.div (continuous_const.mul hs)
      (fun x => (mul_pos two_pos (isoSqrt_pos x b hb)).ne'))
  · intro x
    have hρ := isoSqrt_pos x b hb
    have hge := isoSqrt_ge x b hb
    have : M / (2 * √(x ^ 2 + b ^ 2)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hpos : 0 < 1 - M / (2 * √(x ^ 2 + b ^ 2)) := by linarith
    exact hpos.ne'

private lemma integral_inv_sq_add_le (b x₁ x₂ : ℝ) (hb : 0 < b) :
    ∫ x in (-x₁)..x₂, 1 / (x ^ 2 + b ^ 2) ≤ π / b := by
  have hderiv : ∀ x ∈ Set.uIcc (-x₁) x₂,
      HasDerivAt (fun x => Real.arctan (x / b) / b) (1 / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h : HasDerivAt (fun x => Real.arctan (x / b) / b)
        (1 / (1 + (x / b) ^ 2) * (1 / b) / b) x :=
      (((hasDerivAt_id' x).div_const b).arctan).div_const b
    convert h using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun x : ℝ => 1 / (x ^ 2 + b ^ 2)) (Set.uIcc (-x₁) x₂) :=
    (Continuous.div continuous_const (by fun_prop : Continuous fun x : ℝ => x ^ 2 + b ^ 2)
      (fun x => by positivity)).continuousOn
  rw [integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, ← sub_div,
    div_le_div_iff_of_pos_right hb]
  linarith [Real.arctan_lt_pi_div_two (x₂ / b), Real.neg_pi_div_two_lt_arctan (-x₁ / b)]

/-- **GR-20.11.** The exact straight-line travel time in Schwarzschild (isotropic coordinates)
exceeds the first-order weak-field time `shapiroOneWay` by at least `0` and at most `3π M²/b`,
for `0 ≤ M`, `4M ≤ b` and `−x₁ ≤ x₂`. -/
theorem shapiroOneWayIsotropic_firstOrder (M b x₁ x₂ : ℝ) (hM : 0 ≤ M) (hb : 0 < b)
    (hFar : 4 * M ≤ b) (hx : -x₁ ≤ x₂) :
    0 ≤ shapiroOneWayIsotropic M b x₁ x₂ - shapiroOneWay M b x₁ x₂ ∧
      shapiroOneWayIsotropic M b x₁ x₂ - shapiroOneWay M b x₁ x₂ ≤ 3 * π * M ^ 2 / b := by
  have hiso : IntervalIntegrable (fun x => isotropicSpeed M √(x ^ 2 + b ^ 2)) volume (-x₁) x₂ :=
    (isoSpeed_continuousOn M b hM hb hFar _).intervalIntegrable
  have hfirst : IntervalIntegrable (fun x : ℝ => 1 + 2 * M / √(x ^ 2 + b ^ 2)) volume (-x₁) x₂ :=
    (continuous_const.add (Continuous.div continuous_const
      (by fun_prop : Continuous fun x : ℝ => √(x ^ 2 + b ^ 2))
      (fun x => (isoSqrt_pos x b hb).ne'))).continuousOn.intervalIntegrable
  have hdiff : shapiroOneWayIsotropic M b x₁ x₂ - shapiroOneWay M b x₁ x₂ =
      ∫ x in (-x₁)..x₂, (isotropicSpeed M √(x ^ 2 + b ^ 2) - (1 + 2 * M / √(x ^ 2 + b ^ 2))) := by
    unfold shapiroOneWayIsotropic shapiroOneWay
    rw [integral_sub hiso hfirst]
  have hpt : ∀ x, 0 ≤ isotropicSpeed M √(x ^ 2 + b ^ 2) - (1 + 2 * M / √(x ^ 2 + b ^ 2)) ∧
      isotropicSpeed M √(x ^ 2 + b ^ 2) - (1 + 2 * M / √(x ^ 2 + b ^ 2)) ≤
        3 * M ^ 2 * (1 / (x ^ 2 + b ^ 2)) := by
    intro x
    have h := isotropicSpeed_firstOrder M _ hM (isoSqrt_pos x b hb)
      (hFar.trans (isoSqrt_ge x b hb))
    have hsq : √(x ^ 2 + b ^ 2) ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    rw [hsq] at h
    refine ⟨h.2.1, h.2.2.trans (le_of_eq ?_)⟩
    ring
  rw [hdiff]
  constructor
  · exact intervalIntegral.integral_nonneg hx (fun x _ => (hpt x).1)
  · have hbound : IntervalIntegrable (fun x : ℝ => 3 * M ^ 2 * (1 / (x ^ 2 + b ^ 2))) volume
        (-x₁) x₂ :=
      (continuous_const.mul (Continuous.div continuous_const
        (by fun_prop : Continuous fun x : ℝ => x ^ 2 + b ^ 2)
        (fun x => by positivity))).continuousOn.intervalIntegrable
    calc ∫ x in (-x₁)..x₂, (isotropicSpeed M √(x ^ 2 + b ^ 2) - (1 + 2 * M / √(x ^ 2 + b ^ 2)))
        ≤ ∫ x in (-x₁)..x₂, 3 * M ^ 2 * (1 / (x ^ 2 + b ^ 2)) :=
          intervalIntegral.integral_mono_on hx (hiso.sub hfirst) hbound (fun x _ => (hpt x).2)
      _ = 3 * M ^ 2 * ∫ x in (-x₁)..x₂, 1 / (x ^ 2 + b ^ 2) := integral_const_mul _ _
      _ ≤ 3 * M ^ 2 * (π / b) :=
          mul_le_mul_of_nonneg_left (integral_inv_sq_add_le b x₁ x₂ hb) (by positivity)
      _ = 3 * π * M ^ 2 / b := by ring

/-- **GR-20.12.** Shapiro round-trip delay in the Schwarzschild metric (isotropic coordinates,
undeflected straight ray). Emitter and reflector at isotropic distances `r₁, r₂ ≥ b` with
`0 ≤ M`, `4M ≤ b`: `|Δt_excess − 4M ln(4 r₁ r₂/b²)| ≤ 4M b² (1/r₁² + 1/r₂²) + 6π M²/b`. -/
theorem shapiro_delay_schwarzschild (M b r₁ r₂ : ℝ) (hM : 0 ≤ M) (hb : 0 < b)
    (hFar : 4 * M ≤ b) (hb₁ : b ≤ r₁) (hb₂ : b ≤ r₂) :
    |shapiroExcessIsotropic M b (√(r₁ ^ 2 - b ^ 2)) (√(r₂ ^ 2 - b ^ 2)) -
        4 * M * Real.log (4 * r₁ * r₂ / b ^ 2)| ≤
      4 * M * (b ^ 2 / r₁ ^ 2 + b ^ 2 / r₂ ^ 2) + 6 * π * M ^ 2 / b := by
  have hx : -√(r₁ ^ 2 - b ^ 2) ≤ √(r₂ ^ 2 - b ^ 2) := by
    have := Real.sqrt_nonneg (r₁ ^ 2 - b ^ 2)
    have := Real.sqrt_nonneg (r₂ ^ 2 - b ^ 2)
    linarith
  have h1 := shapiroOneWayIsotropic_firstOrder M b _ _ hM hb hFar hx
  have h2 := shapiro_delay M b r₁ r₂ hM hb hb₁ hb₂
  have hsplit : shapiroExcessIsotropic M b (√(r₁ ^ 2 - b ^ 2)) (√(r₂ ^ 2 - b ^ 2)) =
      shapiroExcess M b (√(r₁ ^ 2 - b ^ 2)) (√(r₂ ^ 2 - b ^ 2)) +
        2 * (shapiroOneWayIsotropic M b (√(r₁ ^ 2 - b ^ 2)) (√(r₂ ^ 2 - b ^ 2)) -
          shapiroOneWay M b (√(r₁ ^ 2 - b ^ 2)) (√(r₂ ^ 2 - b ^ 2))) := by
    unfold shapiroExcessIsotropic shapiroExcess
    ring
  have hπ : 0 ≤ 6 * π * M ^ 2 / b := by positivity
  rw [hsplit]
  rw [abs_le] at h2 ⊢
  have e : 6 * π * M ^ 2 / b = 2 * (3 * π * M ^ 2 / b) := by ring
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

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
  set L := x₁ + x₂ with hL
  have hlapse : ∀ ρ, 0 < ρ → 4 * M ≤ ρ → 0 < isotropicLapse M ρ := by
    intro ρ hρ hρM
    have h := (isotropic_weakField_bounds M ρ hM hρ hρM).1.1
    have : 2 * M / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ]; linarith
    linarith
  have hT := static_null_travelTime (E := ℝ × ℝ)
    (fun p => -isotropicLapse M √(p.1 ^ 2 + p.2 ^ 2))
    (fun p v => isotropicConformal M √(p.1 ^ 2 + p.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2))
    (fun s => (-x₁ + s * L, b)) (fun _ => (L, 0)) t t'
    (fun s _ => by
      have := hlapse _ (isoSqrt_pos (-x₁ + s * L) b hb)
        (hFar.trans (isoSqrt_ge (-x₁ + s * L) b hb))
      simpa using this)
    hDeriv hIntegrable (fun s hs => by simpa using hNull s hs) hFuture
  rw [hT]
  have hint : ∀ s : ℝ, √(isotropicConformal M √((-x₁ + s * L) ^ 2 + b ^ 2) * (L ^ 2 + 0 ^ 2) /
      -(-isotropicLapse M √((-x₁ + s * L) ^ 2 + b ^ 2))) =
      L * isotropicSpeed M √((L * s + -x₁) ^ 2 + b ^ 2) := by
    intro s
    rw [neg_neg, show (L ^ 2 + 0 ^ 2 : ℝ) = L ^ 2 by ring, mul_comm _ (L ^ 2), mul_div_assoc,
      Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hx, isotropicSpeed,
      show -x₁ + s * L = L * s + -x₁ by ring]
  simp only [hint]
  rw [intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.mul_integral_comp_mul_add (a := 0) (b := 1)
    (f := fun y => isotropicSpeed M √(y ^ 2 + b ^ 2)) L (-x₁)
  rw [hsub]
  unfold shapiroOneWayIsotropic
  congr 1 <;> ring

end Coelestis.GeneralRelativity
