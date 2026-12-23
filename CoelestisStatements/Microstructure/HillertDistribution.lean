import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.LeftRight
import CoelestisStatements.Microstructure.ParabolicGrainGrowth

/-!
# Hillert's self-similar grain-size distribution in three dimensions (MK-07 extension) (statement)

**Theory.** Hillert's mean-field model of normal grain growth: a grain of radius `R` in a
polycrystal whose critical radius is `R_cr(t)` grows at

  `dR/dt = α M γ (1 / R_cr − 1 / R)`,

with mobility `M > 0`, boundary energy `γ > 0` and a geometric constant `α > 0`. Grains larger than
`R_cr` grow, smaller ones shrink. In the self-similar regime `R_cr² − R_cr,0² = α M γ t / 2`, which
is the MK-07 parabolic law `parabolicRadius (α / 4) M γ R_cr,0`. In the reduced size `u = R / R_cr`
and the logarithmic time `τ = ln R_cr` each grain drifts with

  `du/dτ = v(u) = 4 (1 − 1/u) − u = −(2 − u)² / u`   (`hillertVelocity`).

For a general growth rate `d(R_cr²)/dt = c` the drift is `k (1 − 1/u) − u` with `k = 2 α M γ / c`.
Hillert's selection requires that no grain moves through the largest size: `k (1 − 1/u) − u ≤ 0` for
all `u > 0` with a zero somewhere. Then `k = 4` and the zero is the double root `u = 2`, so the size
distribution is supported in `0 < u < 2`.

**Three dimensions.** With `f(R, t) dR = N(t) P(R / R_cr) dR / R_cr` the continuity equation
`∂f/∂t + ∂(Ṙ f)/∂R = 0` and conservation of the total grain volume `N R_cr³ = const` reduce, for a
stationary `P`, to `d(v P)/du = 3 P`. Its solution on `(0, 2)` with total weight one is

  `P(u) = 24 e³ u (2 − u)⁻⁵ exp(−6 / (2 − u))`   (`hillertDensity`),

the case `β = 3` of `β (2e)^β u (2 − u)^(−(2+β)) exp(−2β / (2 − u))`. This reduction is model
input, stated in words here; the file proves the reduced equations themselves.

**Statements.**
1. *Reduced drift* (`hillertVelocity_eq`, `hillertVelocity_neg`, `hillertVelocity_two`):
   `v(u) = −(2 − u)² / u` for `u ≠ 0`, `v < 0` for `0 < u ≠ 2`, `v(2) = 0`.
2. *Selection* (`hillert_selection`): for `k > 0`, `k (1 − 1/u) − u ≤ 0` for all `u > 0` with
   a zero at some `u > 0` iff `k = 4`.
3. *Critical radius and reduced trajectories* (`hillertCriticalRadius_sq`, `hillert_reduced_drift`):
   with `R_cr = parabolicRadius (α / 4) M γ R_cr,0` (MK-07), `R_cr² − R_cr,0² = α M γ t / 2`, and every
   grain obeying the growth law has `d(R / R_cr)/dt = α M γ / (4 R_cr²) · v(R / R_cr)`.
4. *Stationary continuity equation* (`hillert_continuity`): `d(v P)/du = 3 P` on `(0, 2)`;
   the flux is `v P = 3 (F − 1)` (`hillertVelocity_mul_density`) with the distribution function
   `F(u) = 1 − 8 e³ (2 − u)⁻³ exp(−6 / (2 − u))` (`hillertCDF`, `F' = P`).
5. *Distribution* (`hillertDensity_pos`, `hillertDensity_tendsto_two`, `hillertCDF_zero`,
   `hillertCDF_tendsto_two`, `hillertDensity_integral_eq_cdf`, `hillertDensity_integral`):
   `P > 0` on `(0, 2)`, `P(u) → 0` as `u → 2⁻`, `∫₀ᵘ P = F(u)` for `0 ≤ u < 2`, and `∫₀² P = 1`.
6. *Mean size* (`hillertDensity_mean`): `∫₀² u P = 8/9`, i.e. the mean radius is `8/9` of the
   critical radius. The mean reduced size is not `1` in three dimensions (it is `1` in two).
7. *Second moment and variance* (`hillertDensity_second_moment`, `hillertDensity_variance`):
   `∫₀² u² P = 8/9`, equal to the mean, so `R_cr = ⟨R²⟩ / ⟨R⟩` (the volume-conservation
   condition); the variance of `u` is `8/81`.

**Proof sketch.** With `y = (2 − u)⁻¹`, `dy/du = y²` and `u = 2 − 1/y`; every function here is a
polynomial in `y` times `exp(−6 y)`, so the derivatives are checked by `linear_combination` against
`y (2 − u) = 1`. The integrals use the fundamental theorem of calculus with the antiderivatives
`F`, `−e³ (16 y³ − 8 y² + 4 y/3 + 2/9) exp(−6 y)` and
`−e³ (32 y³ − 32 y² + 40 y/3 − 16/9) exp(−6 y)`; the limits at `u → 2⁻` reduce to
`yⁿ exp(−6 y) → 0` as `y → ∞`. Integrability of `P` follows because it is the nonnegative derivative
of the continuous `F` on `[0, 2]`. The reduced drift is the quotient rule with MK-07.3.

**Not covered.** The derivation of the stationary equation from the continuity equation, the
self-similar ansatz and volume conservation (stated above in words); the derivation of the growth
law, of `α` and of `R_cr` from the boundary network; uniqueness of the stationary solution among
non-negative densities; the stability of the self-similar state and convergence of arbitrary
initial distributions; the two-dimensional Hillert distribution (`β = 2`); moments above the second;
comparison with measured or simulated grain-size distributions; the LSW distribution (MK-10).

Sources to be checked: Hillert (1965), Acta Metallurgica, on the theory of normal and abnormal
grain growth.

Catalogue id: MK-53 (extension of MK-07). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Real Set Filter Topology MeasureTheory

/-- Hillert's reduced drift in three dimensions, `v(u) = 4 (1 − 1/u) − u` for the reduced size
`u = R / R_cr` and the time `τ = ln R_cr`. -/
noncomputable def hillertVelocity (u : ℝ) : ℝ := 4 * (1 - 1 / u) - u

/-- The three-dimensional Hillert distribution `P(u) = 24 e³ u (2 − u)⁻⁵ exp(−6 / (2 − u))`,
meant on `0 < u < 2`. -/
noncomputable def hillertDensity (u : ℝ) : ℝ :=
  24 * exp 3 * u * (2 - u)⁻¹ ^ 5 * exp (-6 * (2 - u)⁻¹)

/-- The distribution function of the Hillert distribution,
`F(u) = 1 − 8 e³ (2 − u)⁻³ exp(−6 / (2 − u))`, meant on `0 ≤ u ≤ 2`. -/
noncomputable def hillertCDF (u : ℝ) : ℝ :=
  1 - 8 * exp 3 * (2 - u)⁻¹ ^ 3 * exp (-6 * (2 - u)⁻¹)

/-! ### The reduced drift and Hillert's selection -/

/-- **Reduced drift.** `v(u) = −(2 − u)² / u` for `u ≠ 0`. -/
theorem hillertVelocity_eq {u : ℝ} (hu : u ≠ 0) : hillertVelocity u = -(2 - u) ^ 2 / u := by
  sorry

/-- **The largest size is a fixed point.** `v(2) = 0`. -/
theorem hillertVelocity_two : hillertVelocity 2 = 0 := by
  sorry

/-- **All other grains fall behind.** `v(u) < 0` for `0 < u` and `u ≠ 2`. -/
theorem hillertVelocity_neg {u : ℝ} (hu0 : 0 < u) (hu2 : u ≠ 2) : hillertVelocity u < 0 := by
  sorry

/-- **Hillert's selection.** For `k > 0` the drift `k (1 − 1/u) − u` is nowhere positive on
`u > 0` and vanishes somewhere there exactly when `k = 4`. -/
theorem hillert_selection {k : ℝ} (hk : 0 < k) :
    ((∀ u : ℝ, 0 < u → k * (1 - 1 / u) - u ≤ 0) ∧
        ∃ u : ℝ, 0 < u ∧ k * (1 - 1 / u) - u = 0) ↔ k = 4 := by
  sorry

/-! ### Reduced trajectories (reusing MK-07) -/

/-- **Self-similar critical radius.** `R_cr = parabolicRadius (α / 4) M γ R_cr,0` obeys
`R_cr² − R_cr,0² = α M γ t / 2`. -/
theorem hillertCriticalRadius_sq {α M γ Rc₀ t : ℝ} (hα : 0 < α) (hM : 0 < M) (hγ : 0 < γ)
    (hRc₀ : 0 < Rc₀) (ht : 0 ≤ t) :
    parabolicRadius (α / 4) M γ Rc₀ t ^ 2 - Rc₀ ^ 2 = α * M * γ * t / 2 := by
  sorry

/-- **Reduced drift of a grain.** If `R` obeys Hillert's growth law
`dR/dt = α M γ (1 / R_cr − 1 / R)` at time `t ≥ 0` with `R(t) > 0`, where
`R_cr = parabolicRadius (α / 4) M γ R_cr,0`, then `u = R / R_cr` obeys
`du/dt = α M γ / (4 R_cr²) · v(u)`. -/
theorem hillert_reduced_drift {α M γ Rc₀ t : ℝ} (R : ℝ → ℝ) (hα : 0 < α) (hM : 0 < M)
    (hγ : 0 < γ) (hRc₀ : 0 < Rc₀) (ht : 0 ≤ t) (hR : 0 < R t)
    (hgrowth : HasDerivAt R
      (α * M * γ * (1 / parabolicRadius (α / 4) M γ Rc₀ t - 1 / R t)) t) :
    HasDerivAt (fun s => R s / parabolicRadius (α / 4) M γ Rc₀ s)
      (α * M * γ / (4 * parabolicRadius (α / 4) M γ Rc₀ t ^ 2) *
        hillertVelocity (R t / parabolicRadius (α / 4) M γ Rc₀ t)) t := by
  sorry

/-! ### Derivatives in `y = (2 − u)⁻¹` -/

/-- **The distribution function is an antiderivative of the density.** `F' = P` for `u ≠ 2`. -/
theorem hillertCDF_hasDerivAt {u : ℝ} (hu : u ≠ 2) :
    HasDerivAt hillertCDF (hillertDensity u) u := by
  sorry

/-! ### Limits at the largest size `u → 2⁻` -/

/-- **The density vanishes at the largest size.** `P(u) → 0` as `u → 2⁻`. -/
theorem hillertDensity_tendsto_two : Tendsto hillertDensity (𝓝[<] 2) (𝓝 0) := by
  sorry

/-- **All grains lie below the largest size.** `F(u) → 1` as `u → 2⁻`. -/
theorem hillertCDF_tendsto_two : Tendsto hillertCDF (𝓝[<] 2) (𝓝 1) := by
  sorry

/-! ### Values at `u = 0` and `u = 2` -/

/-- **No grains of zero size.** `F(0) = 0`. -/
theorem hillertCDF_zero : hillertCDF 0 = 0 := by
  sorry

/-! ### The stationary continuity equation -/

/-- **Positivity.** `P(u) > 0` for `0 < u < 2`. -/
theorem hillertDensity_pos {u : ℝ} (hu0 : 0 < u) (hu2 : u < 2) : 0 < hillertDensity u := by
  sorry

/-- **Grain flux.** `v(u) P(u) = 3 (F(u) − 1)` for `u ≠ 0, 2`: the flux of grains in size space
is minus three times the fraction of grains larger than `u`. -/
theorem hillertVelocity_mul_density {u : ℝ} (hu0 : u ≠ 0) (hu2 : u ≠ 2) :
    hillertVelocity u * hillertDensity u = 3 * (hillertCDF u - 1) := by
  sorry

/-- **Stationary continuity equation.** `d(v P)/du = 3 P` on `0 < u < 2`: in self-similar
variables the Hillert distribution is stationary while the number of grains falls as `R_cr⁻³`. -/
theorem hillert_continuity {u : ℝ} (hu0 : 0 < u) (hu2 : u < 2) :
    HasDerivAt (fun x => hillertVelocity x * hillertDensity x) (3 * hillertDensity u) u := by
  sorry

/-! ### Normalization and mean size -/

/-- **Distribution function.** `∫₀ᵘ P = F(u)` for `0 ≤ u < 2`. -/
theorem hillertDensity_integral_eq_cdf {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u < 2) :
    ∫ x in (0 : ℝ)..u, hillertDensity x = hillertCDF u := by
  sorry

/-- **Normalization.** `∫₀² P = 1`. -/
theorem hillertDensity_integral : ∫ u in (0 : ℝ)..2, hillertDensity u = 1 := by
  sorry

/-- **Mean size.** `∫₀² u P(u) du = 8/9`: the mean grain radius is `8/9` of the critical
radius. -/
theorem hillertDensity_mean : ∫ u in (0 : ℝ)..2, u * hillertDensity u = 8 / 9 := by
  sorry

/-- **Second moment.** `∫₀² u² P(u) du = 8/9`, equal to the mean: `⟨R²⟩ / ⟨R⟩ = R_cr`, the
condition that the total grain volume is conserved. The variance of `u` is
`8/9 − (8/9)² = 8/81`. -/
theorem hillertDensity_second_moment :
    ∫ u in (0 : ℝ)..2, u ^ 2 * hillertDensity u = 8 / 9 := by
  sorry

/-- **Variance.** `∫₀² u² P − (∫₀² u P)² = 8/81`. -/
theorem hillertDensity_variance :
    (∫ u in (0 : ℝ)..2, u ^ 2 * hillertDensity u) -
      (∫ u in (0 : ℝ)..2, u * hillertDensity u) ^ 2 = 8 / 81 := by
  sorry

end Coelestis.Microstructure
