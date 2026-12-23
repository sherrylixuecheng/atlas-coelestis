import CoelestisShared.Physlib.Relativity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Cosmological redshift from the propagation of successive wave crests (AC-30)

Theory. In a spatially flat FLRW universe a radial null ray obeys `c dt = a(t) dχ`, so a crest
emitted at time `s` from comoving distance `χ` reaches the comoving observer at the arrival time
`T s` fixed by `c ∫_s^{T s} dτ / a(τ) = χ`. Two crests emitted at `tₑ` and `tₑ + δₑ` arrive at
`T tₑ` and `T (tₑ + δₑ)`. From this integral condition alone, the arrival time is
differentiable with `T'(tₑ) = a(T tₑ) / a(tₑ)`, so the ratio of received to emitted crest
intervals `δ₀ / δₑ = (T (tₑ + δₑ) - T tₑ) / δₑ` tends to `a₀ / aₑ` as `δₑ → 0`. Reading
frequencies as inverse crest intervals, `νₑ / ν₀ = a₀ / aₑ`, which is the Physlib definition
`1 + z = a(t₀) / a(t)` of `Cosmology.FLRW.redshift` (AC-07). The definition is thereby derived
from light propagation.

Setting and assumptions (all explicit hypotheses):
* the scale factor `a : ℝ → ℝ` is continuous and positive on an open interval `I` of cosmic time
  (no differentiability of `a` is needed);
* `c > 0` and the emission time `tₑ` lies in `I`;
* for every emission time `s` near `tₑ`, the arrival time `T s` lies in `I` and satisfies the
  radial null condition `c * ∫ τ in s..T s, 1 / a τ = χ` with one comoving distance `χ`
  (emitter and observer at fixed comoving positions).
The arrival-time function `T` is not assumed differentiable or continuous. The FLRW version uses
Physlib's `FLRW` model, its interval `U.I` and its `comovingDistance`.

Proof sketch. `F x = ∫_{tₑ}^x dτ / a` has strict derivative `1 / a x > 0` on `I`, so it is
strictly increasing there, and the null condition reads `F (T s) = F s + χ / c`. The 1D inverse
function theorem gives a local inverse `L` of `F` at `T tₑ`. Since `F` is injective on `I`,
`T = L ∘ (F + χ / c)` near `tₑ`, and the chain rule gives `T'(tₑ) = a(T tₑ) · (1 / a tₑ)`.

Related: AC-17.1 (`Coelestis.Astrophysics.flrw_arrival_time_dilation`) obtains the same ratio
from a conformal time when the arrival time is already known to be differentiable; here
differentiability follows from the comoving-distance integral.

Not covered: radiation as a wave field (crests are treated as null rays), nonradial rays,
peculiar velocities, and the second-order distance–redshift expansion with the deceleration
parameter `q₀`, which remains open for AC-07. Radial null rays obey the same integral condition
in every FLRW spatial geometry, but only that condition is used here.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Filter Set Cosmology
open scoped Topology

/-- Arrival-time dilation from the radial null condition: if the crest emitted at `s` arrives at
`T s` with `c ∫_s^{T s} dτ / a = χ` for all `s` near `tₑ`, and `a` is continuous and positive on
an open interval, then `T` is differentiable at `tₑ` with derivative `a(T tₑ) / a(tₑ)`. -/
theorem radial_null_arrival_hasDerivAt {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {a T : ℝ → ℝ} (ha : ContinuousOn a I) (hpos : ∀ x ∈ I, 0 < a x)
    {c χ tₑ : ℝ} (hc : 0 < c) (htₑ : tₑ ∈ I)
    (hArrival : ∀ᶠ s in 𝓝 tₑ, T s ∈ I ∧ c * ∫ τ in s..T s, 1 / a τ = χ) :
    HasDerivAt T (a (T tₑ) / a tₑ) tₑ := by
  sorry

/-- The ratio of received to emitted crest intervals, `δ₀ / δₑ`, tends to `a(T tₑ) / a(tₑ)` as
the emitted interval `δₑ` tends to zero. -/
theorem radial_null_crest_interval_ratio_tendsto {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) {a T : ℝ → ℝ} (ha : ContinuousOn a I) (hpos : ∀ x ∈ I, 0 < a x)
    {c χ tₑ : ℝ} (hc : 0 < c) (htₑ : tₑ ∈ I)
    (hArrival : ∀ᶠ s in 𝓝 tₑ, T s ∈ I ∧ c * ∫ τ in s..T s, 1 / a τ = χ) :
    Tendsto (fun δ : ℝ => (T (tₑ + δ) - T tₑ) / δ) (𝓝[≠] 0) (𝓝 (a (T tₑ) / a tₑ)) := by
  sorry

/-- In a Physlib FLRW model, if the crest emitted at `s` reaches the observer at `T s` across a
fixed line-of-sight comoving distance `χ`, the limiting ratio of received to emitted crest
intervals equals `1 + z` with Physlib's redshift `z` between arrival and emission. -/
theorem flrw_one_add_redshift_eq_crest_interval_ratio (U : FLRW) (c : SpeedOfLight)
    {χ tₑ : ℝ} {T : ℝ → ℝ} (htₑ : (⟨tₑ⟩ : Time) ∈ U.I)
    (hArrival : ∀ᶠ s in 𝓝 tₑ, (⟨T s⟩ : Time) ∈ U.I ∧ U.comovingDistance c ⟨s⟩ ⟨T s⟩ = χ) :
    Tendsto (fun δ : ℝ => (T (tₑ + δ) - T tₑ) / δ) (𝓝[≠] 0)
      (𝓝 (1 + U.redshift ⟨T tₑ⟩ ⟨tₑ⟩)) := by
  sorry

end Coelestis.Astrophysics
