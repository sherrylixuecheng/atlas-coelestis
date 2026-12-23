import CoelestisShared.Physlib.Relativity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Second-order distance–redshift expansion with the deceleration parameter (AC-07 gap)

Theory. Near the observation time `t₀` of an FLRW universe, expand distance in powers of the
redshift `z` of a source emitting at `τ`. With `H₀ = ȧ(t₀)/a(t₀)` and
`q₀ = -ä(t₀) a(t₀)/ȧ(t₀)²`:
* present-epoch proper distance `D = a(t₀) χ`, with `χ = c ∫_τ^{t₀} dt / a`:
  `H₀ D / c = z - (1 + q₀) z² / 2 + o(z²)`;
* luminosity distance `d_L = (1 + z) a(t₀) r(χ)`, with transverse comoving distance `r = S(χ)`
  of the spatial geometry (flat, spherical or hyperbolic):
  `H₀ d_L / c = z + (1 - q₀) z² / 2 + o(z²)`.
The `o(z²)` is taken as the emission time `τ → t₀`, measured against `z(τ)²`. Since
`z'(t₀) = -H₀ ≠ 0`, `z` is a local coordinate near `t₀`, so this is the expansion in `z → 0`.

Setting and assumptions (explicit hypotheses):
* generic form: `a` positive on an open interval `I ∋ t₀`, differentiable on `I` with derivative
  `a'`, and `a'` differentiable at `t₀` with derivative `a''`; `c > 0`; `ȧ(t₀) ≠ 0`;
* FLRW form: a Physlib `FLRW` model (scale factor positive and twice differentiable on its
  interval), `t₀` in the interval, `H₀ ≠ 0`. The redshift is Physlib's `1 + z = a(t₀)/a(τ)`, the
  distances are Physlib's `comovingDistance`, `properDistance` and `transverseComovingDistance`.
No sign of `H₀` is assumed: the expansion holds for an expanding or contracting universe, and
on both sides of `t₀`. The second-order terms are independent of spatial curvature.

Proof sketch. Put `E = H₀ D / c - z + (1 + q₀) z² / 2`. Then `E(t₀) = 0`, `E'(t₀) = 0`, and
`E'` has derivative `0` at `t₀` (this is where `q₀` enters), so the mean value theorem gives
`E = o((τ - t₀)²)`; `(τ - t₀) = O(z)` from `z'(t₀) ≠ 0`. For `d_L`, use `S(χ) - χ = o(χ²)`,
`χ = O(τ - t₀)` and `d_L H₀ / c = (1 + z)(H₀ D / c) + (1 + z) H₀ a₀ (S(χ) - χ)/c`.

Not covered: third and higher orders (jerk parameter), the angular-diameter distance, the
lookback-time expansion as a separate statement, and peculiar velocities.
Catalogue id: AC-07 (remaining gap; follows AC-21 and AC-30). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Filter Set Asymptotics Cosmology Cosmology.FLRW.FriedmannEquation
open scoped Topology Time

/-- Second-order expansion of present-epoch proper distance in the redshift, for a scale factor
`a` on an open interval `I ∋ t₀` with `a > 0`, derivative `a'` on `I` and `a'(t₀)` differentiable
with derivative `a''`: with `H₀ = a'(t₀)/a(t₀)`, `q₀ = -a'' a(t₀)/a'(t₀)²`, `z = a(t₀)/a(τ) - 1`
and `D = a(t₀) c ∫_τ^{t₀} dt/a`, `H₀ D / c = z - (1 + q₀) z²/2 + o(z²)` as `τ → t₀`. -/
theorem distance_redshift_second_order {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {a a' : ℝ → ℝ} {a'' c t₀ : ℝ} (hpos : ∀ x ∈ I, 0 < a x)
    (hda : ∀ x ∈ I, HasDerivAt a (a' x) x) (hdda : HasDerivAt a' a'' t₀)
    (hc : 0 < c) (ht₀ : t₀ ∈ I) (hH : a' t₀ ≠ 0) :
    (fun τ => a' t₀ / a t₀ * (a t₀ * (c * ∫ x in τ..t₀, 1 / a x)) / c
        - ((a t₀ / a τ - 1) - (1 + -(a'' * a t₀) / a' t₀ ^ 2) / 2 * (a t₀ / a τ - 1) ^ 2))
      =o[𝓝 t₀] fun τ => (a t₀ / a τ - 1) ^ 2 := by
  sorry

/-- Second-order expansion of the present-epoch proper distance `D = a(t₀) χ` in a Physlib FLRW
model: `H₀ D / c = z - (1 + q₀) z² / 2 + o(z²)` as the emission time tends to `t₀`, with `z`
Physlib's redshift, `H₀` its Hubble constant and `q₀` its deceleration parameter at `t₀`. -/
theorem flrw_present_distance_redshift_second_order (U : FLRW) (c : SpeedOfLight) {t₀ : Time}
    (ht₀ : t₀ ∈ U.I) (hH : hubbleConstant U.a t₀ ≠ 0) :
    (fun τ : ℝ => hubbleConstant U.a t₀ * U.properDistance (U.comovingDistance c ⟨τ⟩ t₀) t₀
          / (c : ℝ)
        - (U.redshift t₀ ⟨τ⟩
          - (1 + decelerationParameter U.a t₀) / 2 * U.redshift t₀ ⟨τ⟩ ^ 2))
      =o[𝓝 t₀.val] fun τ => U.redshift t₀ ⟨τ⟩ ^ 2 := by
  sorry

/-- Second-order expansion of the luminosity distance `d_L = (1 + z) a(t₀) r(χ)` in a Physlib
FLRW model of any spatial geometry, with `r` the transverse comoving distance:
`H₀ d_L / c = z + (1 - q₀) z² / 2 + o(z²)` as the emission time tends to `t₀`. -/
theorem flrw_luminosity_distance_redshift_second_order (U : FLRW) (c : SpeedOfLight)
    {t₀ : Time} (ht₀ : t₀ ∈ U.I) (hH : hubbleConstant U.a t₀ ≠ 0) :
    (fun τ : ℝ => hubbleConstant U.a t₀ * ((1 + U.redshift t₀ ⟨τ⟩) *
          U.properDistance (U.transverseComovingDistance (U.comovingDistance c ⟨τ⟩ t₀)) t₀)
          / (c : ℝ)
        - (U.redshift t₀ ⟨τ⟩
          + (1 - decelerationParameter U.a t₀) / 2 * U.redshift t₀ ⟨τ⟩ ^ 2))
      =o[𝓝 t₀.val] fun τ => U.redshift t₀ ⟨τ⟩ ^ 2 := by
  sorry

end Coelestis.Astrophysics
