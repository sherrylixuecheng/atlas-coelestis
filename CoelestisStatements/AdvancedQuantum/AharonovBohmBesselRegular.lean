import CoelestisStatements.AdvancedQuantum.AharonovBohmGeneralFluxRegular
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# QA-11 · Aharonov–Bohm channels at general flux: existence of the regular solution

The radial equation of the channel of order `ν` is `−r² f'' − r f' + ν² f = k² r² f` on `r > 0`
(`abRadialKinetic`). Round 4 (`AharonovBohmGeneralFluxRegular`) proved, for every non-integer flux,
that regular solutions are unique up to scale and have a well-defined asymptotic phase, but assumed
a nonzero regular solution exists. This module constructs it.

* **Bessel series (`ν > 0`, `k > 0`).** `abBesselSeries ν k r = Σₙ (−1)ⁿ (kr/2)^{2n+ν} / (n! Γ(n+ν+1))`,
  the series of `J_ν(kr)` (DLMF 10.2.2). It converges for `r > 0`, may be differentiated term by
  term, solves the radial equation, is bounded on `(0, 1]` and is not identically zero.
  Proof: for `r > 0` the series equals `Re J_ν(kr)` with Mathlib's `Complex.besselJ`
  (`(x/2)^ν ₀F₁(ν+1; −x²/4)`, an everywhere-convergent power series). Bessel's equation
  `x² J'' + x J' = (ν² − x²) J` (DLMF 10.2.1) follows from Mathlib's recurrences
  `x J_ν' = ν J_ν − x J_{ν+1}` and `x J_{ν+1}' = x J_ν − (ν+1) J_{ν+1}` (DLMF 10.6.2); the real part
  of `w ↦ J_ν(k w)` along the positive axis then solves the radial equation. Boundedness:
  `|f(r)| ≤ (k/2)^ν · max_{[0,1]} |₀F₁|`. Nonvanishing: `f(r) = (kr/2)^ν · Re ₀F₁(ν+1; −(kr/2)²)` and
  `₀F₁(ν+1; 0) = 1/Γ(ν+1) > 0`. Term-by-term differentiation: the series of term derivatives is
  `Σ (2n+ν) Tₙ / r`; reindexing `Σ n Tₙ = −(kr/2) Σ Uₘ` (`Uₘ` the terms of order `ν+1`) gives
  `(ν J_ν − kr J_{ν+1}) / r = k J_ν'(kr)`.
* **Flux channels.** Combined with round 4 (`ab_flux_channel_regular_phase`): for non-integer `α` and every channel `m`,
  the series of order `|m − α|` has a nonzero asymptotic standing wave and every regular solution
  of the channel is a real multiple of it; the existence hypothesis of `ab_flux_channel_regular_phase` is discharged.

Not covered: the value of the phase (the regular solution's standing wave is
`∝ cos(kr − νπ/2 − π/4)`, DLMF 10.17.3; it needs a connection formula such as an integral
representation, which Mathlib does not yet provide); `ν = 0` (integer flux); free channels
`J_{|m|}` as such; the operator domain and the planar amplitude.

Catalogue: QA-11.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology Nat

namespace Coelestis.AdvancedQuantum

/-- The Bessel series of order `ν` at wavenumber `k`: `Σₙ (−1)ⁿ (kr/2)^{2n+ν} / (n! Γ(n+ν+1))`
(the series of `J_ν(kr)`, DLMF 10.2.2). -/
noncomputable def abBesselSeries (ν k r : ℝ) : ℝ :=
  ∑' n : ℕ, (-1) ^ n * (k * r / 2) ^ (2 * (n : ℝ) + ν) / ((n ! : ℝ) * Real.Gamma (n + ν + 1))

/-- **`ab_bessel_series_regular` (proposed).** For every real order `ν > 0` and `k > 0` the Bessel series
`f(r) = Σ (−1)ⁿ (kr/2)^{2n+ν} / (n! Γ(n+ν+1))` converges on `r > 0`, is twice differentiable there,
solves the radial equation `−r² f'' − r f' + ν² f = k² r² f`, is bounded on `(0, 1]` and is not
identically zero: a nonzero regular solution exists in every channel of positive order. -/
theorem ab_bessel_series_regular (ν k : ℝ) (hν : 0 < ν) (hk : 0 < k) :
    (∀ r, 0 < r → Summable (fun n : ℕ => (-1) ^ n * (k * r / 2) ^ (2 * (n : ℝ) + ν) /
        ((n ! : ℝ) * Real.Gamma (n + ν + 1)))) ∧
    (∀ r, 0 < r → DifferentiableAt ℝ (abBesselSeries ν k) r) ∧
    (∀ r, 0 < r → DifferentiableAt ℝ (deriv (abBesselSeries ν k)) r) ∧
    (∀ r, 0 < r → abRadialKinetic ν (abBesselSeries ν k) r =
      k ^ 2 * r ^ 2 * abBesselSeries ν k r) ∧
    (∃ C, ∀ r, 0 < r → r ≤ 1 → |abBesselSeries ν k r| ≤ C) ∧
    (∃ r, 0 < r ∧ abBesselSeries ν k r ≠ 0) := by
  sorry

/-- **Unnumbered helper.** Term-by-term differentiation of the Bessel series on `r > 0`: every
term is differentiable, the series of the term derivatives converges, and its sum is the
derivative of the series. -/
theorem abBesselSeries_hasDerivAt_termwise (ν k : ℝ) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    (∀ n : ℕ, HasDerivAt (fun s : ℝ => (-1) ^ n * (k * s / 2) ^ (2 * (n : ℝ) + ν) /
        ((n ! : ℝ) * Real.Gamma (n + ν + 1)))
      ((-1) ^ n * (2 * (n : ℝ) + ν) * (k / 2) * (k * r / 2) ^ (2 * (n : ℝ) + ν - 1) /
        ((n ! : ℝ) * Real.Gamma (n + ν + 1))) r) ∧
    Summable (fun n : ℕ => (-1) ^ n * (2 * (n : ℝ) + ν) * (k / 2) *
        (k * r / 2) ^ (2 * (n : ℝ) + ν - 1) / ((n ! : ℝ) * Real.Gamma (n + ν + 1))) ∧
    HasDerivAt (abBesselSeries ν k) (∑' n : ℕ, (-1) ^ n * (2 * (n : ℝ) + ν) * (k / 2) *
        (k * r / 2) ^ (2 * (n : ℝ) + ν - 1) / ((n ! : ℝ) * Real.Gamma (n + ν + 1))) r := by
  sorry

/-- **`ab_flux_channel_regular_exists`.** Non-integer flux, every channel `m`: the Bessel series of order
`|m − α|` has a nonzero asymptotic standing wave `A cos kr + B sin kr + O(1/r)`, and every regular
radial solution of the channel is a real multiple of it. This is `ab_flux_channel_regular_phase` with its existence
hypothesis discharged by `ab_bessel_series_regular`. -/
theorem ab_flux_channel_regular_exists (α : ℝ) (hα : ∀ n : ℤ, (n : ℝ) ≠ α) (m : ℤ) (k : ℝ)
    (hk : 0 < k) :
    (∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ r, 1 ≤ r →
        |Real.sqrt r * abBesselSeries |(m : ℝ) - α| k r -
          (A * Real.cos (k * r) + B * Real.sin (k * r))| ≤ C / r) ∧
    ∀ f' : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f' r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f') r) →
      (∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f' r = k ^ 2 * r ^ 2 * f' r) →
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |f' r| ≤ C) →
      ∃ c : ℝ, ∀ r, 0 < r → f' r = c * abBesselSeries |(m : ℝ) - α| k r := by
  sorry

end Coelestis.AdvancedQuantum
