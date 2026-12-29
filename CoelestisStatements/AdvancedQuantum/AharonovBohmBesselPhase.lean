import CoelestisStatements.AdvancedQuantum.AharonovBohmBesselPoisson
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# QA-11 · Aharonov–Bohm channels: the asymptotic phase of the regular solution

Round 6 (`AharonovBohmBesselPoisson`) proved Poisson's integral (`abBesselSeries_poisson`)
`J_ν(x) = 2 (x/2)^ν / (√π Γ(ν+½)) ∫₀¹ (1−t²)^{ν−½} cos(xt) dt` for `ν > −1/2`, and that every
channel of every flux has the Bessel series as its regular solution (QA-11.4). This module
computes the value of the asymptotic phase.

* **Rotated Gamma integral (`abRotGamma_limit`), `−1 < b < 0`.**
  `∫₀^X u^b e^{−iu} du → Γ(b+1) e^{−iπ(b+1)/2}` as `X → ∞` (DLMF 5.9.6 and 5.9.7 together).
  Proof: the complex-rate Gamma integral `∫₀^∞ u^b e^{−λu} du = (1/λ)^{b+1} Γ(b+1)` for
  `Re λ > 0` (DLMF 5.9.1 with `μ = 1`) follows from Mathlib's real-rate formula by the identity
  theorem (both sides are holomorphic on the right half-plane; the left by differentiation under
  the integral sign). The tail `∫_X^∞` is at most `2X^b` uniformly for `λ = ε + i` (integration
  by parts), and `ε → 0⁺` gives `|∫₀^X u^b e^{−iu} du − Γ(b+1)e^{−iπ(b+1)/2}| ≤ 2X^b`.
* **Endpoint (Erdélyi-type) asymptotics (`abCosMoment_asymp`), `−1 < a ≤ 1`.**
  `x^{a+1} ∫₀¹ (1−t²)^a cos(xt) dt − 2^a Γ(a+1) cos(x − (a+1)π/2) → 0`.
  For `−1 < b < 0` and `h` of class `C¹` on `[0, 1]`:
  `x^{b+1} ∫₀¹ (1−t)^b h(t) e^{ixt} dt − e^{ix} h(1) Γ(b+1) e^{−iπ(b+1)/2} → 0`. The substitution
  `t = 1 − s` and the scaling `u = xs` reduce the main term to `abRotGamma_limit`. The remainder
  `s^b (h(1−s) − h(1))` is integrated by parts and is `O(1/x)`. The case `−1 < a < 0` is the real
  part with `h(t) = (1+t)^a`. The case `a = 0` is elementary. For `0 < a ≤ 1` one integration by
  parts gives `∫₀¹ (1−t²)^a cos(xt) dt = (2a/x) ∫₀¹ t (1−t²)^{a−1} sin(xt) dt`, whose
  asymptotics are the imaginary part of the lemma with `h(t) = t(1+t)^{a−1}`, or an elementary
  computation when `a = 1`.
* **Large-argument behaviour of `J_ν` (`abBesselSeries_asymp`), every `ν > −1/2`, `k > 0`.**
  `√r J_ν(kr) − √(2/(πk)) cos(kr − νπ/2 − π/4) → 0` as `r → ∞` (the leading term of DLMF
  10.17.3). For `−1/2 < ν ≤ 3/2` this follows from `abBesselSeries_poisson` and `abCosMoment_asymp` with `a = ν − ½`. Larger
  orders follow by induction from the recurrence `J_{ν−1} + J_{ν+1} = (2ν/x) J_ν` (DLMF 10.6.1;
  Mathlib's `two_mul_self_mul_besselJ`).
* **The channel phase (QA-11.5), every real flux `α`, every channel `m`, `k > 0`.** Let
  `ν = |m − α|`. The asymptotic standing-wave amplitudes `(A, B)` of the regular solution
  (QA-11.4) are `√(2/(πk)) (cos φ, sin φ)` with `φ = νπ/2 + π/4`. Every regular solution
  `f = c J_ν(k·)` of the channel satisfies
  `√r f(r) − c √(2/(πk)) cos(kr − νπ/2 − π/4) → 0`.

Together with QA-11.4 the remainder is `O(1/r)`: `|√r J_ν(kr) − √(2/(πk)) cos(kr − φ)| ≤ C/r`
for `r ≥ 1` and some `C`.

Not covered: the higher terms of the Hankel expansion (only the leading term of DLMF 10.17.3 is
proved), orders `ν ≤ −1/2` (not needed here, since every channel order is `|m − α| ≥ 0`), the
operator domain, and the planar scattering amplitude assembled from the channel phases.

Catalogue: QA-11.
-/

set_option autoImplicit false

open Filter Set MeasureTheory Complex
open scoped Topology Interval

namespace Coelestis.AdvancedQuantum

/-- **`abRotGamma_limit` (proposed). Rotated Gamma integral** (DLMF 5.9.6 and 5.9.7 combined), `-1 < b < 0`:
`∫₀^X u^b e^{-iu} du → Γ(b+1) e^{-iπ(b+1)/2}` as `X → ∞`. -/
theorem abRotGamma_limit {b : ℝ} (hb : -1 < b) (hb0 : b < 0) :
    Tendsto (fun X : ℝ => ∫ u in (0:ℝ)..X, ((u ^ b : ℝ) : ℂ) * cexp (-I * u)) atTop
      (𝓝 ((Real.Gamma (b + 1) : ℂ) * cexp (-(I * (Real.pi * (b + 1) / 2))))) := by
  sorry

/-- **`abCosMoment_asymp` (proposed). Endpoint asymptotics of the Poisson weight**, `-1 < a ≤ 1`:
`x^{a+1} ∫₀¹ (1-t²)^a cos(xt) dt - 2^a Γ(a+1) cos(x - (a+1)π/2) → 0`. -/
theorem abCosMoment_asymp {a : ℝ} (ha : -1 < a) (ha1 : a ≤ 1) :
    Tendsto (fun x : ℝ => x ^ (a + 1) * (∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ a * Real.cos (x * t)) -
      2 ^ a * Real.Gamma (a + 1) * Real.cos (x - (a + 1) * Real.pi / 2)) atTop (𝓝 0) := by
  sorry

/-- **`abBesselSeries_asymp` (proposed).** Large-argument behaviour of the Bessel series (DLMF 10.17.3, leading
term), every order `ν > -1/2`, `k > 0`:
`√r J_ν(kr) - √(2/(πk)) cos(kr - νπ/2 - π/4) → 0` as `r → ∞`. -/
theorem abBesselSeries_asymp (ν k : ℝ) (hν : -(1 / 2) < ν) (hk : 0 < k) :
    Tendsto (fun r : ℝ => Real.sqrt r * abBesselSeries ν k r -
      Real.sqrt (2 / (Real.pi * k)) * Real.cos (k * r - ν * Real.pi / 2 - Real.pi / 4))
      atTop (𝓝 0) := by
  sorry

/-- **QA-11.5 (proposed).** The Aharonov–Bohm channel phase, every real flux `α`, every channel
`m`, `k > 0`, with `ν = |m - α|`: the asymptotic standing-wave amplitudes of the regular solution
(QA-11.4) are `(A, B) = √(2/(πk)) (cos φ, sin φ)` with `φ = νπ/2 + π/4`; and every regular
solution `f` of the channel satisfies `√r f(r) - c √(2/(πk)) cos(kr - νπ/2 - π/4) → 0` for the
real constant `c` with `f = c J_ν(k·)`. -/
theorem ab_channel_phase_every_flux (α : ℝ) (m : ℤ) (k : ℝ) (hk : 0 < k) :
    (∀ A B C : ℝ, (∀ r, 1 ≤ r → |Real.sqrt r * abBesselSeries |(m : ℝ) - α| k r -
        (A * Real.cos (k * r) + B * Real.sin (k * r))| ≤ C / r) →
      A = Real.sqrt (2 / (Real.pi * k)) * Real.cos (|(m : ℝ) - α| * Real.pi / 2 + Real.pi / 4) ∧
      B = Real.sqrt (2 / (Real.pi * k)) * Real.sin (|(m : ℝ) - α| * Real.pi / 2 + Real.pi / 4)) ∧
    ∀ f' : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f' r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f') r) →
      (∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f' r = k ^ 2 * r ^ 2 * f' r) →
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |f' r| ≤ C) →
      ∃ c : ℝ, (∀ r, 0 < r → f' r = c * abBesselSeries |(m : ℝ) - α| k r) ∧
        Tendsto (fun r : ℝ => Real.sqrt r * f' r - c * Real.sqrt (2 / (Real.pi * k)) *
          Real.cos (k * r - |(m : ℝ) - α| * Real.pi / 2 - Real.pi / 4)) atTop (𝓝 0) := by
  sorry

end Coelestis.AdvancedQuantum
