import CoelestisStatements.AdvancedQuantum.AharonovBohmPlanarAmplitude
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# QA-11 · Aharonov–Bohm channels at the puncture: limit point / limit circle and the form domain

At normalized flux `α` the angular channel `m` carries the radial operator
`τ_ν f = −f'' − f'/r + ν² f/r²` on `L²((0, ∞), r dr)` with order `ν = |m − α|`; the eigenvalue
equation `τ_ν f = k² f` is `abRadialKinetic ν f = k² r² f`, the equation of rounds 4–8. Those
rounds selected the regular solution `J_ν(k·)` by boundedness on `(0, 1]`. This module derives that
boundary condition from the operator theory of the channel and settles which channels need one.
Setting: non-integer order `ν > 0` (every channel at non-integer flux), `k > 0`.

* **Solution space (helper `abChannel_basis`).** `J_{−ν}(k·)` also solves the channel equation;
  near `0⁺`, `|J_ν(kr)| ≤ C r^ν` and `c r^{−ν} ≤ |J_{−ν}(kr)| ≤ C' r^{−ν}` with `c > 0`
  (`J_μ(kr) = (kr/2)^μ Re G(r)` with `G` entire and `G(0) = 1/Γ(μ+1) ≠ 0`); and every solution
  is `a J_ν + b J_{−ν}`. The last step uses the round-4 asymptotic amplitudes: two independent
  solutions have independent amplitude vectors, so any solution minus the matching combination has
  zero amplitudes and vanishes.
* **`ab_channel_limit_point_circle` (limit point / limit circle at 0).** The irregular solution `J_{−ν}` lies in
  `L²((0, 1], r dr)` exactly when `ν < 1`; every solution does exactly when `ν < 1` (limit
  circle); for `ν ≥ 1` the square-integrable solutions near `0` are exactly the multiples of `J_ν`
  (limit point).
* **`ab_channel_regular_form_domain` (form domain).** A solution is a multiple of `J_ν` if and only if it is bounded on
  `(0, 1]`, if and only if it tends to `0` at `0⁺`, if and only if `∫₀¹ f²/r dr < ∞` (the channel
  form of `A_α ψ ∈ L²`), if and only if the energy form `∫₀¹ (r f'² + ν² f²/r) dr` is finite. So the
  regular boundary condition of rounds 4–8 is the Friedrichs (form-domain) condition.
* **QA-11.8 (limit-circle channels).** At non-integer flux exactly the two channels
  `m = ⌊α⌋, ⌊α⌋ + 1` (`|m − α| < 1`) are limit circle at `0`.
* **`ab_channel_form_symmetric` (symmetry and positivity).** For `C²` functions vanishing at the ends of
  `[a, b] ⊂ (0, ∞)` (so for compactly supported ones), `⟨τ_ν u, v⟩ = ⟨u, τ_ν v⟩` in `L²(r dr)`
  and `⟨τ_ν u, u⟩ = ∫ (r u'² + ν² u²/r) dr ≥ 0`.

Source: D. Fermi, *The Aharonov–Bohm Hamiltonian: self-adjointness, spectral and scattering
properties*, arXiv:2407.15115, §3.1 (radial operators `h_{α,ℓ}` on `C_c^∞(ℝ₊)`, deficiency indices
`(0,0)` for `|ℓ + α| ≥ 1` and `(1,1)` for `ℓ ∈ {0, −1}`) and §3.3, Prop. 3.8 and Remark 3.9 (Friedrichs
form domain `{ψ ∈ H¹ : A_α ψ ∈ L²}`, boundary condition `⟨|ψ|²⟩(r) → 0`); flux sign opposite to ours.

Not covered: the passage from limit point/limit circle to deficiency indices and essential
self-adjointness (Weyl's alternative and the `L²` operator theory are not formalized; the endpoint
`∞`, which is limit point, is not treated); the self-adjoint extensions themselves; integer orders
(`ν = 0` at integer flux, where the second solution is logarithmic, and integer `ν ≥ 1`); complex
spectral parameters (the deficiency equation at `±i` uses modified Bessel functions).

Catalogue id: QA-11.8 (proposed); the other results are unnumbered. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set MeasureTheory Complex
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- **`ab_channel_limit_point_circle` (unnumbered). Limit point / limit circle at the puncture.** For non-integer order
`ν > 0` (every Aharonov–Bohm channel at non-integer flux) and `k > 0`: `J_{−ν}(k·)` is a second
solution of the channel equation and every solution is `a J_ν(k·) + b J_{−ν}(k·)`; the irregular
solution `J_{−ν}` is square-integrable near `0` (in `L²((0,1], r dr)`) exactly when `ν < 1`; every
solution is square-integrable near `0` exactly when `ν < 1` (limit circle); and for `ν ≥ 1` the
square-integrable solutions near `0` are exactly the multiples of the regular solution `J_ν`
(limit point). -/
theorem ab_channel_limit_point_circle (ν k : ℝ) (hν : 0 < ν) (hνZ : ∀ n : ℤ, (n : ℝ) ≠ ν)
    (hk : 0 < k) :
    ((∀ r, 0 < r → DifferentiableAt ℝ (abBesselSeries (-ν) k) r) ∧
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv (abBesselSeries (-ν) k)) r) ∧
      (∀ r, 0 < r → abRadialKinetic ν (abBesselSeries (-ν) k) r =
        k ^ 2 * r ^ 2 * abBesselSeries (-ν) k r)) ∧
    (∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      ∃ a b : ℝ, ∀ r, 0 < r → f r = a * abBesselSeries ν k r + b * abBesselSeries (-ν) k r) ∧
    (IntegrableOn (fun r => r * abBesselSeries (-ν) k r ^ 2) (Ioc 0 1) ↔ ν < 1) ∧
    ((∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1)) ↔ ν < 1) ∧
    (1 ≤ ν → ∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      (IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1) ↔
        ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r)) := by
  sorry

/-- **`ab_channel_regular_form_domain` (unnumbered). The regular solution is the form-domain (Friedrichs) solution.** For
non-integer `ν > 0` and `k > 0`, a solution `f` of the channel equation is a multiple of the
regular solution `J_ν(k·)` if and only if any one of the following holds near the puncture:
it is bounded on `(0, 1]` (the condition used in rounds 4–8); it tends to `0` as `r → 0⁺`;
`∫₀¹ f²/r dr < ∞` (the channel form of `A_α ψ ∈ L²`); or the channel energy form
`∫₀¹ (r f'² + ν² f²/r) dr` is finite. -/
theorem ab_channel_regular_form_domain (ν k : ℝ) (hν : 0 < ν) (hνZ : ∀ n : ℤ, (n : ℝ) ≠ ν)
    (hk : 0 < k) (f : ℝ → ℝ) (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    ((∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) ↔
      ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∧
    (Tendsto f (𝓝[>] 0) (𝓝 0) ↔ ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∧
    (IntegrableOn (fun r => f r ^ 2 / r) (Ioc 0 1) ↔
      ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∧
    (IntegrableOn (fun r => r * deriv f r ^ 2 + ν ^ 2 * (f r ^ 2 / r)) (Ioc 0 1) ↔
      ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) := by
  sorry

/-- **QA-11.8 (proposed). Limit-circle channels at non-integer flux.** For non-integer `α`,
`k > 0` and a channel `m ∈ ℤ` (order `|m − α|`), every solution of the channel equation is
square-integrable near the puncture exactly for the two channels `m = ⌊α⌋` and `m = ⌊α⌋ + 1`
(those with `|m − α| < 1`); every other channel is limit point at `0`. -/
theorem ab_flux_limit_circle_channels (α : ℝ) (hα : ∀ n : ℤ, (n : ℝ) ≠ α) (m : ℤ) (k : ℝ)
    (hk : 0 < k) :
    (∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f r = k ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1)) ↔ (m = ⌊α⌋ ∨ m = ⌊α⌋ + 1) := by
  sorry

/-- **`ab_channel_form_symmetric` (unnumbered). Symmetry and positivity of the channel operator on test functions.**
For any real `ν`, an interval `[a, b]` with `0 < a ≤ b`, and `C²` functions `u, v` vanishing at
`a` and `b` (in particular any `C²` function with compact support in `(0, ∞)`, taking `[a, b]`
around its support), the channel operator `τ_ν u = (−r² u'' − r u' + ν² u)/r²` is symmetric in
`L²((a, b), r dr)`, `⟨τ_ν u, v⟩ = ⟨u, τ_ν v⟩`, and its quadratic form is the energy
`∫ (r u'² + ν² u²/r) dr ≥ 0`. -/
theorem ab_channel_form_symmetric (ν a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (u v : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hua : u a = 0) (hub : u b = 0)
    (hva : v a = 0) (hvb : v b = 0) :
    (∫ r in a..b, abRadialKinetic ν u r / r ^ 2 * v r * r) =
      (∫ r in a..b, u r * (abRadialKinetic ν v r / r ^ 2) * r) ∧
    (∫ r in a..b, abRadialKinetic ν u r / r ^ 2 * u r * r) =
      (∫ r in a..b, (r * deriv u r ^ 2 + ν ^ 2 * (u r ^ 2 / r))) ∧
    0 ≤ ∫ r in a..b, abRadialKinetic ν u r / r ^ 2 * u r * r := by
  sorry

end Coelestis.AdvancedQuantum
