import CoelestisStatements.AdvancedQuantum.AharonovBohmChannelDomain

/-!
# QA-11 · Aharonov–Bohm channels of integer order: the logarithmic solution and integer flux

At normalized flux `α` the channel `m` has radial operator `τ_ν f = −f'' − f'/r + ν² f/r²` on
`L²((0, ∞), r dr)` with `ν = |m − α|`; `τ_ν f = k² f` is `abRadialKinetic ν f = k² r² f`.
Round 9 (`AharonovBohmChannelDomain`) settled the puncture for non-integer `ν > 0`, using the
second solution `J_{−ν}`. At integer order `J_{−n} = (−1)ⁿ J_n` (DLMF 10.4.1) is not a second
solution, and Mathlib has no `Y_n`. This module builds the second solution by reduction of order
and treats every real order `ν ≥ 0` uniformly; integer orders are the new case.

* **Reduction of order (helpers).** On `(0, R)` where `c r^ν ≤ |J_ν(kr)| ≤ C r^ν` (so `J ≠ 0`),
  `y = J ∫_b^r ds/(s J²)` solves the channel equation (`abSecondSol_solution`); Abel's identity
  makes the Wronskian `r (J f' − J' f)` constant (`abWronskian_hasDerivAt`), so every solution on
  `(0, T)`, `T ≤ R`, is `a J + w y` (`abLocal_rep`); a vanishing Wronskian forces `f = c J` on all
  of `r > 0` through the round-4 asymptotic amplitudes (`abWronskian_zero`).
* **`ab_channel_log_solution` (order 0).** `y` grows like `−log r` (DLMF 10.7.1, 10.8.2 for `Y₀`), is unbounded,
  and `r y²` is integrable near `0`: the order-0 channel is limit circle.
* **`ab_channel_second_solution_pos` (order ν > 0, integer or not).** `y` behaves like `r^{−ν}` (DLMF 10.7.4).
* **`ab_channel_limit_point_circle_all` (every real ν ≥ 0).** Every local solution is square-integrable near `0` iff
  `ν < 1`; for `ν < 1` every solution is in `L²((0,1], r dr)`; for `ν ≥ 1` a solution is in
  `L²((0,1], r dr)` iff it is a multiple of `J_ν(k·)`.
* **QA-11.9 (every real ν ≥ 0).** Bounded on `(0, 1]` iff multiple of `J_ν`; finite energy form
  `∫₀¹ (r f'² + ν² f²/r)` iff multiple of `J_ν` (at `ν = 0` this is `∫ r f'² < ∞`, which excludes
  the logarithmic solution); for `ν > 0` also `f → 0` and `∫ f²/r < ∞`.
* **`ab_integer_flux_limit_circle_channel` (integer flux).** At `α = n ∈ ℤ` the only limit-circle channel is `m = n`.

Limit point / limit circle is stated locally (solutions on `(0, T)`), as in Weyl's definition:
a global second solution at integer order would need `Y_n` or global ODE existence, which is not
available. Not covered: deficiency indices and self-adjoint extensions (Weyl's alternative, the
`L²` operator theory), the endpoint `∞`, the point-interaction extensions of the order-0 channel.

Sources: DLMF §10.2, 10.4.1, 10.7.1/10.7.3/10.7.4, 10.8.1/10.8.2 (read 2026-12-28); D. Fermi,
arXiv:2407.15115, §2 (below Eq. 2.6: `H_α ≅ H_{α−k}`, `k ∈ ℤ`) and §3.1.

Catalogue id: QA-11.9 (proposed); the other results are unnumbered. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set MeasureTheory Complex
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- **`ab_channel_log_solution` (unnumbered). Order `0`: the logarithmic second solution; the channel is limit
circle.** For `k > 0` there are `R > 0` and a solution `y` of the order-`0` channel equation on
`(0, R)` (reduction of order, `y = J₀(k·) ∫ ds/(s J₀(ks)²)`, no Bessel `Y₀` used) such that:
`c (−log r) ≤ |y r| ≤ C (−log r)` near `0⁺` with `c > 0` (logarithmic growth); `|y| → ∞` at `0⁺`
(unbounded); `r y²` is integrable near `0` (so `y ∈ L²(r dr)` near the puncture); and every
solution on `(0, T)`, `T ≤ R`, is `a J₀(k·) + b y`. -/
theorem ab_channel_log_solution (k : ℝ) (hk : 0 < k) :
    ∃ R : ℝ, 0 < R ∧ ∃ y : ℝ → ℝ,
      (∀ r, 0 < r → r < R → DifferentiableAt ℝ y r ∧ DifferentiableAt ℝ (deriv y) r ∧
        abRadialKinetic 0 y r = k ^ 2 * r ^ 2 * y r) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
        c * (-Real.log r) ≤ |y r| ∧ |y r| ≤ C * (-Real.log r)) ∧
      Tendsto (fun r => |y r|) (𝓝[>] 0) atTop ∧
      (∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * y r ^ 2) (Ioc 0 ε)) ∧
      (∀ T, 0 < T → T ≤ R → ∀ f : ℝ → ℝ,
        (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
          abRadialKinetic 0 f r = k ^ 2 * r ^ 2 * f r) →
        ∃ a b : ℝ, ∀ r, 0 < r → r < T → f r = a * abBesselSeries 0 k r + b * y r) := by
  sorry

/-- **`ab_channel_second_solution_pos` (unnumbered). Order `ν > 0` (integer or not): the second solution behaves like
`r^{−ν}`.** For every real `ν > 0` and `k > 0` there are `R > 0` and a solution `y` of the
order-`ν` channel equation on `(0, R)` (reduction of order; no `J_{−ν}` or `Y_ν` used) with
`c r^{−ν} ≤ |y r| ≤ C r^{−ν}` near `0⁺`, `c > 0`, such that every solution on `(0, T)`,
`T ≤ R`, is `a J_ν(k·) + b y`. -/
theorem ab_channel_second_solution_pos (ν k : ℝ) (hν : 0 < ν) (hk : 0 < k) :
    ∃ R : ℝ, 0 < R ∧ ∃ y : ℝ → ℝ,
      (∀ r, 0 < r → r < R → DifferentiableAt ℝ y r ∧ DifferentiableAt ℝ (deriv y) r ∧
        abRadialKinetic ν y r = k ^ 2 * r ^ 2 * y r) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ (-ν) ≤ |y r| ∧ |y r| ≤ C * r ^ (-ν)) ∧
      (∀ T, 0 < T → T ≤ R → ∀ f : ℝ → ℝ,
        (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
          abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
        ∃ a b : ℝ, ∀ r, 0 < r → r < T → f r = a * abBesselSeries ν k r + b * y r) := by
  sorry

/-- **`ab_channel_limit_point_circle_all` (unnumbered). Limit point / limit circle at the puncture for every real order
`ν ≥ 0`.** For `k > 0`: every solution near the puncture (on any `(0, T)`) is square-integrable
near `0` in `L²(r dr)` if and only if `ν < 1` (limit circle; this includes `ν = 0`, where the
second solution is logarithmic); for `ν < 1` every solution on `r > 0` lies in
`L²((0, 1], r dr)`; and for `ν ≥ 1` (limit point; integer or not) a solution on `r > 0` lies in
`L²((0, 1], r dr)` exactly when it is a multiple of `J_ν(k·)`. -/
theorem ab_channel_limit_point_circle_all (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    ((∀ T, 0 < T → ∀ f : ℝ → ℝ,
      (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      ∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 ε)) ↔ ν < 1) ∧
    (ν < 1 → ∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1)) ∧
    (1 ≤ ν → ∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      (IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1) ↔
        ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r)) := by
  sorry

/-- **QA-11.9 (proposed). The bounded / Friedrichs condition selects `J_ν` for every real order
`ν ≥ 0`.** For `k > 0` and a solution `f` of the channel equation on `r > 0`: `f` is bounded on
`(0, 1]` iff it is a multiple of `J_ν(k·)`; the channel energy form
`∫₀¹ (r f'² + ν² f²/r) dr` is finite iff `f` is a multiple of `J_ν(k·)` (at `ν = 0` this is
`∫₀¹ r f'² dr < ∞`, which still excludes the logarithmic solution and selects `J₀`); and for
`ν > 0` also `f → 0` at `0⁺`, and `∫₀¹ f²/r dr < ∞`, are each equivalent to `f` being a
multiple of `J_ν(k·)`. -/
theorem ab_channel_form_domain_all (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    ((∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) ↔
      ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∧
    (IntegrableOn (fun r => r * deriv f r ^ 2 + ν ^ 2 * (f r ^ 2 / r)) (Ioc 0 1) ↔
      ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∧
    (0 < ν →
      (Tendsto f (𝓝[>] 0) (𝓝 0) ↔ ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∧
      (IntegrableOn (fun r => f r ^ 2 / r) (Ioc 0 1) ↔
        ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r)) := by
  sorry

/-- **`ab_integer_flux_limit_circle_channel` (unnumbered). Integer flux: the only limit-circle channel is `m = α`.** At integer
flux `α = n` the channel `m` has integer order `|m − n|`. Every solution near the puncture is
square-integrable near `0` (limit circle) exactly for the channel `m = n` (order `0`, logarithmic
second solution); every other channel (order `|m − n| ≥ 1`) is limit point. -/
theorem ab_integer_flux_limit_circle_channel (n m : ℤ) (k : ℝ) (hk : 0 < k) :
    (∀ T, 0 < T → ∀ f : ℝ → ℝ,
      (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic |(m : ℝ) - n| f r = k ^ 2 * r ^ 2 * f r) →
      ∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 ε)) ↔ m = n := by
  sorry

section ProofOnlyMirror

/-- The reduction-of-order integral `u(r) = ∫_b^r ds / (s J_ν(ks)²)`. -/
noncomputable def abSecondU (ν k b r : ℝ) : ℝ :=
  ∫ s in b..r, (s * abBesselSeries ν k s ^ 2)⁻¹

/-- The reduction-of-order solution `y(r) = J_ν(kr) u(r)`; it solves the channel equation where
`J_ν(k·)` has no zero between `b` and `r`. -/
noncomputable def abSecondSol (ν k b r : ℝ) : ℝ :=
  abBesselSeries ν k r * abSecondU ν k b r

end ProofOnlyMirror

end Coelestis.AdvancedQuantum
