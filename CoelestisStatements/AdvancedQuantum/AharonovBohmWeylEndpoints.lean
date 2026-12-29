import CoelestisStatements.AdvancedQuantum.AharonovBohmIntegerOrder

/-!
# QA-11 · Aharonov–Bohm channels: limit point at infinity, global second solution, Weyl classification

At normalized flux `α` the channel `m` has radial operator `τ_ν f = −f'' − f'/r + ν² f/r²` on
`L²((0, ∞), r dr)` with `ν = |m − α| ≥ 0`; `τ_ν f = k² f` is `abRadialKinetic ν f = k² r² f`.
Rounds 9–10 (`AharonovBohmChannelDomain`, `AharonovBohmIntegerOrder`) classified the puncture
`r = 0`; at integer order only in Weyl's local form, because the reduction-of-order second
solution `y = J ∫ ds/(s J²)` was defined only below the first zero of `J_ν(k·)`. This module
treats the other endpoint and removes the local restriction.

* **Global existence (helpers).** The first-order system `(f, f')' = v(t, (f, f'))` with the
  coefficients frozen at `max t a` is Lipschitz with one constant at every time; Picard–Lindelöf
  solutions of uniform length are glued step by step and agree by uniqueness, giving a solution
  on `(t₀ − h, ∞)` (`abLinear_right_exists`, the SP-13 argument re-derived). Uniqueness on
  `(A, ∞)`, `A > 0`, is Mathlib's `ODE_solution_unique_of_mem_Ioo` (`abSol_unique`). Gluing this
  solution to `y` at one point (`abSol_glue`) extends `y` to a global solution `Y` with
  Wronskian `r (J Y' − J' Y) ≡ 1` (`abGlobal_Y`).
* **QA-11.10.** For `k > 0`, no nonzero solution on `(T, ∞)` is in `L²` near `∞` (limit point at
  `∞`): by round 4, `√r f = A cos kr + B sin kr + O(1/r)` with `(A, B) ≠ 0`, and
  `∫_c^x (A cos + B sin)² ≥ (A² + B²)(x − c)/2 − const`.
* **`ab_channel_limit_point_infty_zero_energy`.** At `k = 0`, `r^ν` is a solution that is not `L²` near `∞` (limit point).
* **`ab_channel_global_existence`.** Global existence for every initial value problem at `r₀ > 0`; uniqueness on
  `(T, ∞)`, `T ≥ 0`.
* **`ab_channel_global_second_solution`.** The global second solution `Y` at every order `ν ≥ 0` (integer orders included):
  Wronskian `1` with `J_ν`, `|Y| ≍ r^{−ν}` (`ν > 0`) or `−log r` (`ν = 0`) at `0⁺`, and every
  solution on `(T, ∞)` is `a J_ν + b Y`.
* **QA-11.11.** Global form of `ab_channel_limit_point_circle_all`: every global solution is in `L²((0, 1], r dr)` iff
  `ν < 1`.
* **QA-11.12.** Weyl classification of each channel, pointwise: limit circle at `0` iff `ν < 1`,
  limit point at `∞`, no nonzero solution in `L²((0, ∞), r dr)`.

Not covered: deficiency indices, self-adjointness and self-adjoint extensions (Weyl's
alternative and the `L²` operator theory are not in Mathlib); identification of `Y` with Bessel
`Y_ν`; a global existence theorem for general linear equations with continuous coefficients
(only the channel equation is treated: to the right by Picard–Lindelöf, towards `0` by the
reduction-of-order basis).

Sources: as rounds 9–10 (D. Fermi, arXiv:2407.15115, §3.1; DLMF §10.2, 10.7, 10.17 for the
oscillatory behaviour at infinity). Catalogue ids: QA-11.10–QA-11.12 (proposed); the other results are unnumbered. Written by
Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set Metric MeasureTheory
open scoped Topology NNReal

namespace Coelestis.AdvancedQuantum

/-- **QA-11.10 (proposed). Limit point at `∞` for every channel, `k > 0`.** For every real order
`ν ≥ 0`, `k > 0` and `T ≥ 0`, a solution `f` of the channel equation on `(T, ∞)` lies in
`L²((b, ∞), r dr)` for some `b` if and only if `f = 0` on `(T, ∞)`. So no nonzero solution is
square-integrable near `∞` (Weyl's limit-point case, in its strong form at positive energy). -/
theorem ab_channel_limit_point_infty (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) (T : ℝ) (hT : 0 ≤ T)
    (f : ℝ → ℝ)
    (hf : ∀ r, T < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
      abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    (∃ b : ℝ, IntegrableOn (fun r => r * f r ^ 2) (Ioi b)) ↔ ∀ r, T < r → f r = 0 := by
  sorry

/-- **`ab_channel_limit_point_infty_zero_energy` (unnumbered). Limit point at `∞` at zero energy.** At `k = 0` the power `r^ν`
(`ν ≥ 0`; the constant `1` at `ν = 0`) solves the order-`ν` channel equation on `r > 0`, and it
lies in `L²((b, ∞), r dr)` for no `b`. So at `k = 0` not every solution is square-integrable
near `∞` (limit point; unlike `k > 0`, the solution `r^{−ν}`, `ν > 1`, is square-integrable
there). -/
theorem ab_channel_limit_point_infty_zero_energy (ν : ℝ) (hν : 0 ≤ ν) :
    (∀ r, 0 < r → DifferentiableAt ℝ (fun x : ℝ => x ^ ν) r ∧
      DifferentiableAt ℝ (deriv fun x : ℝ => x ^ ν) r ∧
      abRadialKinetic ν (fun x : ℝ => x ^ ν) r = 0 ^ 2 * r ^ 2 * r ^ ν) ∧
    ∀ b : ℝ, ¬ IntegrableOn (fun r : ℝ => r * (r ^ ν) ^ 2) (Ioi b) := by
  sorry

/-- **`ab_channel_global_existence` (unnumbered). Global existence and uniqueness for the channel equation.** For real
`ν ≥ 0` and `k > 0`: every initial value problem `f(r₀) = p`, `f'(r₀) = q` at `r₀ > 0` has a
solution on all of `r > 0`; and two solutions on `(T, ∞)`, `T ≥ 0`, with the same value and
derivative at one point `r₁ > T` agree on `(T, ∞)`. (Existence to the right of the puncture by
gluing Picard–Lindelöf solutions of uniform length; towards the puncture by the reduction-of-order
basis of round 10; uniqueness by Grönwall, Mathlib's `ODE_solution_unique_of_mem_Ioo`.) -/
theorem ab_channel_global_existence (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    (∀ r₀ p q : ℝ, 0 < r₀ → ∃ f : ℝ → ℝ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) ∧ f r₀ = p ∧ deriv f r₀ = q) ∧
    (∀ T, 0 ≤ T → ∀ f g : ℝ → ℝ,
      (∀ r, T < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      (∀ r, T < r → DifferentiableAt ℝ g r ∧ DifferentiableAt ℝ (deriv g) r ∧
        abRadialKinetic ν g r = k ^ 2 * r ^ 2 * g r) →
      ∀ r₁, T < r₁ → f r₁ = g r₁ → deriv f r₁ = deriv g r₁ → ∀ r, T < r → f r = g r) := by
  sorry

/-- **`ab_channel_global_second_solution` (unnumbered). A global second solution at every order `ν ≥ 0`, integer orders
included.** For `k > 0` there is a solution `Y` of the order-`ν` channel equation on all of
`r > 0` (no Bessel `Y_ν` used) with Wronskian `r (J_ν Y' − J_ν' Y) = 1` with `J_ν(k·)` on
`r > 0`; near `0⁺`, `|Y| ≍ r^{−ν}` for `ν > 0` and `|Y| ≍ −log r` for `ν = 0`; and every
solution on `(T, ∞)`, `T ≥ 0`, is `a J_ν(k·) + b Y` there. -/
theorem ab_channel_global_second_solution (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    ∃ Y : ℝ → ℝ,
      (∀ r, 0 < r → DifferentiableAt ℝ Y r ∧ DifferentiableAt ℝ (deriv Y) r ∧
        abRadialKinetic ν Y r = k ^ 2 * r ^ 2 * Y r) ∧
      (∀ r, 0 < r →
        r * (abBesselSeries ν k r * deriv Y r - deriv (abBesselSeries ν k) r * Y r) = 1) ∧
      (0 < ν → ∃ c C : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
        c * r ^ (-ν) ≤ |Y r| ∧ |Y r| ≤ C * r ^ (-ν)) ∧
      (ν = 0 → ∃ c C : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
        c * (-Real.log r) ≤ |Y r| ∧ |Y r| ≤ C * (-Real.log r)) ∧
      (∀ T, 0 ≤ T → ∀ f : ℝ → ℝ,
        (∀ r, T < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
          abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
        ∃ a b : ℝ, ∀ r, T < r → f r = a * abBesselSeries ν k r + b * Y r) := by
  sorry

/-- **QA-11.11 (proposed). Limit circle at the puncture, global form, every real order
`ν ≥ 0`.** For `k > 0`: every solution of the channel equation on `r > 0` lies in
`L²((0, 1], r dr)` if and only if `ν < 1`. This restates `ab_channel_limit_point_circle_all` without the local
formulation: for `ν ≥ 1` (integer orders included) the global second solution of `ab_channel_global_second_solution` is
not square-integrable near `0`. -/
theorem ab_channel_limit_circle_global (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    (∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1)) ↔ ν < 1 := by
  sorry

/-- **QA-11.12 (proposed). Weyl classification of each channel.** For real `ν ≥ 0` and `k > 0`,
pointwise (no operator theory): the puncture is limit circle iff `ν < 1` (every solution near
`0` is in `L²(r dr)` near `0`, `ab_channel_limit_point_circle_all`; equivalently every global solution is in
`L²((0, 1], r dr)`, QA-11.11); the endpoint `∞` is limit point (no nonzero solution on
`(T, ∞)` is square-integrable near `∞`, QA-11.10); hence no nonzero solution lies in
`L²((0, ∞), r dr)`. Deficiency indices and self-adjoint extensions are not formalized. -/
theorem ab_channel_weyl_classification (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    ((∀ T, 0 < T → ∀ f : ℝ → ℝ,
      (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      ∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 ε)) ↔ ν < 1) ∧
    ((∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1)) ↔ ν < 1) ∧
    (∀ T, 0 ≤ T → ∀ f : ℝ → ℝ,
      (∀ r, T < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      (∃ b : ℝ, IntegrableOn (fun r => r * f r ^ 2) (Ioi b)) → ∀ r, T < r → f r = 0) ∧
    (∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      (IntegrableOn (fun r => r * f r ^ 2) (Ioi 0) ↔ ∀ r, 0 < r → f r = 0)) := by
  sorry

section ProofOnlyMirror

/-- The radial equation as a first-order system `(f, f')' = v(t, (f, f'))`, with the
coefficients frozen at `max t a`; it agrees with the true system for `t ≥ a`. -/
noncomputable def abTruncField (ν k a t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, -(x.2 / max t a) + (ν ^ 2 / max t a ^ 2 - k ^ 2) * x.1)

end ProofOnlyMirror

end Coelestis.AdvancedQuantum
