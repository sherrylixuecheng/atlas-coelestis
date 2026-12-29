import CoelestisStatements.AdvancedQuantum.AharonovBohmWeylEndpoints

/-!
# QA-11 · Aharonov–Bohm channels at nonreal energy: deficiency indices as solution counts

At normalized flux `α` the channel `m` has radial expression `τ_ν f = −f'' − f'/r + ν² f/r²` on
`L²((0, ∞), r dr)`, `ν = |m − α| ≥ 0`. For complex `z`, `τ_ν f = z f` is
`abRadialKineticC ν f r = z r² f r` with `abRadialKineticC ν f r = −r² f'' − r f' + ν² f`
(complex-valued `f : ℝ → ℂ`). Round 11 (`AharonovBohmWeylEndpoints`) classified the endpoints at
real energy `k² > 0`. This module counts the solutions in `L²((0, ∞), r dr)` at nonreal `z`,
which by von Neumann's definition are the deficiency indices of the minimal channel operator.

* **QA-11.13 (complex global existence).** The complex system with coefficients frozen at
  `max t a` is globally Lipschitz; round 11's Picard–Lindelöf gluing, run forward and on the
  time-reversed field, gives a solution on all of `ℝ` that solves the equation on `(a, ∞)`; the
  solutions for `a = min r s / 2` agree by uniqueness and glue to a solution on `r > 0`.
* **QA-11.14 (limit point at `∞`, `Im z ≠ 0`).** With `κ² = −z`, `Re κ = p > 0`, put
  `A = f' + κ f`, `B = f' − κ f`; then `A' = κ A + e`, `B' = −κ B + e`,
  `‖e‖ ≤ (M/r)(‖A‖ + ‖B‖)`. For `r ≥ R`, `‖A‖² − 4‖B‖²` increases (a solution that leaves the
  cone `4‖A‖² ≤ ‖B‖²` is bounded below, not `L²`) and `‖B‖² − 4‖A‖²` decreases (in the cone
  `‖B‖² e^{pr}` decreases, so `f` decays exponentially). A solution staying in the cone forever
  exists by Cantor's intersection theorem applied to the compact sets of initial data at `R`
  whose solution is in the cone at `R + n`. Any solution `L²` near `∞`, minus the right multiple
  of it, has `B(R) = 0` and must have `A(R) = 0`, hence vanishes.
* **QA-11.15 (the puncture, any complex `z`).** With `F = r f'`,
  `(‖f‖² + ‖F‖²) r^{1+ν²} e^{‖z‖r²/2}` increases, so `r ‖f‖² ≤ C r^{−ν²}`: every solution is
  `L²((0, 1], r dr)` for `ν < 1`. For `ν > 0` put `a = F + ν f`, `b = F − ν f`; if
  `‖b(r₁)‖ > 2‖a(r₁)‖` with `9‖z‖r₁² ≤ 8ν²`, then `(‖b‖² − 4‖a‖²) r^{2ν} e^{−9‖z‖r²/(8ν)}`
  decreases, so `‖f‖² ≥ c r^{−2ν}`, not `L²` near `0` when `ν ≥ 1`.
* **QA-11.16 (deficiency indices).** For `ν ≥ 0`, `Im z ≠ 0`: a nonzero solution in
  `L²((0, ∞), r dr)` exists iff `ν < 1`, and any two are proportional. For `ν ≥ 1` an `L²`
  solution stays in the cone `‖b‖ ≤ 2‖a‖` near `0`, so `‖a‖² ≤ C r^{2ν}` and `Im (r f' f̄) → 0`
  at `0⁺`; it is a multiple of the decaying solution, so `Im (r f' f̄) → 0` at `∞`; and
  `(Im (r f' f̄))' = −Im z · r ‖f‖²`, so `Im z · Im (r f' f̄)` is decreasing with limit `0` at both
  ends, hence `0`, hence `f = 0`.

Not covered: the `L²(r dr)` operator itself (minimal and maximal realizations, adjoints, the
von Neumann deficiency subspaces as subspaces of `L²`), self-adjoint extensions and their
parametrization, the general Weyl alternative for Sturm–Liouville operators. The dimension is
stated as "a nonzero `L²` solution exists iff `ν < 1`, and any two are proportional", not with
`Module.finrank` (the solution space would be a submodule whose definition embeds proofs).

Sources: D. Fermi, arXiv:2407.15115, §3.1 (deficiency indices of the radial channels: `(1, 1)`
for the two channels with Bessel order `|ℓ + α| < 1`, `(0, 0)` otherwise; read 2026-12-28 in the
arXiv HTML). Weyl's limit-point/limit-circle alternative is not used in the proofs (the count is
proved directly); its statement was not checked against a readable source [UNVERIFIED].
Catalogue ids: QA-11.13–QA-11.16 (proposed). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set Metric MeasureTheory
open scoped Topology NNReal

namespace Coelestis.AdvancedQuantum

/-- The order-`ν` radial expression `−r² f'' − r f' + ν² f` for a complex-valued `f`
(the complex-energy channel equation is `abRadialKineticC ν f r = z r² f r`). -/
noncomputable def abRadialKineticC (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  -((r : ℂ) ^ 2) * deriv (deriv f) r - (r : ℂ) * deriv f r + (ν : ℂ) ^ 2 * f r

/-- **QA-11.13 (proposed). Complex energy: global existence and uniqueness.** For every real
`ν` and complex `z`, every initial value problem `f(r₀) = p`, `f'(r₀) = q` at `r₀ > 0` for the
complex-valued channel equation `−r² f'' − r f' + ν² f = z r² f` has a solution on all of
`r > 0`; and two solutions on `(T, ∞)`, `T ≥ 0`, with the same value and derivative at one point
agree on `(T, ∞)`. -/
theorem ab_channel_complex_global_existence (ν : ℝ) (z : ℂ) :
    (∀ r₀ : ℝ, 0 < r₀ → ∀ p q : ℂ, ∃ f : ℝ → ℂ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) ∧ f r₀ = p ∧ deriv f r₀ = q) ∧
    (∀ T, 0 ≤ T → ∀ f g : ℝ → ℂ,
      (∀ r, T < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) →
      (∀ r, T < r → DifferentiableAt ℝ g r ∧ DifferentiableAt ℝ (deriv g) r ∧
        abRadialKineticC ν g r = z * (r : ℂ) ^ 2 * g r) →
      ∀ r₁, T < r₁ → f r₁ = g r₁ → deriv f r₁ = deriv g r₁ → ∀ r, T < r → f r = g r) := by
  sorry

/-- **QA-11.14 (proposed). Limit point at `∞` at nonreal energy.** For every real `ν` and every
`z` with `Im z ≠ 0` there is a nonzero solution of the channel equation on `r > 0` that is in
`L²((b, ∞), r dr)` for some `b`, and every solution on `r > 0` that is square-integrable near `∞`
is a complex multiple of it: exactly one solution up to scalars is `L²` near `∞`. -/
theorem ab_channel_limit_point_infty_complex (ν : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    ∃ f : ℝ → ℂ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) ∧
      (∃ r, 0 < r ∧ f r ≠ 0) ∧
      (∃ b : ℝ, IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi b)) ∧
      ∀ g : ℝ → ℂ,
        (∀ r, 0 < r → DifferentiableAt ℝ g r ∧ DifferentiableAt ℝ (deriv g) r ∧
          abRadialKineticC ν g r = z * (r : ℂ) ^ 2 * g r) →
        (∃ b : ℝ, IntegrableOn (fun r => r * ‖g r‖ ^ 2) (Ioi b)) →
        ∃ c : ℂ, ∀ r, 0 < r → g r = c * f r := by
  sorry

/-- **QA-11.15 (proposed). Limit circle at the puncture at every complex energy.** For real
`ν ≥ 0` and every complex `z`: every solution of the channel equation on `r > 0` lies in
`L²((0, 1], r dr)` if and only if `ν < 1`. -/
theorem ab_channel_limit_circle_complex (ν : ℝ) (hν : 0 ≤ ν) (z : ℂ) :
    (∀ f : ℝ → ℂ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) →
      IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioc 0 1)) ↔ ν < 1 := by
  sorry

/-- **QA-11.16 (proposed). Deficiency indices of each channel, as a solution-space statement.**
For real `ν ≥ 0` and `Im z ≠ 0` (in particular `z = ±i`): a nonzero solution of the channel
equation on `r > 0` lying in `L²((0, ∞), r dr)` exists if and only if `ν < 1`; and any two such
solutions are proportional. So the space of `L²((0, ∞), r dr)` solutions at energy `z` has
dimension `1` for `ν < 1` and `0` for `ν ≥ 1` (deficiency indices `(1, 1)` and `(0, 0)` of the
minimal channel operator, read through the von Neumann definition; the operator itself is not
formalized). -/
theorem ab_channel_deficiency_indices (ν : ℝ) (hν : 0 ≤ ν) (z : ℂ) (hz : z.im ≠ 0) :
    ((∃ f : ℝ → ℂ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) ∧
      (∃ r, 0 < r ∧ f r ≠ 0) ∧ IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi 0)) ↔ ν < 1) ∧
    (∀ f g : ℝ → ℂ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ g r ∧ DifferentiableAt ℝ (deriv g) r ∧
        abRadialKineticC ν g r = z * (r : ℂ) ^ 2 * g r) →
      (∃ r, 0 < r ∧ f r ≠ 0) →
      IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi 0) →
      IntegrableOn (fun r => r * ‖g r‖ ^ 2) (Ioi 0) →
      ∃ c : ℂ, ∀ r, 0 < r → g r = c * f r) := by
  sorry

section ProofOnlyMirror

/-- Proof-only shorthand: `f` solves the complex-energy channel equation on `(A, ∞)`. -/
def abSolC (ν : ℝ) (z : ℂ) (A : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ r, A < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
    abRadialKineticC ν f r = z * (r : ℂ) ^ 2 * f r

/-- The complex channel equation as a first-order system for `(f, f')`, coefficients frozen at
`max t a`. -/
noncomputable def abTruncFieldC (ν : ℝ) (z : ℂ) (a t : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (x.2, ((ν : ℂ) ^ 2 / ((max t a : ℝ) : ℂ) ^ 2 - z) * x.1 - x.2 / ((max t a : ℝ) : ℂ))

/-- Proof-only: `a = r f' + ν f` (grows like `r^ν` towards `0` for the regular solution). -/
noncomputable def abA0 (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ := (r : ℂ) * deriv f r + (ν : ℂ) * f r

/-- Proof-only: `b = r f' − ν f` (the `r^{−ν}` component). -/
noncomputable def abB0 (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ := (r : ℂ) * deriv f r - (ν : ℂ) * f r

/-- Proof-only: the boundary form `G = r f' f̄`. -/
noncomputable def abGC (f : ℝ → ℂ) (r : ℝ) : ℂ := (r : ℂ) * deriv f r * star (f r)

/-- Proof-only: `A = f' + κ f` (the growing component `e^{κ r}`). -/
noncomputable def abAI (κ : ℂ) (f : ℝ → ℂ) (r : ℝ) : ℂ := deriv f r + κ * f r

/-- Proof-only: `B = f' − κ f` (the decaying component `e^{−κ r}`). -/
noncomputable def abBI (κ : ℂ) (f : ℝ → ℂ) (r : ℝ) : ℂ := deriv f r - κ * f r

/-- Proof-only: the error term `ν² f / r² − f'/r`. -/
noncomputable def abEI (ν : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  (ν : ℂ) ^ 2 / (r : ℂ) ^ 2 * f r - deriv f r / (r : ℂ)

end ProofOnlyMirror

end Coelestis.AdvancedQuantum
