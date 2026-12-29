import CoelestisStatements.AdvancedQuantum.AharonovBohmBesselRegular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# QA-11 · Aharonov–Bohm channels: Poisson's integral and integer flux

The radial equation of the channel of order `ν` is `−r² f'' − r f' + ν² f = k² r² f` on `r > 0`
(`abRadialKinetic`); round 5 (`AharonovBohmBesselRegular`) built its regular solution as the Bessel
series `abBesselSeries ν k r = Σₙ (−1)ⁿ (kr/2)^{2n+ν} / (n! Γ(n+ν+1))` for `ν > 0`.

* **Poisson's integral (DLMF 10.9.4), `ν > −1/2`.**
  `J_ν(kr) = 2 (kr/2)^ν / (√π Γ(ν+½)) ∫₀¹ (1−t²)^{ν−½} cos(krt) dt`.
  Proof: expand `cos(krt)` in its power series and integrate term by term (dominated convergence,
  dominating function `(1−t²)^{ν−½} cosh(kr)`). The even moments
  `∫₀¹ (1−t²)^{a} t^{2n} dt = Γ(n+½)Γ(a+1) / (2Γ(n+a+3/2))` follow from Mathlib's Euler beta
  integral `B(u,v) = Γ(u)Γ(v)/Γ(u+v)` by the substitution `s = t²`, and Legendre's duplication
  formula gives `Γ(n+½) n! = (2n)! 4^{−n} √π`.
* **Order zero (integer flux).** For `ν = 0` a solution bounded on `(0, 1]` has `r f'(r) → 0`
  (indeed `|r f'(r)| ≤ 2k²M r`; otherwise `f' ≥ c/r` near `0` and `f` grows like `c log r`), so
  the Wronskian of two bounded solutions vanishes and they are proportional. With round 4 this
  gives uniqueness up to scale of the regular solution for every order `ν ≥ 0`. The Bessel
  series of order `0` (`J₀`) is a nonzero bounded solution, so for every real flux `α`, integer or
  not, every channel has an explicit regular solution with a nonzero asymptotic standing wave,
  and every regular solution of the channel is its multiple.

Not covered: the value of the phase (the regular solution's standing wave is
`∝ cos(kr − νπ/2 − π/4)`, DLMF 10.17.3); from Poisson's integral it needs the endpoint
asymptotics of `∫₀¹ (1−t)^{a} g(t) e^{ixt} dt` for non-integer `a > −1` (an Erdélyi-type lemma,
resting on `∫₀^∞ s^{a} e^{−is} ds = Γ(a+1) e^{−iπ(a+1)/2}`), which Mathlib does not provide. Also
not covered: the operator domain and the planar amplitude.

Catalogue: QA-11.
-/

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology Nat Interval

namespace Coelestis.AdvancedQuantum

/-- **`abBesselSeries_poisson` (proposed).** Poisson's integral (DLMF 10.9.4) for the Bessel series:
for `ν > −1/2`, `k > 0`, `r > 0`,
`J_ν(kr) = 2 (kr/2)^ν / (√π Γ(ν+½)) ∫₀¹ (1−t²)^{ν−½} cos(krt) dt`. -/
theorem abBesselSeries_poisson (ν k r : ℝ) (hν : -(1 / 2) < ν) (hk : 0 < k) (hr : 0 < r) :
    abBesselSeries ν k r = 2 * (k * r / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      ∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (k * r * t) := by
  sorry

/-- **QA-11.3 (proposed).** Regular solutions of every order `ν ≥ 0` are unique up to scale:
for `k > 0`, if `f₁`, `f₂` solve the radial equation on `r > 0`, are twice differentiable there,
are bounded on `(0, 1]`, and `f₁` is not identically zero, then `f₂` is a real multiple of `f₁`.
New at `ν = 0`, where the second solution grows like `log r`. -/
theorem ab_nonneg_order_regular_unique (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) (f₁ f₂ : ℝ → ℝ)
    (hDiff₁ : ∀ r, 0 < r → DifferentiableAt ℝ f₁ r)
    (hDiff2₁ : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f₁) r)
    (hRadial₁ : ∀ r, 0 < r → abRadialKinetic ν f₁ r = k ^ 2 * r ^ 2 * f₁ r)
    (hBdd₁ : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f₁ r| ≤ C)
    (hDiff₂ : ∀ r, 0 < r → DifferentiableAt ℝ f₂ r)
    (hDiff2₂ : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f₂) r)
    (hRadial₂ : ∀ r, 0 < r → abRadialKinetic ν f₂ r = k ^ 2 * r ^ 2 * f₂ r)
    (hBdd₂ : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f₂ r| ≤ C)
    (hne : ∃ r, 0 < r ∧ f₁ r ≠ 0) :
    ∃ c : ℝ, ∀ r, 0 < r → f₂ r = c * f₁ r := by
  sorry

/-- **QA-11.4 (proposed).** Every real flux `α` (integer or not), every channel `m`, `k > 0`:
the Bessel series of order `|m − α|` has a nonzero asymptotic standing wave
`A cos kr + B sin kr + O(1/r)`, and every regular radial solution of the channel (twice
differentiable on `r > 0`, bounded on `(0, 1]`) is a real multiple of it. This removes the
non-integer-flux hypothesis of `ab_flux_channel_regular_exists`; at integer flux the channel `m = α` has order `0`. -/
theorem ab_channel_regular_exists_every_flux (α : ℝ) (m : ℤ) (k : ℝ) (hk : 0 < k) :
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
