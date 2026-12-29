import CoelestisStatements.AdvancedQuantum.AharonovBohmHalfFluxRadial

/-!
# QA-11 · Aharonov–Bohm channels at general flux: regular solution and asymptotic phase

At normalized flux `α` the angular channel `m` has cylindrical order `ν = |m − α|`, and the
radial equation is `−r² f'' − r f' + ν² f = k² r² f` on `r > 0` (`abRadialKinetic`). For
non-integer `α` every order is positive, but it is in general not a half-integer, so the
solutions are Bessel functions of real order and are not elementary. This module proves, for
every real order, the two structural facts that make the Aharonov–Bohm partial-wave phase a
property of the channel, without constructing Bessel functions.

* **Asymptotic standing wave (any real `ν`, `k > 0`).** Every solution satisfies
  `√r f(r) = A cos(kr) + B sin(kr) + O(1/r)` on `r ≥ 1`, and `A = B = 0` only for the zero
  solution. Proof: `g = √r f` solves `g'' = ((ν² − 1/4)/r² − k²) g`; the amplitudes
  `a = g cos − g' sin / k`, `b = g sin + g' cos / k` have derivatives `O(|g|/r²)`; the energy
  `E = g² + g'²/k²` obeys `|E'| ≤ (|ν² − 1/4|/k) E / r²`, so `E e^{K/r}` decreases (`E` is bounded)
  and `E e^{−K/r}` increases (so `E → 0` at infinity forces `E ≡ 0`). Monotone brackets
  `a ∓ K'/r` give the limits with an `O(1/r)` error.
* **Regular solutions are unique up to scale (`ν > 0`, any real `ν`).** If `f₁, f₂` are bounded on
  `(0, 1]`, their Wronskian `r (f₁ f₂' − f₁' f₂)` is zero. Proof: it is constant; near the origin
  `ν² − k² r² ≥ ν²/2`, so with `F = r f'` the quantity `h = 2 f F` increases and `(h)' ≥ ν² f²/r`;
  a log-growth argument shows `f → 0`, and the energy `F² − (ν² − k² r²) f²` (increasing,
  nonnegative) shows `F → 0`. Hence the asymptotic amplitudes of `f₁, f₂` are parallel, and
  `f₂ − c f₁` has zero amplitudes, so it vanishes.
* **Flux channels.** For non-integer `α` and every `m`, a nonzero regular solution has a nonzero
  asymptotic standing wave, and every regular solution of the channel is a real multiple of it,
  so its asymptotic phase is determined by `(α, m, k)` alone.

Not covered: the value of the phase (the Bessel asymptotic `cos(kr − νπ/2 − π/4)` of the regular
solution, DLMF 10.17.3, needs a connection formula between the origin and infinity); the existence
of a nonzero regular solution for non-half-integer `ν` (Bessel series); the free channels
`J_{|m|}`; `ν = 0` (integer flux); the operator domain and the planar amplitude.

Catalogue: QA-11.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- **Asymptotic standing wave of every channel.** For any real order `ν` and `k > 0`, every
solution of the radial equation on `r > 0` satisfies
`√r f(r) = A cos(kr) + B sin(kr) + O(1/r)` on `r ≥ 1`, and the amplitudes vanish only for the
zero solution. -/
theorem ab_radial_asymptotic_amplitude (ν k : ℝ) (hk : 0 < k) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    ∃ A B C : ℝ, (∀ r, 1 ≤ r →
        |Real.sqrt r * f r - (A * Real.cos (k * r) + B * Real.sin (k * r))| ≤ C / r) ∧
      (A = 0 → B = 0 → ∀ r, 0 < r → f r = 0) := by
  sorry

/-- **Regular solutions of every positive order are unique up to scale.** For real `ν > 0` and
`k > 0`, if `f₁` and `f₂` solve the radial equation on `r > 0`, are twice differentiable there,
are bounded on `(0, 1]`, and `f₁` is not identically zero, then `f₂` is a real multiple of `f₁`. -/
theorem ab_general_order_regular_unique (ν k : ℝ) (hν : 0 < ν) (hk : 0 < k) (f₁ f₂ : ℝ → ℝ)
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

/-- **Aharonov–Bohm channels at non-integer flux.** For non-integer normalized flux `α`, every
channel `m` and `k > 0`: a regular radial solution (twice differentiable on `r > 0`, bounded on
`(0, 1]`, not identically zero) has a nonzero asymptotic standing wave
`√r f(r) = A cos(kr) + B sin(kr) + O(1/r)`, and every regular solution of the same channel is a
real multiple of it. So the asymptotic phase of the regular solution is fixed by `(α, m, k)`. -/
theorem ab_flux_channel_regular_phase (α : ℝ) (hα : ∀ n : ℤ, (n : ℝ) ≠ α) (m : ℤ) (k : ℝ)
    (hk : 0 < k) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f r = k ^ 2 * r ^ 2 * f r)
    (hBdd : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C)
    (hne : ∃ r, 0 < r ∧ f r ≠ 0) :
    (∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ r, 1 ≤ r →
        |Real.sqrt r * f r - (A * Real.cos (k * r) + B * Real.sin (k * r))| ≤ C / r) ∧
    ∀ f' : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f' r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f') r) →
      (∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f' r = k ^ 2 * r ^ 2 * f' r) →
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |f' r| ≤ C) →
      ∃ c : ℝ, ∀ r, 0 < r → f' r = c * f r := by
  sorry

end Coelestis.AdvancedQuantum
