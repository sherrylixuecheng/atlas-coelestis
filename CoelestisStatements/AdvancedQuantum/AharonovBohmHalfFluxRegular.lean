import CoelestisStatements.AdvancedQuantum.AharonovBohmHalfFluxRadial
import CoelestisStatements.AdvancedQuantum.AharonovBohmAbelScattering

/-!
# QA-11 · Half-flux Aharonov–Bohm channels: the regular radial solution and its phase

At normalized flux `α = 1/2` the angular channels `m = 0` and `m = 1` both have cylindrical order
`|m − α| = 1/2` (QA-58), and their radial equation
`−r² f'' − r f' + (1/2)² f = k² r² f` on the punctured half-line `r > 0` is solved in closed form.

* **Regular solution, unique up to scale.** Every twice differentiable solution on `r > 0` that is
  bounded on `(0, 1]` is a real multiple of `r^{−1/2} sin(kr)` (for `k ≠ 0`). The proof conjugates
  by `√r`, which turns the equation into `g'' = −k² g`; a conserved energy `g'² + k² g²` gives
  `g = a sin(kr) + b cos(kr)`, and boundedness at the puncture forces `b = 0`. So the regularity
  condition at the flux line selects the profile used in QA-58 and nothing else.
* **Outgoing/incoming ratio.** Writing `√r f(r) = c (e^{−ikr} + R e^{ikr})`, the ratio is exactly
  `R = −1 = e^{−iπ(ν + 1/2)}` at `ν = 1/2`, the Hankel phase of the standing wave
  `cos(kr − νπ/2 − π/4)` (`abHankelRatio`).
* **Partial-wave character.** The character `exp(iπ(|m| − |m − α|))` used in
  `AharonovBohmAbelScattering` is, for every flux and channel, the quotient of the Hankel ratios
  of orders `|m − α|` and `|m|`. At half flux and `m ∈ {0, 1}` the numerator is the ratio
  computed above from the regular solution itself.

Not covered: the free reference channels (Bessel functions `J_{|m|}` and their large-`r`
asymptotics, absent from Mathlib), so the denominator `abHankelRatio |m|` stays the standard
Hankel phase; the other half-flux channels (`ν = 3/2, 5/2, …`); general flux, where the AB
channel needs Bessel asymptotics of non-half-integer order; the operator domain and the
assembled planar scattering amplitude.

Catalogue: QA-11 (planar partial-wave results); builds on QA-58 and the QA-11 Abel module.
-/

set_option autoImplicit false

open Filter Set Complex
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Outgoing-to-incoming amplitude ratio of the standing wave `cos(kr − νπ/2 − π/4)`:
`cos(x − φ) = (e^{−iφ} e^{ix} + e^{iφ} e^{−ix}) / 2`, so the ratio is `e^{−2iφ}` with
`φ = νπ/2 + π/4`. This is the Hankel phase of a cylindrical wave of order `ν`. -/
noncomputable def abHankelRatio (ν : ℝ) : ℂ :=
  Complex.exp (-(((Real.pi * (ν + 1 / 2)) : ℝ) : ℂ) * I)

/-- The Aharonov–Bohm partial-wave character is the quotient of the Hankel ratios of the
flux-shifted order `|m − α|` and the free order `|m|`. -/
theorem abPlanarCharacter_eq_hankelRatio (α : ℝ) (m : ℤ) :
    abPlanarCharacter α m = abHankelRatio |(m : ℝ) - α| / abHankelRatio |(m : ℝ)| := by
  sorry

/-- **Regular half-order radial solutions.** For `k ≠ 0`, every solution of the half-order radial
equation on `r > 0` that is twice differentiable there and bounded on `(0, 1]` is a real multiple
of `r^{−1/2} sin(kr)`. -/
theorem ab_half_flux_regular_unique (k : ℝ) (hk : k ≠ 0) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic (1 / 2) f r = k ^ 2 * r ^ 2 * f r)
    (hBdd : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) :
    ∃ a : ℝ, ∀ r, 0 < r → f r = a * (r ^ (-(1 / 2) : ℝ) * Real.sin (k * r)) := by
  sorry

/-- **Half-flux channel phase.** In the channels `m = 0, 1` at flux `1/2`, every regular radial
solution has the form `√r f(r) = c (e^{−ikr} + R e^{ikr})` with outgoing/incoming ratio `R` equal
to the Hankel ratio of the flux-shifted order `|m − 1/2| = 1/2`, and the partial-wave character
of `AharonovBohmAbelScattering` is that ratio divided by the free Hankel ratio of order `|m|`. -/
theorem ab_half_flux_channel_out_in (m : ℤ) (hm : m = 0 ∨ m = 1) (k : ℝ) (hk : k ≠ 0)
    (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic |(m : ℝ) - 1 / 2| f r = k ^ 2 * r ^ 2 * f r)
    (hBdd : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) :
    (∃ c : ℂ, ∀ r, 0 < r →
      ((Real.sqrt r * f r : ℝ) : ℂ) =
        c * (Complex.exp (-((k * r : ℝ) : ℂ) * I) +
          abHankelRatio |(m : ℝ) - 1 / 2| * Complex.exp (((k * r : ℝ) : ℂ) * I))) ∧
    abPlanarCharacter (1 / 2) m = abHankelRatio |(m : ℝ) - 1 / 2| / abHankelRatio |(m : ℝ)| := by
  sorry


end Coelestis.AdvancedQuantum
