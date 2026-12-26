import CoelestisStatements.Elasticity.HertzHalfSpaceMatching
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# EA-42 · Evaluating the Hertz–Boussinesq potential integral in polar coordinates

**Theory.** In Hertz contact the normal surface displacement of a half-space under the
semi-ellipsoidal pressure `p(q) = p₀ √(1 − |q|²/a²)` is the Boussinesq integral
`u(x) = C/π ∫∫_{|q| ≤ a} p(q)/|x − q| dq` with compliance `C = (1 − ν²)/E` (or `1/E*`). EA-42.1
assumes its closed form `u(r) = C π p₀ (2a² − r²)/(4a)` on the contact disk (`hBoussinesq`). This
module evaluates the integral after the change to polar coordinates `q = x + s(cos θ, sin θ)`
centred at the field point `x = (r, 0)`, following Johnson, *Contact Mechanics*, §3.4:
the factor `1/s` cancels the Jacobian `s`, and for each direction `θ` the chord integral
`∫₀^{s₁(θ)} √(a² − r² − 2 r cos θ s − s²) ds` closes in elementary functions.

**Setting.** `0 ≤ r < a` (field point strictly inside the contact disk), so that
`α² = a² − r² > 0`. Directions `θ ∈ (−π, π)` as in Mathlib's `polarCoord`. The chord from `x` in
direction `θ` leaves the disk at `s₁(θ) = √(α² + (r cos θ)²) − r cos θ`.

**What is derived.**
* `integral_sqrt_one_sub_sq_from`: `∫_b^1 √(1 − x²) dx = (π/2 − arcsin b − b √(1 − b²))/2` for
  `b ∈ [−1, 1]`.
* `hertz_chord_integral`: for `α > 0`,
  `∫₀^{√(α²+β²) − β} √(α² − 2βs − s²) ds = ((α² + β²)(π/2 − arcsin(β/√(α²+β²))) − αβ)/2`.
* `hertz_polar_boussinesq_eq`: the angular integral of the chord integrals is
  `∫_{−π}^{π} chord(θ) dθ = π² (2a² − r²)/4`: the odd part in `cos θ` cancels between `θ` and
  `θ − π`, and the even part is `(π/4)(α² + r² cos² θ)`.
* `hertz_contact_of_polar_halfSpace`: EA-42.1's conclusions (Hertz radius, maximum pressure,
  approach) with `hBoussinesq` replaced by `hPolar`, the displacement written as the
  polar-coordinate integral `u(r) = (1/E*) (p₀/(π a)) ∫_{−π}^{π} chord(θ) dθ`, and with matching
  required only inside the disk (`0 ≤ r < a`).

**Assumption that remains (explicit hypothesis `hPolar`).** The passage from the area integral
over the disk to the iterated polar integral centred at `x` (translation, `polarCoord`, Fubini,
and the cancellation of the integrable singularity `1/|x − q|`), and the Boussinesq Green's
function of the half-space itself. The exact remaining lemma is stated in the KSA drafts report.

**Proof sketch.** Substitute `s = c x − β` (`c = √(α² + β²)`) to reach `c² ∫_{β/c}^1 √(1 − x²)`,
then `x = sin t`, `∫ cos² t`. In the angle, split off the odd part `O(r cos θ)` with
`O(−β) = −O(β)` and use `cos(θ − π) = −cos θ`; integrate `cos²`.

**Not covered.** The field point on the rim and outside the disk (outside-gap inequality),
the uniqueness of the semi-ellipsoidal pressure (Abel inversion), the Boussinesq solution, and
non-parabolic or tangentially loaded contacts.

This is also the step that EA-22's Boussinesq route needs: once `hPolar` is discharged, EA-22's
extension through EA-42 no longer assumes the displacement formula.

Catalogue id: EA-42 (proposed EA-42.4–EA-42.7). Statement and proof written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set intervalIntegral ContinuumMechanics.Contact
  ContinuumMechanics.Torsion

namespace Coelestis.Elasticity

/-- Chord integral of `√(a² − |q|²)` along the ray `q = (r, 0) + s (cos θ, sin θ)`, `s ≥ 0`, up
to the rim of the disk of radius `a`. -/
noncomputable def hertzChordIntegral (a r θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(√(a ^ 2 - r ^ 2 + (r * cos θ) ^ 2) - r * cos θ),
    √(a ^ 2 - r ^ 2 - 2 * (r * cos θ) * s - s ^ 2)

/-- The Hertz–Boussinesq integral in polar coordinates centred at the field point `(r, 0)`. -/
noncomputable def hertzPolarBoussinesq (a r : ℝ) : ℝ :=
  ∫ θ in (-π)..π, hertzChordIntegral a r θ

/-- `∫_b^1 √(1 − x²) dx = (π/2 − arcsin b − b √(1 − b²))/2` for `−1 ≤ b ≤ 1`. -/
theorem integral_sqrt_one_sub_sq_from (b : ℝ) (hb₁ : -1 ≤ b) (hb₂ : b ≤ 1) :
    ∫ x in b..1, √(1 - x ^ 2) = (π / 2 - arcsin b - b * √(1 - b ^ 2)) / 2 := by
  sorry

/-- **Chord integral.** For `α > 0` and any `β`, with `c = √(α² + β²)`,
`∫₀^{c − β} √(α² − 2βs − s²) ds = ((α² + β²)(π/2 − arcsin(β/c)) − αβ)/2`. -/
theorem hertz_chord_integral (α β : ℝ) (hα : 0 < α) :
    ∫ s in (0 : ℝ)..(√(α ^ 2 + β ^ 2) - β), √(α ^ 2 - 2 * β * s - s ^ 2) =
      ((α ^ 2 + β ^ 2) * (π / 2 - arcsin (β / √(α ^ 2 + β ^ 2))) - α * β) / 2 := by
  sorry

/-- **Angular integral.** For `0 ≤ r < a` the Hertz–Boussinesq integral in polar coordinates
centred at `(r, 0)` is `∫_{−π}^{π} chord(θ) dθ = π² (2a² − r²)/4`. -/
theorem hertz_polar_boussinesq_eq (a r : ℝ) (hr : 0 ≤ r) (hra : r < a) :
    hertzPolarBoussinesq a r = π ^ 2 * (2 * a ^ 2 - r ^ 2) / 4 := by
  sorry

/-- **Hertz contact from the polar-coordinate Boussinesq integral.** If the combined surface
displacement inside the contact disk is `(1/E*) (p₀/(π a)) ∫_{−π}^{π} chord(θ) dθ` (hypothesis
`hPolar`: the Boussinesq integral written in polar coordinates centred at the field point), the
surfaces coincide there, `u(r) = δ − r²/(2R)` for `0 ≤ r < a`, and the pressure carries the
load `F`, then `a`, `p₀` and `δ` are the Hertz contact radius, maximum pressure and approach. The
closed form `π p₀ (2a² − r²)/(4a)` is derived, not assumed. -/
theorem hertz_contact_of_polar_halfSpace {F R E a p₀ δ : ℝ} (u : ℝ → ℝ) (hR : 0 < R)
    (hE : 0 < E) (ha : 0 < a)
    (hPolar : ∀ r, 0 ≤ r → r < a → u r = E⁻¹ * (p₀ / (π * a) * hertzPolarBoussinesq a r))
    (hCompat : ∀ r, 0 ≤ r → r < a → u r = δ - r ^ 2 / (2 * R))
    (hLoad : ∫ q in disk a, hertzPressure p₀ a q = F) :
    a = contactRadius F R E ∧ p₀ = maxPressure F R E ∧ δ = approach F R E := by
  sorry

end Coelestis.Elasticity
