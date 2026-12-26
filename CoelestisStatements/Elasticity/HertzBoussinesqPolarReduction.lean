import CoelestisStatements.Elasticity.HertzBoussinesqChord
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# EA-42 · The Boussinesq disk integral of the Hertz pressure

**Theory.** The normal surface displacement of a linear elastic half-space under a normal surface
pressure `p` is the Boussinesq potential `u(x) = C/π ∫∫ p(q)/|x − q| dq`, with compliance
`C = 1/E*`. For the semi-ellipsoidal Hertz pressure `p(q) = p₀ √(1 − |q|²/a²)` on the disk of
radius `a`, this module evaluates the integral at every field point `x = (r, 0)` with
`0 ≤ r < a`:

  `∫∫_{|q| ≤ a} p(q)/|x − q| dq = π² p₀ (2a² − r²)/(4a)`,

and uses it to remove the assumed displacement formula (`hBoussinesq`) from EA-42.1 and EA-42.2.

**Setting and assumptions.** `a > 0`, `0 ≤ r < a`; the field point lies on the first axis
(the integral is rotation invariant, and the displacement is taken as a function of `r = |x|`).
In the contact theorems the displacement inside the disk is the Boussinesq potential of the
pressure (hypothesis `hDisp`, the half-space model), the surfaces coincide there (`hCompat`) and
the pressure carries the load (`hLoad`).

**Proof sketch.** Outside the disk the integrand vanishes (`√` of a negative number is `0`), so
the set integral is the integral over the plane. Translate by `x`, pass to polar coordinates
`q = x + s (cos θ, sin θ)` with `integral_comp_polarCoord_symm`; the Jacobian `s` cancels
`1/|x − q| = 1/s`, leaving `(p₀/a) √(a² − r² − 2 r cos θ s − s²)`. This vanishes for `s > 2a`,
so the domain can be cut to `(0, 2a] × (−π, π)`, where the continuous integrand is integrable and
Fubini applies with `θ` outside. For each `θ` the integrand also vanishes beyond the exit point
`s₁(θ) = √(a² − r² + r² cos² θ) − r cos θ ≤ 2a`, so the inner integral is the chord integral
`hertzChordIntegral a r θ` of the stage-1 module, whose angular integral is
`π² (2a² − r²)/4` (`hertz_polar_boussinesq_eq`).

**Not covered.** The Boussinesq Green's function `1/(π E* |x − q|)` itself (three-dimensional
elasticity); field points on the rim and outside the disk, hence the outside-gap inequality;
`p ≥ 0` and uniqueness of the semi-ellipsoidal pressure (Abel inversion); tangential tractions.

Catalogue id: EA-42 (proposed EA-42.8–EA-42.11; EA-22 extension). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set ContinuumMechanics.Contact ContinuumMechanics.Torsion

namespace Coelestis.Elasticity

/-- **EA-42 reduction lemma.** For `a > 0` and a field point `(r, 0)` with `0 ≤ r < a`, the
Boussinesq integral of the Hertz pressure over the contact disk equals `p₀/a` times the
polar-coordinate integral `hertzPolarBoussinesq a r` of the stage-1 module. -/
theorem hertz_boussinesq_polar_reduction (p₀ a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hra : r < a) :
    ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2) =
      p₀ / a * hertzPolarBoussinesq a r := by
  sorry

/-- **Closed form of the Boussinesq integral of the Hertz pressure** inside the contact disk:
`∫∫_{|q| ≤ a} p₀ √(1 − |q|²/a²)/|x − q| dq = π² p₀ (2a² − r²)/(4a)` for `|x| = r < a`. -/
theorem hertz_boussinesq_integral_eq (p₀ a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hra : r < a) :
    ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2) =
      π ^ 2 * p₀ * (2 * a ^ 2 - r ^ 2) / (4 * a) := by
  sorry

/-- **Hertz contact from the Boussinesq integral (EA-42.1 without `hBoussinesq`).** If the
combined normal surface displacement inside the contact disk is the Boussinesq potential of the
semi-ellipsoidal pressure, `u(r) = (1/(π E*)) ∫∫_{disk a} p(q)/|x − q| dq` at `x = (r, 0)`
(hypothesis `hDisp`, the half-space model), the deformed surfaces coincide there,
`u(r) = δ − r²/(2R)` for `0 ≤ r < a`, and the pressure carries the load `F`, then `a`, `p₀` and
`δ` are the Hertz contact radius, maximum pressure and approach. -/
theorem hertz_contact_of_boussinesq_integral {F R E a p₀ δ : ℝ} (u : ℝ → ℝ) (hR : 0 < R)
    (hE : 0 < E) (ha : 0 < a)
    (hDisp : ∀ r, 0 ≤ r → r < a →
      u r = E⁻¹ / π * ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2))
    (hCompat : ∀ r, 0 ≤ r → r < a → u r = δ - r ^ 2 / (2 * R))
    (hLoad : ∫ q in disk a, hertzPressure p₀ a q = F) :
    a = contactRadius F R E ∧ p₀ = maxPressure F R E ∧ δ = approach F R E := by
  sorry

/-- **Two spheres from the Boussinesq integrals (EA-42.2 without `hBoussinesq₁,₂`).** Each
half-space `i` has compliance `(1 − νᵢ²)/Eᵢ` and its surface displacement inside the contact disk
is `((1 − νᵢ²)/Eᵢ)/π` times the Boussinesq integral of the semi-ellipsoidal pressure. If the
deformed surfaces coincide there, `u₁ + u₂ = δ − (r²/(2R₁) + r²/(2R₂))` for `0 ≤ r < a`, and the
pressure carries the load `F`, then `a`, `p₀`, `δ` are the Hertz values for the effective radius
and modulus. -/
theorem hertz_two_spheres_of_boussinesq_integral {R₁ R₂ E₁ ν₁ E₂ ν₂ F a p₀ δ : ℝ}
    (u₁ u₂ : ℝ → ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hν₁ : |ν₁| < 1) (hν₂ : |ν₂| < 1) (ha : 0 < a)
    (hDisp₁ : ∀ r, 0 ≤ r → r < a → u₁ r = (1 - ν₁ ^ 2) / E₁ / π *
      ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2))
    (hDisp₂ : ∀ r, 0 ≤ r → r < a → u₂ r = (1 - ν₂ ^ 2) / E₂ / π *
      ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2))
    (hCompat : ∀ r, 0 ≤ r → r < a →
      u₁ r + u₂ r = δ - (r ^ 2 / (2 * R₁) + r ^ 2 / (2 * R₂)))
    (hLoad : ∫ q in disk a, hertzPressure p₀ a q = F) :
    a = contactRadius F (effRadius R₁ R₂) (effModulus E₁ ν₁ E₂ ν₂) ∧
      p₀ = maxPressure F (effRadius R₁ R₂) (effModulus E₁ ν₁ E₂ ν₂) ∧
      δ = approach F (effRadius R₁ R₂) (effModulus E₁ ν₁ E₂ ν₂) := by
  sorry

end Coelestis.Elasticity
