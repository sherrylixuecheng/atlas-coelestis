import ContinuumMechanics.Contact.Hertz

/-!
# EA-42 · Hertz sphere contact from half-space displacement matching (statement)

**Theory.** Two elastic spheres (radii `R₁, R₂`, Young's moduli `E₁, E₂`, Poisson ratios
`ν₁, ν₂`) are pressed together by a normal load `F`. Each body is modelled as a linear elastic
half-space. In the parabolic approximation the initial gap between the surfaces at distance `r`
from the axis is `r²/(2R₁) + r²/(2R₂) = r²/(2R)`, with `1/R = 1/R₁ + 1/R₂`. Inside the contact
disk `r ≤ a` the deformed surfaces touch, so the normal displacements satisfy
`u₁(r) + u₂(r) = δ - r²/(2R)`, where `δ` is the approach of distant points. Hertz's pressure is
the semi-ellipsoid `p(r) = p₀ √(1 - r²/a²)`. Its surface displacement on one half-space is the
Boussinesq integral `(1 - ν²)/(π E) ∫∫ p(ξ)/|x - ξ| dξ`, which inside the disk is
`(1 - ν²)/E · π p₀ (2a² - r²)/(4a)` (Johnson, *Contact Mechanics*, §3.4 and §4.2). Matching the
quadratic profile with the gap at the centre and at the rim, together with the load balance
`∫∫ p = F`, forces

  `a = (3 F R/(4 E*))^{1/3}`,  `p₀ = 3F/(2π a²)`,  `δ = a²/R`,

with `1/E* = (1 - ν₁²)/E₁ + (1 - ν₂²)/E₂`.

This entry extends the imported EA-22 (`lean-mechanics` `ContinuumMechanics.Contact.Hertz`),
whose module takes the three formulas as definitions and proves the cubic identity and load
normalization. It reuses `contactRadius`, `maxPressure`, `approach`, `hertzPressure`,
`effRadius`, `effModulus` and the disk integral `integral_disk_hertz` from there.

**Setting and assumptions (all explicit hypotheses).**
* `hBoussinesq`: the closed form of the Boussinesq integral for the semi-ellipsoidal pressure,
  `u(r) = C π p₀ (2a² - r²)/(4a)` for `0 ≤ r ≤ a`, with compliance `C = (1 - ν²)/E` for one
  body or `1/E*` for the pair. This is **assumed, not derived**: the Boussinesq Green's
  function of the half-space and the evaluation of its singular disk integral are not
  formalized here.
* `hCompat`: contact compatibility inside the disk, `u(r) = δ - r²/(2R)` for `0 ≤ r ≤ a`
  (two-sphere form: `u₁ + u₂ = δ - (r²/(2R₁) + r²/(2R₂))`). Parabolic surfaces are assumed.
* `hLoad`: the pressure over the disk `x₁² + x₂² ≤ a²` integrates to `F`.
* `0 < a`, `0 < R` (or `0 < R₁, R₂`), `0 < E` (or `0 < E₁, E₂`, `|ν₁|, |ν₂| < 1`).

**What is covered.**
1. `hertz_contact_of_halfSpace`: with the combined compliance `1/E*`, the three hypotheses force
   the Hertz contact radius, maximum pressure and approach.
2. `hertz_two_spheres_of_halfSpace`: the same for two bodies with separate compliances
   `(1 - νᵢ²)/Eᵢ` and gaps `r²/(2Rᵢ)`; the effective modulus and radius arise from summing them.
3. `hertz_halfSpace_compatible`: conversely, for `F, R, E* > 0` the Hertz values satisfy the
   compatibility condition at every `r` and carry the load, so the hypotheses are consistent.

**Not covered.** The Boussinesq solution and the evaluation of the Hertz potential integral
(assumed above); the proof that the pressure must be semi-ellipsoidal (inversion of the
integral equation, Abel transform); the condition `p ≥ 0`, `p(a) = 0` and the inequality
`u < δ - r²/(2R)` outside the disk; exact spherical rather than parabolic surfaces; tangential
tractions, friction and dissimilar-material coupling (Dundurs parameter); line contact of
cylinders and elliptical contacts.

Catalogue id EA-42 (proposed), local extension of EA-22.
-/

namespace Coelestis.Elasticity

open Real MeasureTheory ContinuumMechanics.Contact ContinuumMechanics.Torsion

/-- **Matching the half-space displacement to the sphere gap fixes the Hertz solution.**
`u r` is the combined normal surface displacement `u₁ + u₂` of the two bodies at distance `r`
from the contact centre, `E` the effective modulus `E*` and `R` the effective radius.
If the Boussinesq displacement of the semi-ellipsoidal pressure `p₀ √(1 - r²/a²)` is
`(1/E*) π p₀ (2a² - r²)/(4a)` on the contact disk (hypothesis `hBoussinesq`, assumed), if the
deformed surfaces coincide there, `u r = δ - r²/(2R)` (hypothesis `hCompat`), and if the pressure
carries the load `F` (hypothesis `hLoad`), then `a`, `p₀` and `δ` are the Hertz contact radius
`(3FR/(4E*))^{1/3}`, maximum pressure `3F/(2πa²)` and approach `a²/R`. -/
theorem hertz_contact_of_halfSpace {F R E a p₀ δ : ℝ} (u : ℝ → ℝ) (hR : 0 < R) (hE : 0 < E)
    (ha : 0 < a)
    (hBoussinesq : ∀ r, 0 ≤ r → r ≤ a →
      u r = E⁻¹ * (π * p₀ * (2 * a ^ 2 - r ^ 2) / (4 * a)))
    (hCompat : ∀ r, 0 ≤ r → r ≤ a → u r = δ - r ^ 2 / (2 * R))
    (hLoad : ∫ q in disk a, hertzPressure p₀ a q = F) :
    a = contactRadius F R E ∧ p₀ = maxPressure F R E ∧ δ = approach F R E := by
  sorry

/-- **Two spheres.** Each half-space `i` has compliance `(1 - νᵢ²)/Eᵢ` and its Boussinesq
displacement under the semi-ellipsoidal pressure is `(1 - νᵢ²)/Eᵢ · π p₀ (2a² - r²)/(4a)` on
the contact disk (assumed). If the deformed surfaces coincide there,
`u₁ + u₂ = δ - (r²/(2R₁) + r²/(2R₂))`, and the pressure carries the load `F`, then `a`, `p₀`, `δ`
are the Hertz values for the effective radius `effRadius R₁ R₂` and effective modulus
`effModulus E₁ ν₁ E₂ ν₂`. -/
theorem hertz_two_spheres_of_halfSpace {R₁ R₂ E₁ ν₁ E₂ ν₂ F a p₀ δ : ℝ} (u₁ u₂ : ℝ → ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hν₁ : |ν₁| < 1)
    (hν₂ : |ν₂| < 1) (ha : 0 < a)
    (hBoussinesq₁ : ∀ r, 0 ≤ r → r ≤ a →
      u₁ r = (1 - ν₁ ^ 2) / E₁ * (π * p₀ * (2 * a ^ 2 - r ^ 2) / (4 * a)))
    (hBoussinesq₂ : ∀ r, 0 ≤ r → r ≤ a →
      u₂ r = (1 - ν₂ ^ 2) / E₂ * (π * p₀ * (2 * a ^ 2 - r ^ 2) / (4 * a)))
    (hCompat : ∀ r, 0 ≤ r → r ≤ a →
      u₁ r + u₂ r = δ - (r ^ 2 / (2 * R₁) + r ^ 2 / (2 * R₂)))
    (hLoad : ∫ q in disk a, hertzPressure p₀ a q = F) :
    a = contactRadius F (effRadius R₁ R₂) (effModulus E₁ ν₁ E₂ ν₂) ∧
      p₀ = maxPressure F (effRadius R₁ R₂) (effModulus E₁ ν₁ E₂ ν₂) ∧
      δ = approach F (effRadius R₁ R₂) (effModulus E₁ ν₁ E₂ ν₂) := by
  sorry

/-- **Consistency.** For `F, R, E* > 0` the Hertz contact radius, maximum pressure and approach
satisfy the compatibility condition `(1/E*) π p₀ (2a² - r²)/(4a) = δ - r²/(2R)` at every `r`,
and the Hertz pressure carries the load `F`. -/
theorem hertz_halfSpace_compatible {F R E : ℝ} (hF : 0 < F) (hR : 0 < R) (hE : 0 < E) :
    (∀ r : ℝ, E⁻¹ * (π * maxPressure F R E * (2 * contactRadius F R E ^ 2 - r ^ 2) /
        (4 * contactRadius F R E)) = approach F R E - r ^ 2 / (2 * R)) ∧
      ∫ q in disk (contactRadius F R E),
        hertzPressure (maxPressure F R E) (contactRadius F R E) q = F := by
  sorry

end Coelestis.Elasticity
