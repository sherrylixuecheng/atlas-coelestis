import ContinuumMechanics.Contact.Hertz

/-!
# EA-42 · Hertz sphere contact from half-space displacement matching (proof)

Proofs of the statements in `CoelestisStatements/Elasticity/HertzHalfSpaceMatching.lean`, under
the same names. See the statement file for the theory, the setting and what is not covered.
Catalogue id EA-42 (proposed), local extension of EA-22.

**Assumed, not derived.** The Boussinesq displacement of the semi-ellipsoidal pressure,
`C π p₀ (2a² - r²)/(4a)` on the contact disk, enters as the hypothesis `hBoussinesq`.

**Proof sketch.** Write `u` for the combined displacement and `E` for `E*`.
* Compatibility at the centre (`r = 0`) and at the rim (`r = a`) gives
  `E⁻¹ π p₀ a/2 = δ` and `E⁻¹ π p₀ a/4 = δ - a²/(2R)`. Subtracting gives the curvature match
  `π p₀ R = 2 a E`, and then `δ = a²/R`.
* The imported disk integral `integral_disk_hertz` turns the load balance into
  `F = (2/3) π a² p₀`. With `π p₀ R = 2 a E` this is `a³ = 3 F R/(4E)`, so
  `a = (3FR/(4E))^{1/3}` by the imported `pow_three_cbrt`, and `p₀ = 3F/(2π a²)`.
* Two spheres: the per-body compliances add to `1/E*` (`inv_effModulus`) and the gaps
  `r²/(2Rᵢ)` add to `r²/(2R)` (`inv_effRadius`), reducing to the combined case.
* Consistency: with `a³ = 3FR/(4E)` (`contactRadius_pow_three`) both sides of the compatibility
  condition equal `(2a² - r²)/(2R)`; the load is the imported `force_balance`.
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
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have ha0 : a ≠ 0 := ha.ne'
  have hE0 : E ≠ 0 := hE.ne'
  have hR0 : R ≠ 0 := hR.ne'
  -- compatibility at the centre and at the rim of the contact disk
  have hCentre : E⁻¹ * (π * p₀ * (2 * a ^ 2 - 0 ^ 2) / (4 * a)) = δ - 0 ^ 2 / (2 * R) :=
    (hBoussinesq 0 le_rfl ha.le).symm.trans (hCompat 0 le_rfl ha.le)
  have hRim : E⁻¹ * (π * p₀ * (2 * a ^ 2 - a ^ 2) / (4 * a)) = δ - a ^ 2 / (2 * R) :=
    (hBoussinesq a ha.le le_rfl).symm.trans (hCompat a ha.le le_rfl)
  -- curvature match: `π p₀ R = 2 a E`
  have hCurv : π * p₀ * R = 2 * a * E := by
    have hDiff : E⁻¹ * (π * p₀ * (2 * a ^ 2 - 0 ^ 2) / (4 * a)) -
        E⁻¹ * (π * p₀ * (2 * a ^ 2 - a ^ 2) / (4 * a)) = a ^ 2 / (2 * R) := by
      rw [hCentre, hRim]; ring
    calc π * p₀ * R
        = (E⁻¹ * (π * p₀ * (2 * a ^ 2 - 0 ^ 2) / (4 * a)) -
            E⁻¹ * (π * p₀ * (2 * a ^ 2 - a ^ 2) / (4 * a))) * (4 * E * R / a) := by
          field_simp <;> ring
      _ = a ^ 2 / (2 * R) * (4 * E * R / a) := by rw [hDiff]
      _ = 2 * a * E := by field_simp <;> ring
  -- the approach `δ = a²/R`
  have hApproach : δ = a ^ 2 / R := by
    have hδ : δ = E⁻¹ * (π * p₀ * (2 * a ^ 2 - 0 ^ 2) / (4 * a)) := by
      rw [hCentre]; ring
    calc δ = E⁻¹ * (π * p₀ * (2 * a ^ 2 - 0 ^ 2) / (4 * a)) := hδ
      _ = π * p₀ * R * a / (2 * E * R) := by field_simp <;> ring
      _ = 2 * a * E * a / (2 * E * R) := by rw [hCurv]
      _ = a ^ 2 / R := by field_simp <;> ring
  -- load balance through the imported disk integral
  have hForce : F = 2 / 3 * π * a ^ 2 * p₀ :=
    hLoad.symm.trans (integral_disk_hertz p₀ ha)
  have hCube : a ^ 3 = 3 * F * R / (4 * E) := by
    rw [hForce]
    calc a ^ 3 = 2 * a * E * a ^ 2 / (2 * E) := by field_simp <;> ring
      _ = π * p₀ * R * a ^ 2 / (2 * E) := by rw [hCurv]
      _ = 3 * (2 / 3 * π * a ^ 2 * p₀) * R / (4 * E) := by field_simp <;> ring
  have hRadius : a = contactRadius F R E := by
    rw [contactRadius, ← hCube, pow_three_cbrt ha.le]
  refine ⟨hRadius, ?_, ?_⟩
  · rw [maxPressure, ← hRadius, hForce]
    field_simp <;> ring
  · rw [approach, ← hRadius]
    exact hApproach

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
  refine hertz_contact_of_halfSpace (fun r => u₁ r + u₂ r) (effRadius_pos hR₁ hR₂)
    (effModulus_pos hE₁ hE₂ hν₁ hν₂) ha (fun r hr0 hra => ?_) (fun r hr0 hra => ?_) hLoad
  · show u₁ r + u₂ r = _
    rw [hBoussinesq₁ r hr0 hra, hBoussinesq₂ r hr0 hra, inv_effModulus]
    ring
  · show u₁ r + u₂ r = _
    rw [hCompat r hr0 hra,
      show r ^ 2 / (2 * effRadius R₁ R₂) = r ^ 2 / 2 * (effRadius R₁ R₂)⁻¹ by ring,
      inv_effRadius]
    ring

/-- **Consistency.** For `F, R, E* > 0` the Hertz contact radius, maximum pressure and approach
satisfy the compatibility condition `(1/E*) π p₀ (2a² - r²)/(4a) = δ - r²/(2R)` at every `r`,
and the Hertz pressure carries the load `F`. -/
theorem hertz_halfSpace_compatible {F R E : ℝ} (hF : 0 < F) (hR : 0 < R) (hE : 0 < E) :
    (∀ r : ℝ, E⁻¹ * (π * maxPressure F R E * (2 * contactRadius F R E ^ 2 - r ^ 2) /
        (4 * contactRadius F R E)) = approach F R E - r ^ 2 / (2 * R)) ∧
      ∫ q in disk (contactRadius F R E),
        hertzPressure (maxPressure F R E) (contactRadius F R E) q = F := by
  refine ⟨fun r => ?_, force_balance hF hR hE⟩
  have ha := contactRadius_pos hF hR hE
  have hCube := contactRadius_pow_three hF.le hR.le hE.le
  rw [maxPressure, approach]
  generalize contactRadius F R E = a at ha hCube ⊢
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have ha0 : a ≠ 0 := ha.ne'
  have hE0 : E ≠ 0 := hE.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have hF0 : F ≠ 0 := hF.ne'
  calc E⁻¹ * (π * (3 * F / (2 * π * a ^ 2)) * (2 * a ^ 2 - r ^ 2) / (4 * a))
      = 3 * F * (2 * a ^ 2 - r ^ 2) / (8 * E * a ^ 3) := by field_simp <;> ring
    _ = 3 * F * (2 * a ^ 2 - r ^ 2) / (8 * E * (3 * F * R / (4 * E))) := by rw [hCube]
    _ = a ^ 2 / R - r ^ 2 / (2 * R) := by field_simp <;> ring

end Coelestis.Elasticity
