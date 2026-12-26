import Coelestis.Elasticity.HertzHalfSpaceMatching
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

-- Odd part (in `β = r cos θ`) of the closed-form chord integral (proof-only).
private noncomputable def hertzOddPart (A β : ℝ) : ℝ :=
  -((A + β ^ 2) * arcsin (β / √(A + β ^ 2)) + √A * β) / 2

private lemma hertzOddPart_neg (A β : ℝ) : hertzOddPart A (-β) = -hertzOddPart A β := by
  unfold hertzOddPart
  rw [neg_sq, neg_div (√(A + β ^ 2)) β, arcsin_neg]
  ring

private lemma hertzOddPart_continuous (A r : ℝ) (hA : 0 < A) :
    Continuous fun θ : ℝ => hertzOddPart A (r * cos θ) := by
  have hDen : ∀ θ : ℝ, √(A + (r * cos θ) ^ 2) ≠ 0 :=
    fun θ => (sqrt_pos.mpr (by positivity)).ne'
  have hNum : Continuous fun θ : ℝ => r * cos θ := continuous_const.mul continuous_cos
  have hSqrt : Continuous fun θ : ℝ => √(A + (r * cos θ) ^ 2) :=
    (continuous_const.add (hNum.pow 2)).sqrt
  have hRatio : Continuous fun θ : ℝ => r * cos θ / √(A + (r * cos θ) ^ 2) :=
    hNum.div hSqrt hDen
  exact ((((by fun_prop : Continuous fun θ : ℝ => A + (r * cos θ) ^ 2).mul
    (continuous_arcsin.comp hRatio)).add
      (by fun_prop : Continuous fun θ : ℝ => √A * (r * cos θ))).neg).div_const 2

/-- `∫_b^1 √(1 − x²) dx = (π/2 − arcsin b − b √(1 − b²))/2` for `−1 ≤ b ≤ 1`. -/
theorem integral_sqrt_one_sub_sq_from (b : ℝ) (hb₁ : -1 ≤ b) (hb₂ : b ≤ 1) :
    ∫ x in b..1, √(1 - x ^ 2) = (π / 2 - arcsin b - b * √(1 - b ^ 2)) / 2 := by
  calc ∫ x in b..1, √(1 - x ^ 2)
      = ∫ x in sin (arcsin b)..sin (π / 2), √(1 - x ^ 2) := by
        rw [sin_arcsin hb₁ hb₂, sin_pi_div_two]
    _ = ∫ x in arcsin b..(π / 2), √(1 - sin x ^ 2) * cos x :=
        (integral_comp_mul_deriv (fun x _ => hasDerivAt_sin x) continuousOn_cos
          (by fun_prop)).symm
    _ = ∫ x in arcsin b..(π / 2), cos x ^ 2 := by
        refine integral_congr_ae (MeasureTheory.ae_of_all _ fun x hx => ?_)
        rw [uIoc_of_le (arcsin_le_pi_div_two b), mem_Ioc] at hx
        rw [← cos_eq_sqrt_one_sub_sin_sq ((neg_pi_div_two_le_arcsin b).trans hx.1.le) hx.2,
          pow_two]
    _ = (π / 2 - arcsin b - b * √(1 - b ^ 2)) / 2 := by
        rw [integral_cos_sq, cos_pi_div_two, sin_pi_div_two, cos_arcsin, sin_arcsin hb₁ hb₂]
        ring

/-- **Chord integral.** For `α > 0` and any `β`, with `c = √(α² + β²)`,
`∫₀^{c − β} √(α² − 2βs − s²) ds = ((α² + β²)(π/2 − arcsin(β/c)) − αβ)/2`. -/
theorem hertz_chord_integral (α β : ℝ) (hα : 0 < α) :
    ∫ s in (0 : ℝ)..(√(α ^ 2 + β ^ 2) - β), √(α ^ 2 - 2 * β * s - s ^ 2) =
      ((α ^ 2 + β ^ 2) * (π / 2 - arcsin (β / √(α ^ 2 + β ^ 2))) - α * β) / 2 := by
  set c := √(α ^ 2 + β ^ 2) with hc
  have hc2 : c ^ 2 = α ^ 2 + β ^ 2 := sq_sqrt (by positivity)
  have hcpos : 0 < c := sqrt_pos.mpr (by positivity)
  have hβc : |β| ≤ c := abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg α))
  have hRatio : |β / c| ≤ 1 := by
    rw [abs_div, abs_of_pos hcpos, div_le_one hcpos]
    exact hβc
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hRatio
  have hPoint : ∀ x : ℝ, √(α ^ 2 - 2 * β * (c * x - β) - (c * x - β) ^ 2) =
      c * √(1 - x ^ 2) := by
    intro x
    rw [show α ^ 2 - 2 * β * (c * x - β) - (c * x - β) ^ 2 = c ^ 2 * (1 - x ^ 2) by
        linear_combination (-1 : ℝ) * hc2,
      sqrt_mul (by positivity), sqrt_sq hcpos.le]
  have hSub := integral_comp_mul_sub (fun s => √(α ^ 2 - 2 * β * s - s ^ 2)) hcpos.ne' β
    (a := β / c) (b := 1)
  have hLower : c * (β / c) - β = 0 := by
    rw [mul_comm, div_mul_cancel₀ β hcpos.ne', sub_self]
  have hLeft : ∫ x in (β / c)..1, √(α ^ 2 - 2 * β * (c * x - β) - (c * x - β) ^ 2) =
      c * ((π / 2 - arcsin (β / c) - β / c * √(1 - (β / c) ^ 2)) / 2) := by
    simp_rw [hPoint]
    rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq_from (β / c) hb₁ hb₂]
  rw [hLeft, hLower, mul_one, smul_eq_mul] at hSub
  have hRoot : √(1 - (β / c) ^ 2) = α / c := by
    rw [show 1 - (β / c) ^ 2 = (α / c) ^ 2 by
        rw [div_pow, div_pow, one_sub_div (pow_ne_zero 2 hcpos.ne'), hc2]
        ring,
      sqrt_sq (div_nonneg hα.le hcpos.le)]
  have hCancel : c * c * (β / c * (α / c)) = α * β := by
    rw [div_mul_div_comm, mul_div_assoc', mul_div_cancel_left₀ _ (mul_ne_zero hcpos.ne' hcpos.ne'),
      mul_comm]
  calc ∫ s in (0 : ℝ)..(c - β), √(α ^ 2 - 2 * β * s - s ^ 2)
      = c * (c⁻¹ * ∫ s in (0 : ℝ)..(c - β), √(α ^ 2 - 2 * β * s - s ^ 2)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
    _ = c * (c * ((π / 2 - arcsin (β / c) - β / c * √(1 - (β / c) ^ 2)) / 2)) := by
        rw [← hSub]
    _ = ((α ^ 2 + β ^ 2) * (π / 2 - arcsin (β / c)) - α * β) / 2 := by
        rw [hRoot, ← hc2]
        linear_combination (-1 / 2 : ℝ) * hCancel

/-- **Angular integral.** For `0 ≤ r < a` the Hertz–Boussinesq integral in polar coordinates
centred at `(r, 0)` is `∫_{−π}^{π} chord(θ) dθ = π² (2a² − r²)/4`. -/
theorem hertz_polar_boussinesq_eq (a r : ℝ) (hr : 0 ≤ r) (hra : r < a) :
    hertzPolarBoussinesq a r = π ^ 2 * (2 * a ^ 2 - r ^ 2) / 4 := by
  have hA : 0 < a ^ 2 - r ^ 2 := by nlinarith
  have hChord : ∀ θ : ℝ, hertzChordIntegral a r θ =
      (π / 4 * (a ^ 2 - r ^ 2) + π / 4 * r ^ 2 * cos θ ^ 2) +
        hertzOddPart (a ^ 2 - r ^ 2) (r * cos θ) := by
    intro θ
    have h := hertz_chord_integral (√(a ^ 2 - r ^ 2)) (r * cos θ) (sqrt_pos.mpr hA)
    rw [sq_sqrt hA.le] at h
    rw [hertzChordIntegral, h, hertzOddPart]
    ring
  have hOddCont := hertzOddPart_continuous (a ^ 2 - r ^ 2) r hA
  have hEvenCont : Continuous fun θ : ℝ =>
      π / 4 * (a ^ 2 - r ^ 2) + π / 4 * r ^ 2 * cos θ ^ 2 := by
    fun_prop
  have hOdd : ∫ θ in (-π)..π, hertzOddPart (a ^ 2 - r ^ 2) (r * cos θ) = 0 := by
    rw [← integral_add_adjacent_intervals (b := 0) (hOddCont.intervalIntegrable _ _)
      (hOddCont.intervalIntegrable _ _)]
    have hShift := integral_comp_sub_right
      (fun θ : ℝ => hertzOddPart (a ^ 2 - r ^ 2) (r * cos θ)) π (a := 0) (b := π)
    rw [zero_sub, sub_self] at hShift
    have hFlip : ∫ θ in (0 : ℝ)..π, hertzOddPart (a ^ 2 - r ^ 2) (r * cos (θ - π)) =
        -∫ θ in (0 : ℝ)..π, hertzOddPart (a ^ 2 - r ^ 2) (r * cos θ) := by
      simp only [cos_sub_pi, mul_neg, hertzOddPart_neg]
      exact integral_neg
    rw [← hShift, hFlip]
    ring
  unfold hertzPolarBoussinesq
  rw [integral_congr fun θ _ => hChord θ,
    integral_add (hEvenCont.intervalIntegrable _ _) (hOddCont.intervalIntegrable _ _), hOdd,
    add_zero, integral_add (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ => π / 4 * r ^ 2 * cos θ ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [sin_neg, sin_pi, neg_zero, mul_zero, smul_eq_mul]
  ring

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
  have ha0 : a ≠ 0 := ha.ne'
  have hClosed : ∀ r, 0 ≤ r → r < a → u r = E⁻¹ * (π * p₀ * (2 * a ^ 2 - r ^ 2) / (4 * a)) := by
    intro r hr hra
    rw [hPolar r hr hra, hertz_polar_boussinesq_eq a r hr hra]
    congr 1
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hCentre := (hClosed 0 le_rfl ha).symm.trans (hCompat 0 le_rfl ha)
  have hHalf := (hClosed (a / 2) (by positivity) (by linarith)).symm.trans
    (hCompat (a / 2) (by positivity) (by linarith))
  have hScaled : E⁻¹ * (π * p₀) / (4 * a) * a ^ 2 = a ^ 2 / (2 * R) := by
    linear_combination 4 * hCentre - 4 * hHalf
  have hSlope : E⁻¹ * (π * p₀) / (4 * a) = 1 / (2 * R) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha0)
    rw [hScaled]
    ring
  refine hertz_contact_of_halfSpace (fun r => E⁻¹ * (π * p₀ * (2 * a ^ 2 - r ^ 2) / (4 * a)))
    hR hE ha (fun r _ _ => rfl) (fun r _ _ => ?_) hLoad
  show E⁻¹ * (π * p₀ * (2 * a ^ 2 - r ^ 2) / (4 * a)) = δ - r ^ 2 / (2 * R)
  linear_combination hCentre - r ^ 2 * hSlope

end Coelestis.Elasticity
