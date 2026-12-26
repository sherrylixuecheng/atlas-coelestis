import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# EA-22 · Positive gap outside the Hertz contact disk

Theory: a rigid-equivalent sphere of radius `R` pressed on a half-space of effective modulus `E`
with contact radius `a`. Outside the disk (`r > a`) the surface displacement of the pressure
`p₀ √(1 - r²/a²)` is
`u(r) = p₀/(2 a E) ((2a² - r²) arcsin(a/r) + a √(r² - a²))`.
This closed form is a definition here; its derivation from the Boussinesq integral is given on
paper in the handoff note and is not part of this file.

Result: for the Hertz values `p₀ = 2 a E/(π R)` and `δ = a²/R`, the displaced surface stays clear
of the sphere, `δ - r²/(2R) < u(r)` for every `r > a`, with an explicit gap.

Proof idea: put `t = arccos(a/r) ∈ (0, π/2)`. The gap is
`r²/(πR) (t (sin² t - cos² t) + sin t cos t)`
and `sin t > t cos t` because `t < tan t`.
Catalogue id: EA-22. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Surface displacement of the semi-ellipsoidal pressure outside its disk. -/
noncomputable def hertzOuterDisplacement (p₀ E a r : ℝ) : ℝ :=
  p₀ / (2 * a * E) * ((2 * a ^ 2 - r ^ 2) * Real.arcsin (a / r) + a * Real.sqrt (r ^ 2 - a ^ 2))

/-- The trigonometric core of the gap inequality. -/
theorem hertz_gap_angle_pos {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi / 2) :
    0 < t * (Real.sin t ^ 2 - Real.cos t ^ 2) + Real.sin t * Real.cos t := by
  have hCos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hSin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hTan := Real.lt_tan h0 h1
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hCos] at hTan
  have hA : t * Real.cos t * Real.cos t < Real.sin t * Real.cos t :=
    mul_lt_mul_of_pos_right hTan hCos
  have hB : 0 < t * Real.sin t ^ 2 := by positivity
  nlinarith

/-- `(r² - 2a²) arccos(a/r) + a √(r² - a²)` is positive outside the disk. -/
theorem hertz_gap_core_pos {a r : ℝ} (ha : 0 < a) (har : a < r) :
    0 < (r ^ 2 - 2 * a ^ 2) * Real.arccos (a / r) + a * Real.sqrt (r ^ 2 - a ^ 2) := by
  have hr : 0 < r := ha.trans har
  have hrNe : r ≠ 0 := hr.ne'
  have hRatioPos : 0 < a / r := div_pos ha hr
  have hRatioLt : a / r < 1 := (div_lt_one hr).mpr har
  have hAngle := hertz_gap_angle_pos (Real.arccos_pos.mpr hRatioLt)
    (Real.arccos_lt_pi_div_two.mpr hRatioPos)
  have hCos : Real.cos (Real.arccos (a / r)) = a / r :=
    Real.cos_arccos (by linarith) hRatioLt.le
  have hRoot : Real.sqrt (r ^ 2 - a ^ 2) = r * Real.sin (Real.arccos (a / r)) := by
    rw [Real.sin_arccos, show r ^ 2 - a ^ 2 = r ^ 2 * (1 - (a / r) ^ 2) by field_simp <;> ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hTrig := Real.sin_sq_add_cos_sq (Real.arccos (a / r))
  have hEq : (r ^ 2 - 2 * a ^ 2) * Real.arccos (a / r) + a * Real.sqrt (r ^ 2 - a ^ 2) =
      r ^ 2 * (Real.arccos (a / r) *
        (Real.sin (Real.arccos (a / r)) ^ 2 - Real.cos (Real.arccos (a / r)) ^ 2) +
          Real.sin (Real.arccos (a / r)) * Real.cos (Real.arccos (a / r))) := by
    have hSinSq : Real.sin (Real.arccos (a / r)) ^ 2 =
        1 - Real.cos (Real.arccos (a / r)) ^ 2 := by linarith
    rw [hRoot, hSinSq, hCos]
    field_simp <;> ring
  rw [hEq]
  exact mul_pos (pow_pos hr 2) hAngle

/-- Explicit outside gap at the Hertz pressure and approach. -/
theorem hertz_outer_gap_eq {R E a r : ℝ} (hR : 0 < R) (hE : 0 < E) (ha : 0 < a) :
    hertzOuterDisplacement (2 * a * E / (Real.pi * R)) E a r - (a ^ 2 / R - r ^ 2 / (2 * R)) =
      ((r ^ 2 - 2 * a ^ 2) * Real.arccos (a / r) + a * Real.sqrt (r ^ 2 - a ^ 2)) /
        (Real.pi * R) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold hertzOuterDisplacement
  rw [Real.arcsin_eq_pi_div_two_sub_arccos]
  field_simp <;> ring

/-- **Outside gap inequality.** The bodies do not interpenetrate outside the contact disk. -/
theorem hertz_no_contact_outside {R E a r : ℝ} (hR : 0 < R) (hE : 0 < E) (ha : 0 < a)
    (har : a < r) :
    a ^ 2 / R - r ^ 2 / (2 * R) <
      hertzOuterDisplacement (2 * a * E / (Real.pi * R)) E a r := by
  have hGap := hertz_outer_gap_eq (r := r) hR hE ha
  have hPos := div_pos (hertz_gap_core_pos ha har) (mul_pos Real.pi_pos hR)
  linarith

end Coelestis.Elasticity
