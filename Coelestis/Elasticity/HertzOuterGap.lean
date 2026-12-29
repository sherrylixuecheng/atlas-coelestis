import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic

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
Catalogue id: EA-22. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Surface displacement of the semi-ellipsoidal pressure outside its disk. -/
noncomputable def hertzOuterDisplacement (p₀ E a r : ℝ) : ℝ :=
  p₀ / (2 * a * E) * ((2 * a ^ 2 - r ^ 2) * Real.arcsin (a / r) + a * Real.sqrt (r ^ 2 - a ^ 2))

/-- The trigonometric core of the gap inequality. -/
theorem hertz_gap_angle_pos {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi / 2) :
    0 < t * (Real.sin t ^ 2 - Real.cos t ^ 2) + Real.sin t * Real.cos t := by
  have hCos := Real.cos_pos_of_mem_Ioo
    (show t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], h1⟩)
  have h := Real.lt_tan h0 h1
  rw [Real.tan_eq_sin_div_cos] at h
  have hGrowth := (lt_div_iff₀ hCos).mp h
  have hStrict := mul_pos hCos (sub_pos.mpr hGrowth)
  have hn := mul_nonneg h0.le (sq_nonneg (Real.sin t))
  nlinarith only [hStrict, hn]

/-- `(r² - 2a²) arccos(a/r) + a √(r² - a²)` is positive outside the disk. -/
theorem hertz_gap_core_pos {a r : ℝ} (ha : 0 < a) (har : a < r) :
    0 < (r ^ 2 - 2 * a ^ 2) * Real.arccos (a / r) + a * Real.sqrt (r ^ 2 - a ^ 2) := by
  have hr := ha.trans har
  have hRatio0 : 0 < a / r := div_pos ha hr
  have hRatio1 : a / r < 1 := (div_lt_one hr).mpr har
  let t := Real.arccos (a / r)
  have hT0 : 0 < t := Real.arccos_pos.mpr hRatio1
  have hT1 : t < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hRatio0
  have hCos : Real.cos t = a / r := Real.cos_arccos (by linarith) hRatio1.le
  have hRad : 0 ≤ r ^ 2 - a ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr har.le) (add_nonneg hr.le ha.le)]
  have hSin : Real.sin t = Real.sqrt (r ^ 2 - a ^ 2) / r := by
    have hSinPos : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi hT0.le (by linarith [Real.pi_pos])
    apply (sq_eq_sq₀ hSinPos (div_nonneg (Real.sqrt_nonneg _) hr.le)).mp
    rw [div_pow, Real.sq_sqrt hRad]
    have hIdentity := Real.sin_sq_add_cos_sq t
    rw [hCos, div_pow] at hIdentity
    have hTarget : Real.sin t ^ 2 = 1 - a ^ 2 / r ^ 2 := by linarith
    rw [hTarget]
    field_simp [hr.ne'] <;> ring
  have hAngle := mul_pos (sq_pos_of_pos hr) (hertz_gap_angle_pos hT0 hT1)
  rw [hCos, hSin] at hAngle
  have hEq : r ^ 2 * (t * ((Real.sqrt (r ^ 2 - a ^ 2) / r) ^ 2 - (a / r) ^ 2) +
      Real.sqrt (r ^ 2 - a ^ 2) / r * (a / r)) =
      (r ^ 2 - 2 * a ^ 2) * t + a * Real.sqrt (r ^ 2 - a ^ 2) := by
    rw [div_pow, Real.sq_sqrt hRad]
    field_simp [hr.ne'] <;> ring
  exact hEq ▸ hAngle

/-- Explicit outside gap at the Hertz pressure and approach. -/
theorem hertz_outer_gap_eq {R E a r : ℝ} (hR : 0 < R) (hE : 0 < E) (ha : 0 < a) :
    hertzOuterDisplacement (2 * a * E / (Real.pi * R)) E a r - (a ^ 2 / R - r ^ 2 / (2 * R)) =
      ((r ^ 2 - 2 * a ^ 2) * Real.arccos (a / r) + a * Real.sqrt (r ^ 2 - a ^ 2)) /
        (Real.pi * R) := by
  unfold hertzOuterDisplacement Real.arccos
  field_simp [hR.ne', hE.ne', ha.ne', Real.pi_ne_zero] <;> ring

/-- **Outside gap inequality.** The bodies do not interpenetrate outside the contact disk. -/
theorem hertz_no_contact_outside {R E a r : ℝ} (hR : 0 < R) (hE : 0 < E) (ha : 0 < a)
    (har : a < r) :
    a ^ 2 / R - r ^ 2 / (2 * R) <
      hertzOuterDisplacement (2 * a * E / (Real.pi * R)) E a r := by
  apply sub_pos.mp
  rw [hertz_outer_gap_eq hR hE ha]
  exact div_pos (hertz_gap_core_pos ha har) (mul_pos Real.pi_pos hR)

end Coelestis.Elasticity
