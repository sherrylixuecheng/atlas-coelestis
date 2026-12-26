import Coelestis.Elasticity.HertzBoussinesqChord

/-!
# Tests for EA-42 · the Hertz–Boussinesq potential integral in polar coordinates

* Known answers: from `b = −1` the partial integral recovers Mathlib's `∫_{−1}^{1} √(1 − x²) = π/2`;
  the chord integral at `α = 1`, `β = 0` is the quarter disk `π/4`; at the centre of the unit disk
  the polar Boussinesq integral is `π²/2`.
* Non-vacuity: for `F = R = E* = 1`, the Hertz radius, maximum pressure and approach, with the
  displacement written as the polar integral, satisfy every hypothesis of
  `hertz_contact_of_polar_halfSpace`.
-/

set_option autoImplicit false

open Real ContinuumMechanics.Contact

namespace CoelestisTest.Elasticity.HertzBoussinesqChord

open Coelestis.Elasticity

/-- Known answer: the full half-disk area `π/2`. -/
example : ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) = π / 2 := by
  rw [integral_sqrt_one_sub_sq_from (-1) le_rfl (by norm_num), arcsin_neg_one]
  have hZero : √(1 - (-1 : ℝ) ^ 2) = 0 := by norm_num
  rw [hZero]
  ring

/-- Known answer: the quarter disk, `∫₀¹ √(1 − s²) ds = π/4`. -/
example : ∫ s in (0 : ℝ)..1, √(1 - s ^ 2) = π / 4 := by
  have h := hertz_chord_integral 1 0 one_pos
  norm_num at h
  linarith

/-- Known answer: at the centre of the unit disk the polar integral is `π²/2`. -/
example : hertzPolarBoussinesq 1 0 = π ^ 2 / 2 := by
  rw [hertz_polar_boussinesq_eq 1 0 le_rfl one_pos]
  ring

lemma witness_compat (r : ℝ) (hr : 0 ≤ r) (hra : r < contactRadius 1 1 1) :
    (1 : ℝ)⁻¹ * (maxPressure 1 1 1 / (π * contactRadius 1 1 1) *
      hertzPolarBoussinesq (contactRadius 1 1 1) r) = approach 1 1 1 - r ^ 2 / (2 * 1) := by
  have ha : 0 < contactRadius 1 1 1 := contactRadius_pos one_pos one_pos one_pos
  rw [hertz_polar_boussinesq_eq _ r hr hra,
    ← (hertz_halfSpace_compatible one_pos one_pos one_pos).1 r]
  congr 1
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Non-vacuity of every hypothesis of the polar-integral Hertz theorem. -/
example : contactRadius 1 1 1 = contactRadius 1 1 1 ∧ maxPressure 1 1 1 = maxPressure 1 1 1 ∧
    approach 1 1 1 = approach 1 1 1 :=
  hertz_contact_of_polar_halfSpace (F := 1) (R := 1) (E := 1)
    (fun r => (1 : ℝ)⁻¹ * (maxPressure 1 1 1 / (π * contactRadius 1 1 1) *
      hertzPolarBoussinesq (contactRadius 1 1 1) r))
    one_pos one_pos (contactRadius_pos one_pos one_pos one_pos) (fun _ _ _ => rfl)
    witness_compat (hertz_halfSpace_compatible one_pos one_pos one_pos).2

end CoelestisTest.Elasticity.HertzBoussinesqChord
