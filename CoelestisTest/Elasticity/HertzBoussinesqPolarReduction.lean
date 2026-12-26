import Coelestis.Elasticity.HertzBoussinesqPolarReduction

/-!
# Tests for EA-42 · the Boussinesq disk integral of the Hertz pressure

* Known answers: at the centre of the unit disk with `p₀ = 1` the Boussinesq integral is
  `π²/2`; at `r = 1/2` it is `7π²/16`.
* Non-vacuity: for `F = R = E* = 1` the Hertz radius, maximum pressure and approach, with the
  displacement defined as the Boussinesq integral, satisfy every hypothesis of
  `hertz_contact_of_boussinesq_integral`.
-/

set_option autoImplicit false

open Real ContinuumMechanics.Contact ContinuumMechanics.Torsion

namespace CoelestisTest.Elasticity.HertzBoussinesqPolarReduction

open Coelestis.Elasticity

/-- Known answer: `∫∫_{|q| ≤ 1} √(1 − |q|²)/|q| dq = π²/2` (centre of the unit disk). -/
example : ∫ q in disk 1, hertzPressure 1 1 q / √((q.1 - 0) ^ 2 + q.2 ^ 2) = π ^ 2 / 2 := by
  rw [hertz_boussinesq_integral_eq 1 1 0 one_pos le_rfl one_pos]
  ring

/-- Known answer: at the field point `(1/2, 0)` of the unit disk the integral is `7π²/16`. -/
example : ∫ q in disk 1, hertzPressure 1 1 q / √((q.1 - 1 / 2) ^ 2 + q.2 ^ 2) =
    7 * π ^ 2 / 16 := by
  rw [hertz_boussinesq_integral_eq 1 1 (1 / 2) one_pos (by norm_num) (by norm_num)]
  ring

/-- The Hertz values make the Boussinesq displacement match the parabolic gap inside the disk. -/
lemma witness_compat (r : ℝ) (hr : 0 ≤ r) (hra : r < contactRadius 1 1 1) :
    (1 : ℝ)⁻¹ / π * ∫ q in disk (contactRadius 1 1 1),
        hertzPressure (maxPressure 1 1 1) (contactRadius 1 1 1) q / √((q.1 - r) ^ 2 + q.2 ^ 2) =
      approach 1 1 1 - r ^ 2 / (2 * 1) := by
  have ha : 0 < contactRadius 1 1 1 := contactRadius_pos one_pos one_pos one_pos
  rw [hertz_boussinesq_integral_eq _ _ r ha hr hra,
    ← (hertz_halfSpace_compatible one_pos one_pos one_pos).1 r]
  field_simp

/-- Non-vacuity of every hypothesis of the Boussinesq-integral Hertz theorem. -/
example : contactRadius 1 1 1 = contactRadius 1 1 1 ∧ maxPressure 1 1 1 = maxPressure 1 1 1 ∧
    approach 1 1 1 = approach 1 1 1 :=
  hertz_contact_of_boussinesq_integral (F := 1) (R := 1) (E := 1)
    (fun r => (1 : ℝ)⁻¹ / π * ∫ q in disk (contactRadius 1 1 1),
      hertzPressure (maxPressure 1 1 1) (contactRadius 1 1 1) q / √((q.1 - r) ^ 2 + q.2 ^ 2))
    one_pos one_pos (contactRadius_pos one_pos one_pos one_pos) (fun _ _ _ => rfl)
    witness_compat (hertz_halfSpace_compatible one_pos one_pos one_pos).2

end CoelestisTest.Elasticity.HertzBoussinesqPolarReduction
