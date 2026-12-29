import Coelestis.Elasticity.HertzBoussinesqExterior

/-!
# EA-22 · Exterior Hertz potential checks

At radius twice the contact radius the angular aperture is π/6. Check the resulting
formula at unit disk radius and pressure, and exercise strict nonpenetration for a positive
effective radius and modulus.
-/

set_option autoImplicit false

open Real Coelestis.Elasticity

example : hertzRadialPotential 1 1 2 = π / 2 * (√3 - π / 3) := by
  rw [hertz_radialPotential_eq_exterior 1 (a := 1) (r := 2) (by norm_num) (by norm_num)]
  have hAngle : arcsin ((1 : ℝ) / 2) = π / 6 := by
    rw [← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  rw [hAngle]
  norm_num <;> ring

example :
    (1 : ℝ) ^ 2 / 2 - (2 : ℝ) ^ 2 / (2 * 2) <
      (3 : ℝ)⁻¹ / π * hertzRadialPotential (2 * 1 * 3 / (π * 2)) 1 2 :=
  hertz_boussinesq_no_contact_outside (R := 2) (E := 3) (a := 1) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

open Real in
example : (∫ x in (-1 : ℝ)..1, √(1 - x ^ 2)) = π / 2 := by
  simpa using hertz_full_semicircle 1 zero_lt_one
