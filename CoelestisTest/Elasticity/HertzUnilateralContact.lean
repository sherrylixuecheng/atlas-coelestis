import Coelestis.Elasticity.HertzUnilateralContact

/-!
# EA-22 · Checks for unilateral Hertz contact

For a unit Hertz radius, the gap vanishes at the nonreal field point `I` on the rim.
At `2 I`, the gap is strictly positive.
-/

set_option autoImplicit false

open Real Coelestis.Elasticity ContinuumMechanics.Contact

private theorem unit_contact_radius : contactRadius 4 1 3 = 1 := by
  unfold contactRadius
  norm_num

example : hertzParabolicGap 4 1 3 Complex.I = 0 := by
  have h := hertz_parabolic_unilateral_solution (F := 4) (R := 1) (E := 3)
    (by norm_num) (by norm_num) (by norm_num)
  exact (h.2 Complex.I).2.2.2.mpr (by rw [unit_contact_radius, Complex.norm_I])

example : 0 < hertzParabolicGap 4 1 3 (2 * Complex.I) := by
  have h := hertz_parabolic_unilateral_solution (F := 4) (R := 1) (E := 3)
    (by norm_num) (by norm_num) (by norm_num)
  have hNorm : ‖(2 : ℂ) * Complex.I‖ = 2 := by
    rw [norm_mul, Complex.norm_I, mul_one] <;> norm_num
  have hOutside : ¬ ‖(2 : ℂ) * Complex.I‖ ≤ contactRadius 4 1 3 := by
    rw [unit_contact_radius, hNorm]
    norm_num
  exact lt_of_le_of_ne (h.2 _).2.1 (Ne.symm (fun hz => hOutside ((h.2 _).2.2.2.mp hz)))
