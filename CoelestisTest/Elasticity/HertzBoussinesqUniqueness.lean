import Coelestis.Elasticity.HertzBoussinesqUniqueness

/-!
# EA-22 · Unit contact radius and pressure selection

At load 4, radius 1 and modulus 3, any admissible pressure carrying that load has approach 1
and peak pressure 6/π. The declared Hertz candidate satisfies these values and the unilateral
conditions on the complete plane.
-/

set_option autoImplicit false

open Real MeasureTheory Coelestis.Elasticity ContinuumMechanics.Contact

private theorem selected_unit_radius : contactRadius 4 1 3 = 1 := by
  unfold contactRadius
  norm_num

example (p : ℂ → ℝ) (δ M : ℝ) (hp : Continuous p) (hInt : Integrable p)
    (hM : 0 ≤ M) (hBounds : ∀ x, 0 ≤ p x ∧ p x ≤ M) (hLoad : (∫ x : ℂ, p x) = 4)
    (hContact : ∀ x : ℂ, let g := hertzBoussinesqResponse 3 p x - (δ - ‖x‖ ^ 2 / (2 * 1))
      0 ≤ g ∧ p x * g = 0) :
    δ = 1 ∧ p 0 = 6 / π := by
  obtain ⟨hPressure, hApproach⟩ :=
    hertz_pressure_and_approach_unique (F := 4) (R := 1) (E := 3)
      (by norm_num) (by norm_num) (by norm_num) hp hInt hM hBounds hLoad hContact
  constructor
  · norm_num [approach, selected_unit_radius] at hApproach
    exact hApproach
  · rw [hPressure]
    simp only [hertzPressure, maxPressure, selected_unit_radius, Complex.zero_re,
      Complex.zero_im, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, zero_div, sub_zero,
      sqrt_one, mul_one, one_pow]
    field_simp [pi_ne_zero] <;> ring

example :
    (∫ x : ℂ, hertzPressure (maxPressure 4 1 3) (contactRadius 4 1 3) (x.re, x.im)) = 4 ∧
      ∀ x : ℂ, 0 ≤ hertzParabolicGap 4 1 3 x ∧
        hertzPressure (maxPressure 4 1 3) (contactRadius 4 1 3) (x.re, x.im) *
          hertzParabolicGap 4 1 3 x = 0 := by
  have h := hertz_parabolic_unilateral_solution (F := 4) (R := 1) (E := 3)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, fun x => ⟨(h.2 x).2.1, (h.2 x).2.2.1⟩⟩
