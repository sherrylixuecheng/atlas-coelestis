import Coelestis.Elasticity.HertzContactPressureUniqueness

/-!
# EA-22 · Fixed-load comparison check

For a point-supported measure and unit normal compliance, incremental work is the square
of the pressure difference at the support point. Check the comparison for two profiles
that agree on the loaded point and differ elsewhere.
-/

set_option autoImplicit false

open MeasureTheory Filter Coelestis.Elasticity

example :
    (fun x : ℝ => 3 + x) =ᵐ[Measure.dirac 0] (fun _ => (3 : ℝ)) := by
  apply contact_pressure_ae_eq_of_positive_work
    (u₁ := fun x => 3 + x) (u₂ := fun _ => 3)
    (g₁ := fun _ => 0) (g₂ := fun _ => 0) (δ₁ := 3) (δ₂ := 3)
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)
  · simp [integral_dirac]
  · exact integrable_dirac (by simp)
  · simp [ae_dirac_eq]
  · intro h
    rw [ae_dirac_eq] at h
    simp only [Filter.EventuallyEq, eventually_pure] at h
    rw [integral_dirac]
    have hDifference : (3 + 0 : ℝ) - 3 ≠ 0 := sub_ne_zero.mpr h
    rw [← pow_two]
    exact sq_pos_of_ne_zero hDifference
