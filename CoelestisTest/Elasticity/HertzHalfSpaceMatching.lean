import Coelestis.Elasticity.HertzHalfSpaceMatching

/-!
# Tests for EA-42 · Hertz sphere contact from half-space displacement matching

1. **Definition, known answer**: for `F = 4`, `R = 1`, `E* = 3` the imported Hertz contact
   radius is `(3·4·1/(4·3))^{1/3} = 1`.
2. **Definition, known answer**: two spheres of radius `2` have effective radius `1`.
3. **The hypotheses can hold together**: for `F = 4`, `R = 1`, `E* = 3`, `a = 1`,
   `p₀ = 6/π`, `δ = 1` and `u(r) = 1 - r²/2`, the Boussinesq form, the compatibility condition
   and the load balance all hold; the main theorem then returns the Hertz values.
4. **The hypotheses can hold together (general)**: for `F = R = E* = 1` the Hertz values
   satisfy compatibility and load balance (`hertz_halfSpace_compatible`).
-/

namespace Coelestis.Elasticity.HertzHalfSpaceMatchingTest

open Coelestis.Elasticity Real MeasureTheory ContinuumMechanics.Contact
  ContinuumMechanics.Torsion

private theorem contactRadius_four_one_three : contactRadius 4 1 3 = 1 := by
  rw [contactRadius]
  norm_num

private theorem effRadius_two_two : effRadius 2 2 = 1 := by
  rw [effRadius]
  norm_num

private theorem witness_hypotheses :
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        (1 - r ^ 2 / 2) = (3 : ℝ)⁻¹ * (π * (6 / π) * (2 * 1 ^ 2 - r ^ 2) / (4 * 1))) ∧
      (∀ r : ℝ, 0 ≤ r → r ≤ 1 → (1 - r ^ 2 / 2) = (1 : ℝ) - r ^ 2 / (2 * 1)) ∧
      ∫ q in disk 1, hertzPressure (6 / π) 1 q = 4 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  refine ⟨fun r _ _ => ?_, fun r _ _ => ?_, ?_⟩
  · field_simp <;> ring
  · ring
  · rw [integral_disk_hertz _ one_pos]
    field_simp <;> ring

private theorem witness_conclusion :
    (1 : ℝ) = contactRadius 4 1 3 ∧ 6 / π = maxPressure 4 1 3 ∧ (1 : ℝ) = approach 4 1 3 :=
  hertz_contact_of_halfSpace (F := 4) (R := 1) (E := 3) (a := 1) (p₀ := 6 / π) (δ := 1)
    (fun r => 1 - r ^ 2 / 2) one_pos (by norm_num) one_pos
    witness_hypotheses.1 witness_hypotheses.2.1 witness_hypotheses.2.2

private theorem unit_case_compatible :
    (∀ r : ℝ, (1 : ℝ)⁻¹ * (π * maxPressure 1 1 1 * (2 * contactRadius 1 1 1 ^ 2 - r ^ 2) /
        (4 * contactRadius 1 1 1)) = approach 1 1 1 - r ^ 2 / (2 * 1)) ∧
      ∫ q in disk (contactRadius 1 1 1),
        hertzPressure (maxPressure 1 1 1) (contactRadius 1 1 1) q = 1 :=
  hertz_halfSpace_compatible one_pos one_pos one_pos

end Coelestis.Elasticity.HertzHalfSpaceMatchingTest
