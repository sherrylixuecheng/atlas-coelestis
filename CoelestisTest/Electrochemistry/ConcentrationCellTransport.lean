import Coelestis.Electrochemistry.ConcentrationCellTransport

open Coelestis.Electrochemistry

open MeasureTheory

-- With only anion conduction and unit RT/F, both voltage contributions equal one.
example :
    (1 : ℝ) = ∫ u in (0 : ℝ)..1, (1 : ℝ) / (0 + 1) := by
  have h := transference_emf_of_zero_current 1 0 1 (fun _ => 0) (fun _ => 1) id
    (fun _ => 1) (by intros; norm_num) (fun u _ => hasDerivAt_id u)
    (by intros; norm_num) (by simp)
  simp only [id_eq, sub_zero, mul_one, one_add_one_eq_two] at h
  linarith

/-- Mixed conduction, `κ₊ = 1`, `κ₋ = 3` (anion transference number `3/4`), unit `RT/F`:
zero current forces `φ′ = 1/2`, and the theorem gives the terminal voltage
`(φ 1 - φ 0) + 1 = 3/2 = 2 · ∫₀¹ 3/4`. -/
example :
    ((1 : ℝ) / 2 - 0 / 2) + 1 * (1 - 0) = 2 * 1 * ∫ u in (0 : ℝ)..1, (3 : ℝ) / (1 + 3) ∧
      2 * 1 * ∫ u in (0 : ℝ)..1, (3 : ℝ) / (1 + 3) = 3 / 2 := by
  refine ⟨transference_emf_of_zero_current 1 0 1 (fun _ => 1) (fun _ => 3) (fun u => u / 2)
    (fun _ => 1 / 2) (by intros; norm_num) (fun u _ => (hasDerivAt_id' u).div_const 2)
    (by intros; norm_num) intervalIntegrable_const, ?_⟩
  simp
  norm_num
