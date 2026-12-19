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
