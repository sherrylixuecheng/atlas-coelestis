import Coelestis.Plasma.MHDVirialExhaustion

set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory Filter

example : ∀ᵐ _x : ℝ ∂(Measure.dirac 0), (0 : ℝ) = 0 ∧ ∀ _i : Fin 3, (0 : ℝ) = 0 := by
  refine mhd_no_confinement_of_cutoff_tests (Measure.dirac (0 : ℝ)) 1
    (fun _ => 0) (fun _ _ => 0) one_pos (by exact ae_of_all _ (fun _ => le_rfl))
    (fun _ _ i j => if i = j then 1 else 0) ?_ (fun _ => 0) ?_ ?_ ?_ ?_ ?_
  · exact ae_of_all _ fun _ => Eventually.of_forall fun _ _ _ => rfl
  all_goals simp [mhdStress, aestronglyMeasurable_const]

end Coelestis.Plasma
