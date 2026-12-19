import Coelestis.Microstructure.GrooveEnergyDifferentiation

/-! # Zero difference of two identical groove solutions. -/
set_option autoImplicit false
namespace Coelestis.Microstructure

open MeasureTheory Set

example : HasDerivAt (fun _ : ℝ => ∫ x in Ioi (0 : ℝ), (0 : ℝ) ^ 2) 0 1 := by
  simpa using groove_energy_differentiation (fun _ _ => 0) (fun _ _ => 0) 1 1
    (by norm_num) (by simp) (by intros; fun_prop) (by fun_prop)
    (by intros; simpa using hasDerivAt_const _ (0 : ℝ))
    ⟨1 / 2, fun _ => 0, by norm_num, by norm_num, by simp, by simp⟩

end Coelestis.Microstructure
