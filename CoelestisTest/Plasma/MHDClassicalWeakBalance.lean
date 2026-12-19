import Coelestis.Plasma.MHDClassicalWeakBalance

/-! # Constant stress is a classical equilibrium with an admissible zero test. -/
set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory Set

example : (∫ x in Icc (0 : Fin 3 → ℝ) 1,
    ∑ i : Fin 3, ∑ j : Fin 3, (1 : ℝ) *
      fderiv ℝ (fun _ : Fin 3 → ℝ => (0 : ℝ)) x (Pi.single j 1)) = 0 := by
  apply mhd_classical_stress_weak_box 0 1 (by intro i; norm_num)
    (fun _ _ _ => 1) (fun _ _ => 0)
  · intro i j
    exact differentiable_const 1
  · intro i
    exact differentiable_const 0
  · intro x i
    simp
  · intro i j y
    simp
  · simp

end Coelestis.Plasma
