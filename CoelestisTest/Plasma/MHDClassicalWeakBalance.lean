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

/-! PL-65: a non-constant divergence-free stress `T i j x = x (j + 1)` (each row depends only on
coordinates it is not differentiated in) tested against the bubble
`x₀(1 - x₀) x₁(1 - x₁) x₂(1 - x₂)`, which vanishes on every face of the unit box. -/

private def bubble (x : Fin 3 → ℝ) : ℝ :=
  x 0 * (1 - x 0) * (x 1 * (1 - x 1)) * (x 2 * (1 - x 2))

private lemma bubble_contDiff : ContDiff ℝ 1 bubble := by
  unfold bubble
  fun_prop

example : (∫ x in Icc (0 : Fin 3 → ℝ) 1,
    ∑ i : Fin 3, ∑ j : Fin 3, x (j + 1) * fderiv ℝ bubble x (Pi.single j 1)) = 0 := by
  apply mhd_classical_stress_weak_box 0 1 (by intro i; norm_num)
    (fun _ j x => x (j + 1)) (fun _ => bubble)
  · intro i j
    fun_prop
  · intro i
    exact bubble_contDiff.differentiable one_ne_zero
  · intro x i
    beta_reduce
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(hasFDerivAt_apply (j + 1) x).fderiv]
    fin_cases j <;> simp [Pi.single_apply]
  · intro i j y
    fin_cases j <;> simp [bubble]
  · refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
    have hc : Continuous fun x => fderiv ℝ bubble x :=
      bubble_contDiff.continuous_fderiv one_ne_zero
    fun_prop

end Coelestis.Plasma
