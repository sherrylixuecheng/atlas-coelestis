import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic

/-!
# AM-07 · Local limit of a causal memory term

For an integrable complex kernel K on positive lags, consider the compressed kernel
λ K(λs), where λ tends to infinity. At fixed t > 0 the convolution on (0,t] with
a bounded continuous amplitude c tends to the kernel mass times c(t). This limit
acts on a fixed amplitude. It does not give convergence of solutions of a family of
Volterra equations or derive K from a continuum of modes. At t = 0 the integral
vanishes for every λ, so a nonzero local term there requires a separate argument.

Rescale the lag, extend by zero outside the causal window and apply dominated
convergence with majorant M ‖K‖. Writer GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology

namespace Coelestis.AMOPhysics

/-- Compression of a causal integrable memory kernel at a fixed positive time. -/
theorem weisskopfWigner_memory_limit (K c : ℝ → ℂ) (t M : ℝ)
    (ht : 0 < t) (hK : IntegrableOn K (Ioi 0)) (hc : Continuous c)
    (hBound : ∀ x, ‖c x‖ ≤ M) :
    Tendsto (fun l : ℝ => ∫ s in Ioc (0 : ℝ) t, l • K (l * s) * c (t - s))
      atTop (𝓝 ((∫ u in Ioi (0 : ℝ), K u) * c t)) := by
  let F (l u : ℝ) := (Iic (l * t)).indicator (fun v => K v * c (t - l⁻¹ * v)) u
  have hlim : Tendsto (fun l => ∫ u in Ioi (0 : ℝ), F l u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), K u * c t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖K u‖ * M)
    · exact Eventually.of_forall fun l =>
        (hK.aestronglyMeasurable.mul (by fun_prop)).indicator measurableSet_Iic
    · refine Eventually.of_forall fun l => ae_of_all _ fun u => ?_
      dsimp [F]
      by_cases hu : u ∈ Iic (l * t)
      · rw [indicator_of_mem hu, norm_mul]
        exact mul_le_mul_of_nonneg_left (hBound _) (norm_nonneg _)
      · rw [indicator_of_notMem hu, norm_zero]
        exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hBound 0))
    · exact hK.norm.mul_const M
    · refine ae_of_all _ fun u => ?_
      have harg : Tendsto (fun l : ℝ => t - l⁻¹ * u) atTop (𝓝 t) := by
        simpa using (tendsto_const_nhds (x := t)).sub
          (tendsto_inv_atTop_zero.mul_const u)
      apply (tendsto_const_nhds.mul ((hc.tendsto t).comp harg)).congr'
      filter_upwards [eventually_ge_atTop (u / t)] with l hl
      exact (indicator_of_mem (show u ∈ Iic (l * t) from (div_le_iff₀ ht).mp hl) (fun v => K v * c (t - l⁻¹ * v))).symm
  rw [integral_mul_const] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  have hSub := integral_comp_mul_left_Ioi' (F l) 0 hl
  rw [mul_zero] at hSub
  rw [← hSub, ← integral_smul]
  trans ∫ s in Ioc (0 : ℝ) t, l • F l (l * s)
  · refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self ?_
    rintro s ⟨hs, hnot⟩
    have hst : t < s := lt_of_not_ge fun h => hnot ⟨hs, h⟩
    rw [show F l (l * s) = 0 from indicator_of_notMem
      (show l * s ∉ Iic (l * t) from not_le.mpr (mul_lt_mul_of_pos_left hst hl)) _,
      smul_zero]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp [F]
  rw [indicator_of_mem (show l * s ∈ Iic (l * t) from mul_le_mul_of_nonneg_left hs.2 hl.le),
    inv_mul_cancel_left₀ hl.ne', mul_assoc]

end Coelestis.AMOPhysics
