import Coelestis.DefectsDiffusion.FisherSeparatedUniqueness

set_option autoImplicit false
namespace CoelestisTest.DefectsDiffusion
open Coelestis.DefectsDiffusion Filter
open scoped Topology

-- Unit temporal rate and diffusivities with leakage multiplier 3 give
-- inverse penetration lengths 1 and 2 and wall derivative −1 in the grain.
example :
    ∃ V dV W dW : ℝ → ℝ, V 0 = 1 ∧ W 0 = 1 ∧
      Tendsto V atTop (𝓝 0) ∧ Tendsto W atTop (𝓝 0) ∧
      (∀ x, HasDerivAt V (dV x) x) ∧
      (∀ x, HasDerivAt dV (V x) x) ∧
      (∀ z, HasDerivAt W (dW z) z) ∧
      (∀ z, HasDerivAt dW ((1 - 3 * dV 0) * W z) z) ∧ dV 0 = -1 := by
  let V := fun x : ℝ => Real.exp (-x)
  let dV := fun x => -V x
  let W := fun z : ℝ => Real.exp (-2 * z)
  let dW := fun z => -2 * W z
  have hV0 : V 0 = 1 := by simp [V]
  have hW0 : W 0 = 1 := by simp [W]
  have hVDecay : Tendsto V atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have hWDecay : Tendsto W atTop (𝓝 0) := by
    simpa only [W, Function.comp_def, neg_mul, id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (show 0 < (2 : ℝ) by norm_num))
  have hV (x : ℝ) : HasDerivAt V (dV x) x := by
    simpa [V, dV] using ((hasDerivAt_id' x).neg.exp)
  have hdV (x : ℝ) : HasDerivAt dV (V x) x := by
    have hNeg : HasDerivAt (fun y => -V y) (-dV x) x := (hV x).neg
    simpa only [dV, neg_neg] using hNeg
  have hW (z : ℝ) : HasDerivAt W (dW z) z := by
    simpa [W, dW, mul_comm] using (((hasDerivAt_id' z).const_mul (-2)).exp)
  have hdW (z : ℝ) : HasDerivAt dW ((1 - 3 * dV 0) * W z) z := by
    convert (hW z).const_mul (-2) using 1 <;>
      norm_num [dW, dV, hV0] <;> ring
  have h := fisher_separated_mode_unique 1 1 1 3 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    V dV W dW hV0 hW0 hVDecay hWDecay hV (by simpa using hdV)
    hW (by simpa using hdW)
  refine ⟨V, dV, W, dW, hV0, hW0, hVDecay, hWDecay, hV, hdV, hW, hdW, ?_⟩
  simpa using h.2.1

-- With amplitude 2, the separated inlet at zero depth is 2 exp(t).
example (t : ℝ) : 2 * fisherTemporalMode 1 1 2 t 0 0 = 2 * Real.exp t := by
  have h := fisher_separated_mode_coupled_solution 1 1 1 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t 0 0
  have hLength : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [div_one, Real.sqrt_one, mul_one, one_mul,
    show (1 : ℝ) + 3 = 4 by norm_num, hLength] using h.2.1

end CoelestisTest.DefectsDiffusion
