import Coelestis.Analytical.PropagationIntegrability

/-! Tests for AN-04: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Analytical

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The positive theorem covers a standard Gaussian input, which is not bounded, with the
response `f x = 3 x`. -/
example : Tendsto (fun ε : ℝ => Var[fun ω : ℝ => 3 * (0 + ε * (ω - 0)); gaussianReal 0 1] / ε ^ 2)
    (𝓝[≠] 0)
    (𝓝 (∑ i : Fin 1, ∑ j : Fin 1,
      ((3 : ℝ) • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)) (Pi.single i 1) *
        ((3 : ℝ) • (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)) (Pi.single j 1) *
          cov[fun ω : ℝ => ω, fun ω : ℝ => ω; gaussianReal 0 1])) := by
  refine tendsto_variance_smallNoise_of_linear_growth (X := fun (_ : Fin 1) (ω : ℝ) => ω)
    (m := fun _ => 0) (K := 3) (by norm_num) (fun _ => ?_) (f := fun x => 3 * x 0) (by fun_prop)
    (((ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).hasFDerivAt).const_mul 3) (fun x => ?_)
  · exact memLp_id_gaussianReal' 2 (by simp)
  · have h := norm_le_pi_norm (x - fun _ => (0 : ℝ)) 0
    rw [Real.norm_eq_abs] at h
    simp only [Pi.sub_apply, sub_zero, mul_zero, abs_mul] at h ⊢
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith

/-- Mathlib's variance of the quartic-exponential response at noise level one is zero although
the response is not constant. -/
example : Var[fun x : ℝ => quarticResponse (1 * x); gaussianReal 0 1] = 0 ∧
    quarticResponse 0 ≠ quarticResponse 1 := by
  refine ⟨quarticResponse_variance_zero one_ne_zero, ?_⟩
  have h : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  norm_num [quarticResponse]
  linarith

end Coelestis.Analytical
