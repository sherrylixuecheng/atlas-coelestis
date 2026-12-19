import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Extending continuous differentiability to a convex closure -/

open Set Filter
open scoped ContDiff Topology

namespace Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous function with a continuously extending derivative on an open convex set
is continuously differentiable on its closure, when that closure has unique derivatives. -/
theorem contDiffOn_one_closure_of_continuous_derivative
    (f : E → F) (J : E → E →L[ℝ] F) {s : Set E}
    (hsopen : IsOpen s) (hsconv : Convex ℝ s)
    (hud : UniqueDiffOn ℝ (closure s))
    (hf : ContinuousOn f (closure s))
    (hJ : ContinuousOn J (closure s))
    (hderiv : ∀ x ∈ s, HasFDerivAt f (J x) x) :
    ContDiffOn ℝ 1 f (closure s) := by
  have hfd : ∀ x ∈ closure s, HasFDerivWithinAt f (J x) (closure s) x := by
    intro x hx
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt)
      hsconv hsopen
    · intro y hy
      exact (hf y hy).mono subset_closure
    · have hlim := (hJ x hx).mono subset_closure
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hderiv y hy).fderiv.symm
  have hdiff : DifferentiableOn ℝ f (closure s) :=
    fun x hx => (hfd x hx).differentiableWithinAt
  have hc : ContinuousOn (fun x => fderivWithin ℝ f (closure s) x) (closure s) :=
    hJ.congr (fun x hx => (hfd x hx).fderivWithin (hud x hx))
  have hc0 : ContDiffOn ℝ 0 (fun x => fderivWithin ℝ f (closure s) x) (closure s) :=
    contDiffOn_zero.mpr hc
  simpa using contDiffOn_succ_of_fderivWithin (n := (0 : ℕ∞)) hdiff (by simp) hc0

end Analysis
