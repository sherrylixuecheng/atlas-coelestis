import Coelestis.Microstructure.CurvatureCoarseningBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# MK-11 · Parabolic growth needs a coefficient that does not vanish

Theory: reduced curvature law `L' = a(t)/L` with `L > 0`.

Result: for `a(t) = 1/(1+t) > 0` the solution is `L(t) = √(1 + 2 log(1+t))`. It is unbounded in
the model, and `L(t)/√t → 0`, so positivity of `a` at every time does not give square-root growth.
The condition `a(t) → A > 0` (or the uniform lower bound in the two-sided estimate) is needed.

Proof idea: differentiate the explicit solution and apply `curvature_coarsening_limit` with
`A = 0`.
Catalogue id: MK-11. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.Microstructure

/-- Explicit solution of `L' = 1/((1+t) L)` with `L(0) = 1`. -/
noncomputable def slowCoarseningLength (t : ℝ) : ℝ := Real.sqrt (1 + 2 * Real.log (1 + t))

/-- The explicit length is positive at nonnegative times. -/
theorem slowCoarseningLength_pos {t : ℝ} (ht : 0 ≤ t) : 0 < slowCoarseningLength t := by
  have hLog : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  exact Real.sqrt_pos.mpr (by linarith)

/-- It solves the reduced curvature law with the positive coefficient `1/(1+t)`. -/
theorem slowCoarseningLength_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt slowCoarseningLength ((1 / (1 + t)) / slowCoarseningLength t) t := by
  have hBase : 1 + t ≠ 0 := by linarith
  have hLog : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have hInner : HasDerivAt (fun s : ℝ => 1 + 2 * Real.log (1 + s)) (2 * (1 / (1 + t))) t :=
    ((((hasDerivAt_id' t).const_add 1).log hBase).const_mul 2).const_add 1
  have hArg : 1 + 2 * Real.log (1 + t) ≠ 0 := by linarith
  have hRoot := hInner.sqrt hArg
  refine hRoot.congr_deriv ?_
  change 2 * (1 / (1 + t)) / (2 * slowCoarseningLength t) = _
  have hL : slowCoarseningLength t ≠ 0 := (slowCoarseningLength_pos ht).ne'
  field_simp

/-- **No square-root growth** although the coefficient is positive at every time. -/
theorem slowCoarseningLength_div_sqrt_tendsto_zero :
    Tendsto (fun t => slowCoarseningLength t / Real.sqrt t) atTop (𝓝 0) := by
  have hCoefficient : Tendsto (fun t : ℝ => 1 / (1 + t)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id) 1
  have h := curvature_coarsening_limit slowCoarseningLength (fun t => 1 / (1 + t)) 0
    (fun t ht => slowCoarseningLength_pos ht) (fun t ht => slowCoarseningLength_hasDerivAt ht)
    hCoefficient
  rwa [mul_zero, Real.sqrt_zero] at h

/-- Consequently no positive constant gives an eventual parabolic lower bound. -/
theorem slowCoarseningLength_no_parabolic_lower_bound :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, c * Real.sqrt t ≤ slowCoarseningLength t := by
  rintro ⟨c, hc, hBound⟩
  have hSmall := slowCoarseningLength_div_sqrt_tendsto_zero.eventually_lt_const hc
  obtain ⟨t, ⟨hLow, hUp⟩, ht⟩ := ((hBound.and hSmall).and (eventually_gt_atTop (0 : ℝ))).exists
  have hRoot : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rw [div_lt_iff₀ hRoot] at hUp
  linarith

end Coelestis.Microstructure
