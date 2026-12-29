import Coelestis.Astrophysics.BGVTimelikeNormalization

/-!
# AC-12 · Tests of the timelike chart normalization bound

In two-dimensional Minkowski space a straight worldline with velocity `(5/4, 3/4)` and a
stationary observer with velocity `(1, 0)` meet the full hypotheses. The Lorentz factor is
`5/4` and the coordinate expansion vanishes.
-/

set_option autoImplicit false

namespace CoelestisTest.Astrophysics

open Coelestis.Astrophysics

private abbrev Chart := ℝ × ℝ

private noncomputable def flatMetric : Chart →L[ℝ] Chart →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)

private noncomputable def observerVelocity : Chart := (1, 0)
private noncomputable def boostedVelocity : Chart := (5 / 4, 3 / 4)
private noncomputable def curve (τ : ℝ) : Chart := τ • boostedVelocity

private theorem flatMetric_apply (a b : Chart) : flatMetric a b = a.2 * b.2 - a.1 * b.1 := by
  simp [flatMetric, ContinuousLinearMap.bilinearComp_apply]

/-- Independent check of the Lorentz factor that enters the chart expansion. -/
example : -flatMetric observerVelocity boostedVelocity = 5 / 4 := by
  norm_num [flatMetric_apply, observerVelocity, boostedVelocity]

/-- A constant covector and vanishing connection give zero expansion. -/
private theorem flatExpansion_zero (τ : ℝ) :
    bgvTimelikeChartExpansion (fun _ => flatMetric observerVelocity) (fun _ => 0)
      (fun _ => 0) curve (fun _ => boostedVelocity) τ = 0 := by
  simp [bgvTimelikeChartExpansion]

/-- The bound applies to a concrete future unit-speed worldline and a distinct observer velocity. -/
example :
    ¬ ∃ H₀ > 0, ∀ T, ∃ τi ≤ T, τi < 0 ∧ H₀ * (0 - τi) ≤
      ∫ τ in τi..0, bgvTimelikeChartExpansion (fun _ => flatMetric observerVelocity)
        (fun _ => 0) (fun _ => 0) curve (fun _ => boostedVelocity) τ := by
  refine bgv_timelike_incomplete_avg_of_metric_normalization
    (fun _ => flatMetric) (fun _ => observerVelocity) (fun _ => 0) (fun _ => 0)
    curve (fun _ => boostedVelocity) 0 (fun _ => LinearEquiv.refl ℝ Chart)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro τ
    change HasDerivAt (fun t : ℝ => t • boostedVelocity) boostedVelocity τ
    simpa using (hasDerivAt_id τ).smul_const boostedVelocity
  · intro τ
    simpa using (hasDerivAt_const τ boostedVelocity)
  · intro τ
    exact hasFDerivAt_const (flatMetric observerVelocity) (curve τ)
  · intro _ _ a b
    simp [flatMetric_apply, RCLike.inner_apply, sub_eq_add_neg, add_comm, mul_comm]
  · intro _ _
    norm_num [flatMetric_apply, observerVelocity]
  · intro _ _
    norm_num [flatMetric_apply, boostedVelocity]
  · intro _ _
    norm_num [observerVelocity]
  · intro _ _
    norm_num [boostedVelocity]
  · intro _ _ h
    have hTime := congrArg Prod.fst h
    norm_num [observerVelocity, boostedVelocity] at hTime
  · intro τi
    rw [funext flatExpansion_zero]
    exact intervalIntegrable_const

end CoelestisTest.Astrophysics
