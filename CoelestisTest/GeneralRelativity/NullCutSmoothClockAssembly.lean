import Coelestis.GeneralRelativity.NullCutSmoothClockAssembly

/-! # GR-27 · A fixed level with a nonconstant hit time -/

set_option autoImplicit false

open Coelestis.GeneralRelativity

private noncomputable def tiltedClock : ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ

private noncomputable def levelOneHit (y : ℝ) : ℝ := y + 1

/-- The level-one hit of the clock `s - y` moves at unit speed with the label. -/
example : ContDiff ℝ 1 levelOneHit ∧ fderiv ℝ levelOneHit 0 1 = 1 := by
  have hClock : ContDiff ℝ 1 tiltedClock := tiltedClock.contDiff
  have hStrict (y : ℝ) : StrictMono (fun s => tiltedClock (y, s)) := by
    intro s r h
    change s - y < r - y
    exact sub_lt_sub_right h y
  have hHit (y : ℝ) : tiltedClock (y, levelOneHit y) = 1 := by
    change y + 1 - y = 1
    ring
  have hTransverse (y : ℝ) :
      fderiv ℝ tiltedClock (y, levelOneHit y) (0, 1) ≠ 0 := by
    rw [ContinuousLinearMap.fderiv]
    norm_num [tiltedClock]
  refine ⟨null_cut_fixed_clock_hit_contDiff tiltedClock hClock 1 levelOneHit hStrict hHit
    hTransverse, ?_⟩
  rw [null_cut_fixed_clock_hit_fderiv tiltedClock hClock 1 levelOneHit hStrict hHit
    hTransverse, ContinuousLinearMap.fderiv]
  norm_num [tiltedClock]
