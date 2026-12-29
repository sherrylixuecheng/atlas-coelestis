import Coelestis.Elasticity.FlamantWeakBoundaryPointLoad
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# EA-64 · Unit normal load on a nonzero compact cutoff

A Cartesian product of unit-height bumps is the vertical virtual
displacement; its horizontal component vanishes. The actual convergent
stress work of the unit Flamant load is 1.
-/

namespace Coelestis.Elasticity.FlamantWeakBoundaryPointLoadTest

open MeasureTheory Set Metric
open scoped ContDiff

private noncomputable def unitBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def verticalCutoff (p : ℝ × ℝ) : ℝ :=
  unitBump p.1 * unitBump p.2

private lemma verticalCutoff_contDiff : ContDiff ℝ 1 verticalCutoff :=
  (unitBump.contDiff.comp contDiff_fst).mul (unitBump.contDiff.comp contDiff_snd)

private lemma verticalCutoff_compact : HasCompactSupport verticalCutoff := by
  apply HasCompactSupport.intro (unitBump.hasCompactSupport.prod unitBump.hasCompactSupport)
  intro p hp
  by_cases hx : p.1 ∈ tsupport (unitBump : ℝ → ℝ)
  · have hy : p.2 ∉ tsupport (unitBump : ℝ → ℝ) := fun h => hp ⟨hx, h⟩
    simp [verticalCutoff, image_eq_zero_of_notMem_tsupport hy]
  · simp [verticalCutoff, image_eq_zero_of_notMem_tsupport hx]

example :
    IntegrableOn (flamantStressWorkDensity 1 0 verticalCutoff) (univ ×ˢ Ioi (0 : ℝ)) volume ∧
      (∫ p in univ ×ˢ Ioi (0 : ℝ), flamantStressWorkDensity 1 0 verticalCutoff p) = 1 := by
  have hB : unitBump (0 : ℝ) = 1 := unitBump.one_of_mem_closedBall (by simp [unitBump])
  have hV : verticalCutoff (0, 0) = 1 := by simp [verticalCutoff, hB]
  simpa only [hV, one_mul] using
    flamant_half_plane_boundary_point_load 1 0 verticalCutoff contDiff_const
      verticalCutoff_contDiff HasCompactSupport.zero verticalCutoff_compact

end Coelestis.Elasticity.FlamantWeakBoundaryPointLoadTest
