import CoelestisStatements.Elasticity.ScrewDislocationWeakCore
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# EA-05 · A compact unit test through the screw core

The test is one near the origin and vanishes outside a larger ball. The
signed weak curl for b=1 is one, while the actual stress pairing for
unit shear modulus is zero.
-/

namespace Coelestis.Elasticity

open Metric
open scoped ContDiff

private noncomputable def screwCoreUnitBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def screwCoreCutoff (p : ℝ × ℝ) : ℝ :=
  screwCoreUnitBump p.1 * screwCoreUnitBump p.2

example : ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
    (∫ p, screwWeakCurlDensity 1 φ p) = 1 ∧ (∫ p, screwWeakStressDensity 1 1 φ p) = 0 := by
  have hφ : ContDiff ℝ 1 screwCoreCutoff :=
    (screwCoreUnitBump.contDiff.comp contDiff_fst).mul
      (screwCoreUnitBump.contDiff.comp contDiff_snd)
  have hs : HasCompactSupport screwCoreCutoff := by
    apply HasCompactSupport.intro
      (screwCoreUnitBump.hasCompactSupport.prod screwCoreUnitBump.hasCompactSupport)
    intro p hp
    by_cases hx : p.1 ∈ tsupport (screwCoreUnitBump : ℝ → ℝ)
    · have hy : p.2 ∉ tsupport (screwCoreUnitBump : ℝ → ℝ) := fun h => hp ⟨hx, h⟩
      simp [screwCoreCutoff, image_eq_zero_of_notMem_tsupport hy]
    · simp [screwCoreCutoff, image_eq_zero_of_notMem_tsupport hx]
  have hB : screwCoreUnitBump (0 : ℝ) = 1 :=
    screwCoreUnitBump.one_of_mem_closedBall (by simp [screwCoreUnitBump])
  have hV : screwCoreCutoff (0, 0) = 1 := by simp [screwCoreCutoff, hB]
  refine ⟨screwCoreCutoff, hφ, hs, ?_,
    (screw_dislocation_weak_stress_equilibrium 1 1 screwCoreCutoff hφ hs).2⟩
  simpa only [one_mul, hV] using (screw_dislocation_weak_curl 1 screwCoreCutoff hφ hs).2

end Coelestis.Elasticity
