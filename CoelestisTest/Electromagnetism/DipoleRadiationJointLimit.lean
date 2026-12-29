import CoelestisStatements.Electromagnetism.DipoleRadiationJointLimit
import Mathlib.Tactic

/-!
# EL-12 joint-limit fixtures

A transverse detector sees an actual nonzero-excursion pair. Along the
simultaneous path `ε = 1/R`, unit parameters give mean power coefficient
`1/(3π)`.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism

private noncomputable def jointAxis : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
private noncomputable def jointTransverse : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

private theorem norm_jointAxis : ‖jointAxis‖ = 1 := by
  norm_num [jointAxis, PiLp.norm_single, Real.norm_eq_abs]

private theorem norm_jointTransverse : ‖jointTransverse‖ = 1 := by
  norm_num [jointTransverse, PiLp.norm_single, Real.norm_eq_abs]

example :
    |lwRetardedTime (dipoleHarmonicSource jointAxis 1 (1 / 4)) ((2 : ℝ) • jointTransverse) 1 2| ≤
      1 / 4 := by
  simpa only [norm_jointAxis, one_mul, mul_one, div_one, zero_add, sub_zero,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using
    dipole_detector_harmonic_clock jointAxis jointTransverse norm_jointTransverse 2 (1 / 4) 0
      (c := 1) (ω := 1) (by norm_num) (by norm_num) (by norm_num)
      (by rw [norm_jointAxis]; norm_num)

example :
    Tendsto (fun R : ℝ => dipoleDetectorAveragePower jointAxis 1 1 1 1 R⁻¹ R / (R⁻¹) ^ 2)
      atTop (𝓝 (1 / (3 * Real.pi))) := by
  have hJ : Tendsto
      (fun p : ℝ × ℝ => dipoleDetectorAveragePower jointAxis 1 1 1 1 p.2 p.1 / p.2 ^ 2)
      (atTop ×ˢ 𝓝[≠] 0) (𝓝 (1 / (3 * Real.pi))) := by
    simpa only [one_smul, one_pow, one_mul, mul_one] using
      dipole_detector_average_joint_limit jointAxis norm_jointAxis 1 1
        (ε₀ := 1) (c := 1) (ω := 1) (by norm_num) (by norm_num) (by norm_num)
  have hInv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (inv_pos.mpr hR).ne'
  have hPair : Tendsto (fun R : ℝ => (R, R⁻¹)) atTop (atTop ×ˢ 𝓝[≠] 0) :=
    tendsto_id.prodMk hInv
  change Tendsto
    ((fun p : ℝ × ℝ => dipoleDetectorAveragePower jointAxis 1 1 1 1 p.2 p.1 / p.2 ^ 2) ∘
      (fun R : ℝ => (R, R⁻¹))) atTop (𝓝 (1 / (3 * Real.pi)))
  exact hJ.comp hPair

end CoelestisTest.Electromagnetism
