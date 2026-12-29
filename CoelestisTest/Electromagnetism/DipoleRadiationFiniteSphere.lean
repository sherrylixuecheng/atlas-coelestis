import CoelestisStatements.Electromagnetism.DipoleRadiationFiniteSphere
import Mathlib.Tactic

/-!
# Finite detector sphere fixtures for EL-12

Unit physical parameters and an excursion of one quarter give a subluminal
nonzero pair. The sequential small-excursion coefficient is `1/(3π)`.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism

private noncomputable def detectorAxis : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private noncomputable def detectorTransverse : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

private theorem norm_detectorTransverse : ‖detectorTransverse‖ = 1 := by
  norm_num [detectorTransverse, PiLp.norm_single, Real.norm_eq_abs]

private theorem norm_detectorAxis : ‖detectorAxis‖ = 1 := by
  norm_num [detectorAxis, PiLp.norm_single, Real.norm_eq_abs]

example :
    Tendsto (fun R : ℝ => dipoleDetectorAveragePower detectorAxis 1 1 1 1 (1 / 4) R)
      atTop (𝓝 (dipolePairAveragePower detectorAxis 1 1 1 1 (1 / 4))) := by
  exact dipole_detector_average_at_infinity detectorAxis 1 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by rw [norm_detectorAxis]; norm_num)

example :
    Function.Periodic (fun s => dipoleDetectorFlux detectorAxis detectorTransverse 1 1 1 1 (1 / 4) 2 s)
      (2 * Real.pi) := by
  simpa only [div_one] using dipole_detector_flux_periodic detectorAxis detectorTransverse norm_detectorTransverse
    1 (1 / 4) 2 (ε₀ := 1) (c := 1) (ω := 1) (by norm_num) (by norm_num) (by norm_num)
    (by rw [norm_detectorAxis]; norm_num) (by rw [norm_detectorAxis]; norm_num)

example :
    (∀ᶠ ε : ℝ in 𝓝[≠] 0,
      Tendsto (fun R : ℝ => dipoleDetectorAveragePower detectorAxis 1 1 1 1 ε R / ε ^ 2)
        atTop (𝓝 (dipolePairAveragePower detectorAxis 1 1 1 1 ε / ε ^ 2))) ∧
    Tendsto (fun ε : ℝ => dipolePairAveragePower detectorAxis 1 1 1 1 ε / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / (3 * Real.pi))) := by
  simpa only [one_smul, one_pow, one_mul, mul_one] using
    dipole_detector_sequential_limit detectorAxis norm_detectorAxis 1 1
      (ε₀ := 1) (c := 1) (ω := 1) (by norm_num) (by norm_num) (by norm_num)

end CoelestisTest.Electromagnetism
