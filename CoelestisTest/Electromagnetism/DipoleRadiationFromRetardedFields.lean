import CoelestisStatements.Electromagnetism.DipoleRadiationFromRetardedFields
import Mathlib.Tactic

/-!
# EL-12 two-charge radiation fixtures

Unit frequency, displacement coefficient, charge, permittivity and light speed
give the known period-average coefficient `1/(3π)`. At excursion `1/4` the
actual two-charge far-field theorem applies along a transverse observation ray.
-/

set_option autoImplicit false

open Filter
open scoped InnerProductSpace Topology

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism

private noncomputable def axis : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
private noncomputable def transverse : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

private theorem norm_axis : ‖axis‖ = 1 := by
  norm_num [axis, PiLp.norm_single, Real.norm_eq_abs]

private theorem norm_transverse : ‖transverse‖ = 1 := by
  norm_num [transverse, PiLp.norm_single, Real.norm_eq_abs]

example :
    Tendsto (fun ε : ℝ => dipolePairAveragePower axis 1 1 1 1 ε / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / (3 * Real.pi))) := by
  simpa only [one_smul, one_pow, one_mul, mul_one] using
    dipole_pair_average_axial_limit axis norm_axis 1 1 (ε₀ := 1) (c := 1) (ω := 1)
      (by norm_num) (by norm_num) (by norm_num)

example :
    let zp := dipoleHarmonicSource axis 1 (1 / 4)
    let zm := dipoleHarmonicSource axis 1 (-(1 / 4))
    Tendsto (fun R : ℝ =>
      let E := lwElectricField zp (R • transverse) 1 1 1 R +
        lwElectricField zm (R • transverse) 1 1 (-1) R
      let B := lwMagneticField zp (R • transverse) 1 1 1 R +
        lwMagneticField zm (R • transverse) 1 1 (-1) R
      R ^ 2 * ⟪poyntingVector 1 1 E B, transverse⟫_ℝ) atTop
      (𝓝 (dipolePairAngularFlux axis transverse 1 1 1 1 (1 / 4) 0)) := by
  simpa only [div_one, zero_add] using
    dipole_pair_far_flux axis transverse norm_transverse 1 (1 / 4) 0
      (ε₀ := 1) (c := 1) (ω := 1) (by norm_num) (by norm_num) (by norm_num)
      (by rw [norm_axis]; norm_num)

/-- Along the oscillation axis, the positive and negative excursions shift the
reduced arrival time at the same source time in opposite directions. -/
example :
    dipolePlaneArrival (dipoleHarmonicSource axis 1 (1 / 4)) axis 1 0 = -(1 / 4) ∧
      dipolePlaneArrival (dipoleHarmonicSource axis 1 (-(1 / 4))) axis 1 0 = 1 / 4 := by
  norm_num [dipolePlaneArrival, dipoleHarmonicSource, dipoleDisplacement, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_axis]

end CoelestisTest.Electromagnetism
