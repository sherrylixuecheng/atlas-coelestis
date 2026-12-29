import CoelestisStatements.ClassicalMechanics.RutherfordFlux

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open MeasureTheory Real Set
open scoped ENNReal

-- The bin (π/3, 2π/3) is nonempty and within the scattering angle range.
example : π / 2 ∈ Ioo (π / 3) (2 * π / 3) := by
  constructor <;> linarith [Real.pi_pos]

example :
    Measure.map (rutherfordBeamAngle 4 1) (volume : Measure ℂ)
        (Ioo (π / 3) (2 * π / 3)) =
      ∫⁻ θ in Ioo (π / 3) (2 * π / 3),
        ENNReal.ofReal ((4 / (4 * 1)) ^ 2 / sin (θ / 2) ^ 4) *
          ENNReal.ofReal (2 * π * sin θ) := by
  refine rutherford_beamAngle_map_apply 4 1 (by norm_num) (by norm_num) measurableSet_Ioo ?_
  intro θ hθ
  exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

-- A point at radius 2 scatters by π/2 at k = 4 and E = 1.
example : rutherfordBeamAngle 4 1 (2 : ℂ) = π / 2 := by
  have hImpact : impactParameter 4 1 (π / 2) = 2 := by
    rw [impactParameter, show π / 2 / 2 = π / 4 by ring, cot_eq_cos_div_sin,
      cos_pi_div_four, sin_pi_div_four, div_self (by positivity : √(2 : ℝ) / 2 ≠ 0)]
    norm_num
  simpa only [rutherfordBeamAngle, Complex.norm_two, hImpact] using
    deflectionAngle_impactParameter 4 1 (π / 2) (by norm_num) (by norm_num)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

end Coelestis.ClassicalMechanics
