import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Coelestis.ClassicalMechanics.Rutherford

/-!
# Rutherford cross section from the incoming beam area

A homogeneous incoming beam of unit flux density has transverse Lebesgue area as its
particle count per unit time. We assign to each impact point the Rutherford scattering angle
at its distance from the beam axis. For a measurable polar-angle set in `(0, π)`, the scattered
count is the incident area of its preimage. Polar coordinates yield the factor `2π b` in impact
radius, then the one-dimensional change of variables supplies the absolute derivative of
`b(θ)`. The resulting density against azimuth-integrated solid angle `2π sin θ dθ` is
`(k/(4E))² / sin⁴(θ/2)`.

The energy and repulsive coupling are positive. The orbit-to-angle law is the one obtained for
each supplied trajectory in CM-12; the construction of a full family of Newton trajectories
with prescribed incoming data is a separate question. Only azimuth-integrated counts are
considered. Catalogue parent: CM-12.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open MeasureTheory Real Set
open scoped ENNReal

/-- The outgoing polar angle assigned to a transverse impact point at positive radius. The value
at the origin is the head-on angle and does not affect any outgoing particle count. -/
noncomputable def rutherfordBeamAngle (k E : ℝ) (z : ℂ) : ℝ :=
  deflectionAngle (√(1 + (2 * E * ‖z‖ / k) ^ 2))

/-- Lebesgue area in a uniform incident beam, pushed forward to outgoing polar angles, has
Rutherford density against the azimuth-integrated solid angle on `(0, π)`. -/
theorem rutherford_beamAngle_map_apply (k E : ℝ) (hk : 0 < k) (hE : 0 < E)
    {s : Set ℝ} (hs : MeasurableSet s) (hAngle : s ⊆ Ioo 0 π) :
    Measure.map (rutherfordBeamAngle k E) (volume : Measure ℂ) s =
      ∫⁻ θ in s, ENNReal.ofReal ((k / (4 * E)) ^ 2 / sin (θ / 2) ^ 4) *
        ENNReal.ofReal (2 * π * sin θ) := by
  let angle : ℝ → ℝ := fun b => deflectionAngle (√(1 + (2 * E * b / k) ^ 2))
  have hRadMeas : Measurable angle := by
    have hArg : Measurable (fun b : ℝ => √(1 + (2 * E * b / k) ^ 2)) :=
      Real.continuous_sqrt.measurable.comp (by
        apply Continuous.measurable
        exact continuous_const.add ((((continuous_id.const_mul (2 * E)).div_const k).pow 2)))
    exact measurable_const.sub (measurable_const.mul
      (Real.continuous_arccos.measurable.comp (measurable_const.div hArg)))
  have hMeasurable : Measurable (rutherfordBeamAngle k E) :=
    hRadMeas.comp continuous_norm.measurable
  have hPos (θ : ℝ) (hθ : θ ∈ s) : 0 < impactParameter k E θ := by
    have h := hAngle hθ
    have hsine : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2, Real.pi_pos])
    have hcosine : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, h.1], by linarith [h.2]⟩
    rw [impactParameter, cot_eq_cos_div_sin]
    positivity
  have hImage : impactParameter k E '' s = Ioi 0 ∩ angle ⁻¹' s := by
    ext b
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨hPos θ hθ, ?_⟩
      have h := hAngle hθ
      change angle (impactParameter k E θ) ∈ s
      rwa [show angle (impactParameter k E θ) = θ from
        deflectionAngle_impactParameter k E θ hk hE h.1 h.2]
    · rintro ⟨hb, hb'⟩
      exact ⟨angle b, hb', impactParameter_deflectionAngle k E b hk hE hb⟩
  have hInj : InjOn (impactParameter k E) s := by
    intro θ hθ φ hφ heq
    have hθ' := hAngle hθ
    have hφ' := hAngle hφ
    have heq' := congrArg angle heq
    change angle (impactParameter k E θ) = angle (impactParameter k E φ) at heq'
    simpa only [angle, deflectionAngle_impactParameter k E θ hk hE hθ'.1 hθ'.2,
      deflectionAngle_impactParameter k E φ hk hE hφ'.1 hφ'.2] using heq'
  rw [Measure.map_apply hMeasurable hs, ← lintegral_indicator_one (hs.preimage hMeasurable),
    ← Complex.lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ b in impactParameter k E '' s, ENNReal.ofReal (2 * π * b) := by
      have hPolar : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
      rw [hPolar, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      · rw [hImage, inter_comm, ← Measure.restrict_restrict (hs.preimage hRadMeas),
          ← lintegral_indicator (hs.preimage hRadMeas)]
        refine setLIntegral_congr_fun measurableSet_Ioi ?_
        intro b hb
        have hb0 : 0 < b := hb
        have hpoint (a : ℝ) : rutherfordBeamAngle k E (Complex.polarCoord.symm (b, a)) = angle b := by
          simp only [rutherfordBeamAngle, Complex.norm_polarCoord_symm, abs_of_pos hb0, angle]
        by_cases hevent : angle b ∈ s
        · have hradius : b ∈ angle ⁻¹' s := hevent
          have hall (a : ℝ) : Complex.polarCoord.symm (b, a) ∈ (rutherfordBeamAngle k E) ⁻¹' s := by
            simpa only [Set.mem_preimage, hpoint a] using hevent
          simp only [Set.indicator_of_mem (hall _), Set.indicator_of_mem hradius, Pi.one_apply,
            smul_eq_mul, mul_one, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
          rw [← ENNReal.ofReal_mul hb0.le]
          congr 1
          ring
        · have hradius : b ∉ angle ⁻¹' s := hevent
          have hall (a : ℝ) : Complex.polarCoord.symm (b, a) ∉ (rutherfordBeamAngle k E) ⁻¹' s := by
            simpa only [Set.mem_preimage, hpoint a] using hevent
          simp only [Set.indicator_of_notMem (hall _), Set.indicator_of_notMem hradius,
            smul_zero, lintegral_zero]
      · have hPolarMeas : Measurable Complex.polarCoord.symm := by
          have hComp : Measurable (fun p : ℝ × ℝ =>
              Complex.measurableEquivRealProd.symm (polarCoord.symm p)) :=
            Complex.measurableEquivRealProd.symm.measurable.comp
              continuous_polarCoord_symm.measurable
          simpa only [Complex.measurableEquivRealProd_symm_polarCoord_symm_apply] using hComp
        have hIndicator : Measurable ((rutherfordBeamAngle k E ⁻¹' s).indicator
            (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator (hs.preimage hMeasurable)
        exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
          (hIndicator.comp hPolarMeas)).aemeasurable
    _ = _ := by
      rw [lintegral_image_eq_lintegral_abs_deriv_mul hs
        (fun θ hθ => (hasDerivAt_impactParameter k E θ (hAngle hθ).1 (hAngle hθ).2).hasDerivWithinAt)
        hInj]
      refine setLIntegral_congr_fun hs ?_
      intro θ hθ
      change ENNReal.ofReal |-(k / (4 * E)) / sin (θ / 2) ^ 2| *
        ENNReal.ofReal (2 * π * impactParameter k E θ) =
        ENNReal.ofReal ((k / (4 * E)) ^ 2 / sin (θ / 2) ^ 4) *
          ENNReal.ofReal (2 * π * sin θ)
      have h := hAngle hθ
      have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi h.1 h.2
      have hClosed := rutherford_crossSection k E θ hk hE h.1 h.2
      unfold differentialCrossSection at hClosed
      rw [(hasDerivAt_impactParameter k E θ h.1 h.2).deriv] at hClosed
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity), ← hClosed]
      congr 1
      field_simp [hsin.ne']

end Coelestis.ClassicalMechanics
