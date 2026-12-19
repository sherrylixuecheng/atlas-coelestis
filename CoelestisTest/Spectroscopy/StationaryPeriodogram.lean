import Coelestis.Spectroscopy.StationaryPeriodogram

/-! Known-answer checks for `StationaryPeriodogram`. -/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

open Complex MeasureTheory Set
open scoped ComplexConjugate

example : dipolePeriodogramPhase 0 7 = 1 := by simp [dipolePeriodogramPhase]

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    (∫ ω : Ω, (↑(‖∫ t in Icc 0 1, demodulatedDipole (fun _ _ => 2) 0 ω t‖ ^ 2) : ℂ)
      ∂P) = 4 := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hJoint : Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (fun _ _ => 2) 0 p.1 p.2.1 *
        conj (demodulatedDipole (fun _ _ => 2) 0 p.1 p.2.2))
      (P.prod (μ.prod μ)) := by
    simpa [demodulatedDipole, dipolePeriodogramPhase] using
      (integrable_const (μ := P.prod (μ.prod μ)) (2 * conj (2 : ℂ)))
  have hStat (t s : ℝ) : (∫ _ : Ω, (2 : ℂ) * conj (2 : ℂ) ∂P) = 4 := by
    have hconj : conj (2 : ℂ) = 2 := Complex.conj_ofReal (2 : ℝ)
    norm_num [hconj]
  rw [stationary_expected_periodogram P (fun _ _ => 2) (fun _ => 4) 0 1 hJoint hStat]
  change (∫ p : ℝ × ℝ, dipolePeriodogramPhase 0 (p.1 - p.2) * 4 ∂(μ.prod μ)) = 4
  have hμ : μ univ = 1 := by
    norm_num [μ, Real.volume_Icc]
  have hprod : (μ.prod μ) univ = 1 := by
    rw [← univ_prod_univ, Measure.prod_prod, hμ, mul_one]
  norm_num [dipolePeriodogramPhase, measureReal_def, hprod]

end Coelestis.Spectroscopy
