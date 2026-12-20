import Coelestis.Spectroscopy.KuboDipoleCorrelation
import Coelestis.Spectroscopy.RectangularLagReduction

/-! Restricted Kubo/Wiener–Khintchine assembly. -/

set_option autoImplicit false
open MeasureTheory Filter
open Set
open scoped ComplexConjugate Topology FourierTransform
namespace Coelestis.Spectroscopy

theorem kubo_wiener_khinchin_limit
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν : ℝ) (C : ℝ → ℂ)
    (hC : Integrable C)
    (hJoint : ∀ n : ℕ, Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hStationary : ∀ t s, (∫ ω, kuboPhaseDipole X ω₀ ω t *
      conj (kuboPhaseDipole X ω₀ ω s) ∂P) = C (t - s)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 C ν)) := by
  exact stationary_expected_periodogram_limit P (kuboPhaseDipole X ω₀) C ν hC hJoint hStationary

end Coelestis.Spectroscopy
