import Coelestis.Spectroscopy.StationaryPeriodogram

/-! Scope-closed finite-window stationary dipole periodogram assembly. -/

set_option autoImplicit false

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace Coelestis.Spectroscopy

theorem stationary_dipole_scope_closed {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → ℝ → ℂ) (C : ℝ → ℂ)
    (ν T : ℝ)
    (hJoint : Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)))))
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s)) :
    ( (∫ ω, (↑(‖∫ t in Icc 0 T, demodulatedDipole D ν ω t‖ ^ 2) : ℂ) ∂P) =
        ∫ p : ℝ × ℝ, dipolePeriodogramPhase ν (p.1 - p.2) * C (p.1 - p.2)
          ∂((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)))) ∧
      (∀ t : ℝ, ‖dipolePeriodogramPhase ν t‖ = 1) := by
  exact ⟨stationary_expected_periodogram P D C ν T hJoint hStationary,
    fun t => stationary_periodogram_phase_norm ν t⟩

end Coelestis.Spectroscopy
