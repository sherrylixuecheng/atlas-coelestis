import CoelestisStatements.Spectroscopy.StationaryPeriodogram

/-!
# SP-13 · Scope-closed finite-window stationary dipole periodogram

For a probability space, a dipole sample path, a finite rectangular window and
an explicitly supplied stationary two-point correlation, joint integrability
gives the finite-window correlation identity.  The demodulation phase has unit
modulus.  This records only the finite-window algebraic result.  It does not
identify a general Wiener–Khinchin spectrum, derive a Kubo covariance, or model
a driven dipole.
-/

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
  sorry

end Coelestis.Spectroscopy
