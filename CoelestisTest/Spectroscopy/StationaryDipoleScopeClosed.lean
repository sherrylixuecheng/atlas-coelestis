import Coelestis.Spectroscopy.StationaryDipoleScopeClosed

set_option autoImplicit false

namespace Coelestis.Spectroscopy.Test

open Complex MeasureTheory Set
open scoped ComplexConjugate

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → ℝ → ℂ) (C : ℝ → ℂ) (ν T : ℝ)
    (hJoint : Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)))))
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s)) :
    (stationary_dipole_scope_closed P D C ν T hJoint hStationary).2 0 = 1 := by
  exact (stationary_dipole_scope_closed P D C ν T hJoint hStationary).2 0

end Coelestis.Spectroscopy.Test
