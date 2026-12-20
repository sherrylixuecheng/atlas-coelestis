import Coelestis.QuantumDynamics.MagnusCouplingResolvent

/-! QD-11 · Zero generator at arbitrary complex coupling. -/

set_option autoImplicit false

open Coelestis.QuantumDynamics MeasureTheory Set

namespace CoelestisTest.QuantumDynamics

example (z : ℂ) (T : ℝ) (hT : 0 ≤ T) (r : ℝ) (hr : r ≤ 0) :
    (r : ℂ) ∉ spectrum ℂ (1 : ℂ →L[ℂ] ℂ) := by
  apply magnus_coupling_spectrum_avoids_nonpositive
    (fun _ => (0 : ℂ →L[ℂ] ℂ)) (fun _ => 1) z T hT
    continuousOn_const _ rfl _ r hr
  · intro t _
    simpa using (hasDerivAt_const t (1 : ℂ →L[ℂ] ℂ))
  · simp [Real.pi_pos]

example (U : ℂ →L[ℂ] ℂ) (hSpectrum : ∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ spectrum ℂ U) :
    IsUnit U := by
  simpa using magnus_resolvent_segment_isUnit U hSpectrum 1 (by simp)

end CoelestisTest.QuantumDynamics
