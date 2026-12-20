import CoelestisStatements.QuantumDynamics.MagnusCouplingResolvent
set_option autoImplicit false
open Set MeasureTheory
namespace Coelestis.QuantumDynamics
/-! Conditional bridge from the integrated norm bound to an invertible identity-to-propagator segment.
The evolution and its norm bound are supplied. This does not construct the propagator or the Magnus
logarithm branch. -/
theorem magnus_pi_resolvent_bridge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A P : ℝ → E →L[ℂ] E) (z : ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P ((z • A t) * P t) t)
    (hId : P 0 = 1)
    (hπ : ‖z‖ * (∫ t in 0..T, ‖A t‖) < Real.pi) :
    ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 + (s : ℂ) • (P T - 1)) := by
  sorry
end Coelestis.QuantumDynamics
