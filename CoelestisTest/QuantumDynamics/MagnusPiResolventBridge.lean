import Coelestis.QuantumDynamics.MagnusPiResolventBridge
set_option autoImplicit false
namespace Coelestis.QuantumDynamics
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A P : ℝ → E →L[ℂ] E) (z : ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Set.Icc 0 T))
    (hP : ∀ t ∈ Set.Icc 0 T, HasDerivAt P ((z • A t) * P t) t)
    (hId : P 0 = 1)
    (hπ : ‖z‖ * (∫ t in 0..T, ‖A t‖) < Real.pi) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, IsUnit (1 + (s : ℂ) • (P T - 1)) :=
  magnus_pi_resolvent_bridge A P z T hT hA hP hId hπ
end Coelestis.QuantumDynamics
