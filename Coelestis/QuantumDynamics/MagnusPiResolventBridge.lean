import Coelestis.QuantumDynamics.MagnusCouplingResolvent
set_option autoImplicit false
open Set MeasureTheory
namespace Coelestis.QuantumDynamics
/-! Conditional bridge from the integrated norm bound to an invertible identity-to-propagator segment.

Human route: Magnus (1954), *On the exponential solution of differential equations
for a linear operator*, Comm. Pure Appl. Math. 7, and Blanes et al. (2009),
*The Magnus expansion and some of its applications*, Phys. Rep. 470.
-/
theorem magnus_pi_resolvent_bridge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A P : ℝ → E →L[ℂ] E) (z : ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P ((z • A t) * P t) t)
    (hId : P 0 = 1)
    (hπ : ‖z‖ * (∫ t in 0..T, ‖A t‖) < Real.pi) :
    ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 + (s : ℂ) • (P T - 1)) := by
  intro s hs
  exact magnus_resolvent_segment_isUnit (P T)
    (fun r hr => magnus_coupling_spectrum_avoids_nonpositive A P z T hT hA hP hId hπ r hr)
    s hs
    
end Coelestis.QuantumDynamics
