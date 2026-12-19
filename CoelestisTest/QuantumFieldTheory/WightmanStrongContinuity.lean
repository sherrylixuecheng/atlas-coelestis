import Coelestis.QuantumFieldTheory.WightmanStrongContinuity

/-! QF-09 · Strong continuity on a nonzero Hilbert space. -/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

example (U : Multiplicative ℤ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) :
    Continuous (fun g => U g (1 + Complex.I)) := by
  apply wightman_strong_continuity U id denseRange_id
  intro a
  exact continuous_of_discreteTopology.continuousAt

end Coelestis.QuantumFieldTheory
