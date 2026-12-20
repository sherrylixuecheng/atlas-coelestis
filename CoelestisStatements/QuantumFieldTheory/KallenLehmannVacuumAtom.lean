import Hilbert6.Spectral.ProjectionValuedMeasure
import Mathlib.Tactic

/-!
# QF-20 · Vacuum subtraction at zero joint momentum

For a joint momentum projection-valued measure whose projection at zero
momentum is the rank-one projection onto the normalized vacuum, subtracting
the vacuum amplitude leaves exactly the restriction of the original scalar
spectral measure to nonzero momenta. This allows nonzero null momenta and
does not supply the joint momentum measure or its mass-shell disintegration.
-/

set_option autoImplicit false

open MeasureTheory Hilbert6.Spectral
open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- Vacuum subtraction removes precisely the vacuum's joint momentum atom. -/
theorem kl_connected_momentum_measure
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : ProjectionValuedMeasure X H) (origin : X)
    (hOrigin : MeasurableSet ({origin} : Set X)) (vacuum fieldVacuum : H)
    (hVac : ‖vacuum‖ = 1)
    (hProjection : ∀ v, P {origin} v = ⟪vacuum, v⟫_ℂ • vacuum) :
    P.assoc (fieldVacuum - ⟪vacuum, fieldVacuum⟫_ℂ • vacuum) =
      (P.assoc fieldVacuum).restrict ({origin} : Set X)ᶜ := by
  sorry

end Coelestis.QuantumFieldTheory
