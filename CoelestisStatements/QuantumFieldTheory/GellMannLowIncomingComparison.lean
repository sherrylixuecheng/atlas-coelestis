import Mathlib

/-!
# QF-31 · Infinite incoming horizon of the adiabatic comparison

Time is parameterized by a nonnegative incoming horizon and the
generators carry the corresponding signs. The product of the physical
evolution and inverse comparison evolution has a norm limit as this
horizon tends to infinity if the commutator boundary term vanishes and
the differentiated remainder is integrable on the half-line. An
improper-integral identity gives a linear-in-switching-rate bound on
the limiting comparison error. These hypotheses concern supplied
propagators and commutator primitives. They leave open their
construction and bounds from an arbitrary gapped switching path.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Half-line integration by parts gives the incoming comparison limit
and its norm bound without a remainder growing with the horizon. -/
theorem gellMannLow_incoming_comparison {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (U Y H K X dX : ℝ → B) (ε : ℝ) (hε : 0 < ε)
    (hU : ∀ t ∈ Ici 0, HasDerivAt U ((ε⁻¹ • H t) * U t) t)
    (hY : ∀ t ∈ Ici 0, HasDerivAt Y (-(Y t * (ε⁻¹ • H t + K t))) t)
    (hX : ∀ t ∈ Ici 0, HasDerivAt X (dX t) t)
    (hComm : ∀ t ∈ Ici 0, H t * X t - X t * H t = K t)
    (hStart : Y 0 * U 0 = 1)
    (hInt : IntegrableOn (fun t => Y t * (dX t - K t * X t) * U t) (Ioi 0))
    (hEnd : Tendsto (fun t => Y t * X t * U t) atTop (𝓝 0)) :
    ∃ L : B, Tendsto (fun t => Y t * U t) atTop (𝓝 L) ∧
      ‖L - 1‖ ≤ ε * (‖Y 0 * X 0 * U 0‖ +
        ∫ t in Ioi (0 : ℝ), ‖Y t * (dX t - K t * X t) * U t‖) := by
  sorry

end Coelestis.QuantumFieldTheory
