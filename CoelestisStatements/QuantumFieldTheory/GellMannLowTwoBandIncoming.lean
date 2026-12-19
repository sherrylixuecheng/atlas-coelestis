import Mathlib
import CoelestisStatements.QuantumFieldTheory.GellMannLowAdiabaticEstimate
import CoelestisStatements.QuantumFieldTheory.GellMannLowIncomingComparison

/-!
# QF-31 · Gapped two-band comparison on the infinite incoming interval

The bands have constant separation. For supplied bounded physical and
inverse comparison evolutions, exponential decay of the first two
projection derivatives gives both the vanishing boundary term and the
integrable differentiated remainder. The commutator primitive is
obtained from the inverse gap. This applies to noncommuting moving
projections, with evolution existence and projection regularity assumed.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The inverse gap controls the improper comparison for this two-band path. -/
theorem gellMannLow_twoBand_incoming {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (U Y P dP ddP : ℝ → B) (a b ε C D : ℝ)
    (hGap : a < b) (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hU : ∀ t, ‖U t‖ ≤ 1) (hY : ∀ t, ‖Y t‖ ≤ 1)
    (hP : ∀ t, ‖P t‖ ≤ C)
    (hdP : ∀ t, HasDerivAt P (dP t) t)
    (hddP : ∀ t, HasDerivAt dP (ddP t) t)
    (hddCont : Continuous ddP)
    (hdBound : ∀ t ∈ Ici 0, ‖dP t‖ ≤ D * Real.exp (-t))
    (hddBound : ∀ t ∈ Ici 0, ‖ddP t‖ ≤ D * Real.exp (-t))
    (hStart : Y 0 * U 0 = 1)
    (hUderiv : ∀ t ∈ Ici 0, HasDerivAt U
      ((ε⁻¹ • (a • P t + b • (1 - P t))) * U t) t)
    (hYderiv : ∀ t ∈ Ici 0, HasDerivAt Y
      (-(Y t * (ε⁻¹ • (a • P t + b • (1 - P t)) + (dP t * P t - P t * dP t)))) t) :
    ∃ L : B, Tendsto (fun t => Y t * U t) atTop (𝓝 L) ∧
      ‖L - 1‖ ≤ ε * (‖Y 0 * ((b - a)⁻¹ • dP 0) * U 0‖ +
        ∫ t in Ioi (0 : ℝ), ‖Y t * ((b - a)⁻¹ • ddP t -
          (dP t * P t - P t * dP t) * ((b - a)⁻¹ • dP t)) * U t‖) := by
  sorry

end Coelestis.QuantumFieldTheory
