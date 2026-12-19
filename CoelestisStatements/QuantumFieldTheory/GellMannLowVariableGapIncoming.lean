import CoelestisStatements.QuantumFieldTheory.GellMannLowAdiabaticEstimate
import CoelestisStatements.QuantumFieldTheory.GellMannLowIncomingComparison

/-!
# QF-31 · Gapped two-band comparison with variable band energies

The positive separation of the bands can vary in time. The inverse gap
appears in the primitive and its derivative gives one additional term
in the improper integral. Exponential decay of the projection
derivatives and a bounded gap derivative control that term.
The two evolutions are supplied as bounded differentiable paths.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- A uniform lower gap and a bounded derivative of the gap suffice for
the incoming two-band comparison with a changing upper band energy. -/
theorem gellMannLow_variableGap_incoming {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (U Y P dP ddP : ℝ → B) (a g dg : ℝ → ℝ) (δ ε C D M : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hGap : ∀ t, δ ≤ g t) (hGapDiff : ∀ t, HasDerivAt g (dg t) t)
    (hGapCont : Continuous dg) (hGapBound : ∀ t, |dg t| ≤ M)
    (hU : ∀ t, ‖U t‖ ≤ 1) (hY : ∀ t, ‖Y t‖ ≤ 1)
    (hP : ∀ t, ‖P t‖ ≤ C)
    (hdP : ∀ t, HasDerivAt P (dP t) t)
    (hddP : ∀ t, HasDerivAt dP (ddP t) t) (hddCont : Continuous ddP)
    (hdBound : ∀ t ∈ Ici 0, ‖dP t‖ ≤ D * Real.exp (-t))
    (hddBound : ∀ t ∈ Ici 0, ‖ddP t‖ ≤ D * Real.exp (-t))
    (hStart : Y 0 * U 0 = 1) :
    let H t := a t • P t + (a t + g t) • (1 - P t)
    let K t := dP t * P t - P t * dP t
    let X t := (g t)⁻¹ • dP t
    let dX t := (-(dg t) / (g t)^2) • dP t + (g t)⁻¹ • ddP t
    (∀ t ∈ Ici 0, HasDerivAt U ((ε⁻¹ • H t) * U t) t) →
    (∀ t ∈ Ici 0, HasDerivAt Y (-(Y t * (ε⁻¹ • H t + K t))) t) →
    ∃ L : B, Tendsto (fun t => Y t * U t) atTop (𝓝 L) ∧
      ‖L - 1‖ ≤ ε * (‖Y 0 * X 0 * U 0‖ +
        ∫ t in Ioi (0 : ℝ), ‖Y t * (dX t - K t * X t) * U t‖) := by
  sorry

end Coelestis.QuantumFieldTheory
