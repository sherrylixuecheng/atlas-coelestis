import CoelestisStatements.QuantumFieldTheory.ElitzurIntegerCurrentSelection

/-!
# QF-29 · The cut selection rule for integer link currents

In the finite U(1) graph model, summing integer divergence over a
vertex set gives the signed current across its cut. A nonzero flow
through the only edge crossing a cut forces some vertex in the set
to have nonzero divergence. Under gauge invariance at those
vertices, this annihilates the corresponding link expectation.
The source-target convention is fixed throughout and the current
can take positive or negative values.

The gauge invariance of the measure is an explicit assumption.
This is a finite-graph rule in the setting of Elitzur (1975),
DOI 10.1103/PhysRevD.12.3978.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Net outward integer current across a finite vertex cut. -/
def wilsonCurrentCutFlux {V L : Type*} [DecidableEq V] [Fintype L]
    (source target : L → V) (J : L → ℤ) (S : Finset V) : ℤ :=
  ∑ e, ((if source e ∈ S then 1 else 0) - (if target e ∈ S then 1 else 0)) * J e

/-- Internal edges cancel in the sum of vertex divergences. -/
theorem wilson_current_cut_flux_eq_divergence_sum
    {V L : Type*} [DecidableEq V] [Fintype L]
    (source target : L → V) (J : L → ℤ) (S : Finset V) :
    (∑ v ∈ S, wilsonCurrentDivergence source target J v) = wilsonCurrentCutFlux source target J S := by
  sorry

/-- With only one crossing edge, its nonzero current forces nonzero
divergence on the chosen side of that cut. -/
theorem wilson_current_cut_bridge_charged_vertex
    {V L : Type*} [DecidableEq V] [Fintype L]
    (source target : L → V) (J : L → ℤ) (S : Finset V) (b : L)
    (hBridge : ¬ (source b ∈ S ↔ target b ∈ S))
    (hOther : ∀ e ≠ b, source e ∈ S ↔ target e ∈ S) (hCurrent : J b ≠ 0) :
    ∃ v ∈ S, wilsonCurrentDivergence source target J v ≠ 0 := by
  sorry

/-- A nonzero power on the sole crossing edge forces a zero link
expectation in a measure invariant under all rotations on the cut side. -/
theorem wilson_current_cut_bridge_expectation_zero
    {V L : Type*} [DecidableEq V] [Fintype L]
    (source target : L → V) (J : L → ℤ) (S : Finset V) (b : L) (μ : Measure (L → Circle))
    (hBridge : ¬ (source b ∈ S ↔ target b ∈ S))
    (hOther : ∀ e ≠ b, source e ∈ S ↔ target e ∈ S) (hCurrent : J b ≠ 0)
    (hInvariant : ∀ v ∈ S, ∀ a : Circle, MeasurePreserving (wilsonCurrentRotate source target v a) μ μ) :
    (∫ U, (wilsonCurrentMonomial J U : ℂ) ∂μ) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
