import Coelestis.QuantumFieldTheory.ElitzurIntegerCurrentSelection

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
  unfold wilsonCurrentDivergence wilsonCurrentCutFlux
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_mul]
  unfold wilsonCurrentIncidence
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq]

/-- With only one crossing edge, its nonzero current forces nonzero
divergence on the chosen side of that cut. -/
theorem wilson_current_cut_bridge_charged_vertex
    {V L : Type*} [DecidableEq V] [Fintype L]
    (source target : L → V) (J : L → ℤ) (S : Finset V) (b : L)
    (hBridge : ¬ (source b ∈ S ↔ target b ∈ S))
    (hOther : ∀ e ≠ b, source e ∈ S ↔ target e ∈ S) (hCurrent : J b ≠ 0) :
    ∃ v ∈ S, wilsonCurrentDivergence source target J v ≠ 0 := by
  classical
  by_contra hNone
  push_neg at hNone
  have hZero : wilsonCurrentCutFlux source target J S = 0 := by
    rw [← wilson_current_cut_flux_eq_divergence_sum]
    exact Finset.sum_eq_zero hNone
  unfold wilsonCurrentCutFlux at hZero
  rw [Finset.sum_eq_single b] at hZero
  · apply hCurrent
    by_cases hSource : source b ∈ S
    · have hTarget : target b ∉ S := fun h => hBridge ⟨fun _ => h, fun _ => hSource⟩
      simpa [hSource, hTarget] using hZero
    · have hTarget : target b ∈ S := by
        by_contra h
        exact hBridge ⟨fun hs => (hSource hs).elim, fun ht => (h ht).elim⟩
      simpa [hSource, hTarget] using hZero
  · intro e _ he
    simp only [hOther e he, sub_self, zero_mul]
  · simp

/-- A nonzero power on the sole crossing edge forces a zero link
expectation in a measure invariant under all rotations on the cut side. -/
theorem wilson_current_cut_bridge_expectation_zero
    {V L : Type*} [DecidableEq V] [Fintype L]
    (source target : L → V) (J : L → ℤ) (S : Finset V) (b : L) (μ : Measure (L → Circle))
    (hBridge : ¬ (source b ∈ S ↔ target b ∈ S))
    (hOther : ∀ e ≠ b, source e ∈ S ↔ target e ∈ S) (hCurrent : J b ≠ 0)
    (hInvariant : ∀ v ∈ S, ∀ a : Circle, MeasurePreserving (wilsonCurrentRotate source target v a) μ μ) :
    (∫ U, (wilsonCurrentMonomial J U : ℂ) ∂μ) = 0 := by
  obtain ⟨v, hv, hCharged⟩ := wilson_current_cut_bridge_charged_vertex
    source target J S b hBridge hOther hCurrent
  exact wilson_current_gauge_expectation_zero source target J v μ (hInvariant v hv) hCharged

end Coelestis.QuantumFieldTheory
