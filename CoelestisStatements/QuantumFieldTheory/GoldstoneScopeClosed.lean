import CoelestisStatements.QuantumFieldTheory.GoldstoneSpectralAtom
import CoelestisStatements.QuantumFieldTheory.GoldstoneSoftExcitations

/-!
# QF-155 · Scope-closed spectral atom and soft-excitation assembly (part of QF-11)

This entry assembles two conditional consequences.  A finite spectral measure
on mass-square with an explicit Ward-weighted integral condition and a nonzero
vacuum pairing has a positive atom at zero.  Independently, finite state spaces
with positive excitation energies, a persistent charge--order-parameter pairing,
bounded order-parameter weight, and a vanishing energy-weighted charge sum have
eventually visible joint excitations below every fixed positive threshold.
The hypotheses supply the state, charge, spectral measure, and sum rule.  This
does not construct a QFT model, a conserved current, spontaneous symmetry
breaking, or a thermodynamic-limit Goldstone theorem.
-/

set_option autoImplicit false

open Complex MeasureTheory Set
open Filter Topology
open scoped NNReal

namespace Coelestis.QuantumFieldTheory

theorem goldstone_scope_closed
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (w : ℝ≥0 → ℂ)
    (hWeighted : Integrable (fun s : ℝ≥0 => ((s : ℝ) : ℂ) * w s) μ)
    (hWard : ∀ A : Set ℝ≥0, MeasurableSet A →
      (∫ s in A, ((s : ℝ) : ℂ) * w s ∂μ) = 0)
    (hBroken : (∫ s, w s ∂μ) ≠ 0)
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (E : ∀ n, ι n → ℝ) (q a : ∀ n, ι n → ℂ) {b M : ℝ}
    (hb : 0 < b) (hE : ∀ n i, 0 < E n i)
    (hpair : ∀ᶠ n in atTop, b ≤ ‖∑ i, q n i * a n i‖)
    (hweight : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hsum : Tendsto (fun n => ∑ i, E n i * ‖q n i‖ ^ 2) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    (0 < μ {0} ∧ w 0 ≠ 0) ∧
      (∀ᶠ n in atTop, ∃ i, 0 < E n i ∧ E n i < δ ∧ q n i * a n i ≠ 0) := by
  sorry

end Coelestis.QuantumFieldTheory
