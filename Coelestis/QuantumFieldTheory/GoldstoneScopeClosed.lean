import Coelestis.QuantumFieldTheory.GoldstoneSpectralAtom
import Coelestis.QuantumFieldTheory.GoldstoneSoftExcitations

/-!
# QF-155 · Scope-closed Goldstone spectral atom and soft-excitation sum

This module assembles two conditional consequences. (1) For a finite measure
`μ` on nonnegative mass-square and a complex cross-spectral weight `w`, if
`s * w s` is integrable, its integral over every measurable set vanishes
(`hWard`), and the total pairing `∫ w` is nonzero (`hBroken`), then `μ` has a
positive atom at zero and `w 0 ≠ 0`. (2) Independently, for finite state
spaces `ι n` with positive excitation energies `E n i`, a pairing
`‖∑ q n i * a n i‖` eventually bounded below by `b > 0`, eventually bounded
order-parameter weight `∑ ‖a n i‖² ≤ M`, and energy-weighted charge sum
`∑ E n i * ‖q n i‖²` tending to zero, eventually some excitation with
`0 < E n i < δ` has nonzero joint weight, for every fixed `δ > 0`.

Proof sketch: (1) is `goldstone_massless_atom_of_nonzero_pairing` and (2) is
`goldstone_soft_excitations`.

The hypotheses supply the state, charge, spectral measure and sum rule. This
does not construct a QFT model or a conserved current, prove spontaneous
symmetry breaking, identify a relativistic pole, or give the
thermodynamic-limit Goldstone theorem. Catalogue: QF-155 (proposition
QF-155.1), scope-closed child of QF-11.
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
  refine ⟨goldstone_massless_atom_of_nonzero_pairing μ w hWeighted hWard hBroken, ?_⟩
  exact goldstone_soft_excitations E q a hb hE hpair hweight hsum hδ

end Coelestis.QuantumFieldTheory
