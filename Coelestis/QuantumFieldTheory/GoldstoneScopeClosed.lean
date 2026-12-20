import Coelestis.QuantumFieldTheory.GoldstoneSpectralAtom
import Coelestis.QuantumFieldTheory.GoldstoneSoftExcitations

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
