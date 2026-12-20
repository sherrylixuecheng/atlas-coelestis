import Coelestis.QuantumFieldTheory.GoldstoneSpectralAtom
set_option autoImplicit false
open Complex MeasureTheory Set
open scoped NNReal
namespace Coelestis.QuantumFieldTheory
/-- Human reference: Goldstone's massless-mode conclusion appears in
J. Goldstone, A. Salam and S. Weinberg, Phys. Rev. 127 (1962), 965,
https://doi.org/10.1103/PhysRev.127.965.  The formal statement below is the
explicit spectral-measure consequence under its displayed Ward hypotheses. -/
theorem qf11_goldstone_parent {μ : Measure ℝ≥0} [IsFiniteMeasure μ] {w : ℝ≥0 → ℂ} (hWeighted : Integrable (fun s : ℝ≥0 => ((s : ℝ) : ℂ) * w s) μ) (hWard : ∀ A : Set ℝ≥0, MeasurableSet A → (∫ s in A, ((s : ℝ) : ℂ) * w s ∂μ) = 0) (hBroken : (∫ s, w s ∂μ) ≠ 0) : 0 < μ {0} ∧ w 0 ≠ 0 := goldstone_massless_atom_of_nonzero_pairing μ w hWeighted hWard hBroken
end Coelestis.QuantumFieldTheory
