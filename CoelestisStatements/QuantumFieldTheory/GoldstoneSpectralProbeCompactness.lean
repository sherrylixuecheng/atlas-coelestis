import CoelestisStatements.QuantumFieldTheory.GoldstoneWeakSpectralAtom
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# QF-11 · Subsequence convergence of the Goldstone energy probes

A uniform eventual bound on total finite-volume field strength gives a
subsequence and a finite positive measure reproducing the limits of all
Goldstone cutoff integrals. These probes vanish from energy two onward, so
the proof replaces energies above two by two and applies compactness on
the resulting energy interval. The conclusion concerns these infrared
probes. Full weak convergence of the original spectra would require
control of weight escaping to infinite energy.

Catalogue parent: QF-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- A bounded field strength ensures convergence for every Goldstone probe
along a common strictly increasing subsequence. -/
theorem goldstone_spectral_probe_subsequence {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (E : ∀ n, ι n → ℝ≥0) (a : ∀ n, ι n → ℂ) {M : ℝ}
    (hField : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M) :
    ∃ (φ : ℕ → ℕ) (μ : FiniteMeasure ℝ≥0), StrictMono φ ∧
      ∀ k : ℕ, Tendsto
        (fun n => ∑ i, goldstoneSoftCutoff k (E (φ n) i) * ‖a (φ n) i‖ ^ 2)
        atTop (𝓝 (∫ x, goldstoneSoftCutoff k x ∂(μ : Measure ℝ≥0))) := by
  sorry

end Coelestis.QuantumFieldTheory
