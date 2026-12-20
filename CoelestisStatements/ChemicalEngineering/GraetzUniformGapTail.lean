import Mathlib

/-!
# CE-10 · Uniform spectral-gap tail for the downstream Graetz expansion

This is a restricted consequence of the countable-mode tail statement. If every
higher-mode gap is bounded below by one fixed positive number, then the same
absolutely summable amplitudes have a vanishing downstream tail. The full
Graetz spectrum and the physical derivation of the modal expansion remain outside
this statement.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.ChemicalEngineering

/-- A uniform positive spectral gap implies decay of the absolutely summable
higher-mode tail in the downstream coordinate. -/
theorem graetz_tail_zero_of_uniform_gap (a gap : ℕ → ℝ) (δ : ℝ)
    (ha : Summable a) (hδ : 0 < δ) (hg : ∀ j, δ ≤ gap j) :
    Tendsto (fun z : ℝ => ∑' j, a j * Real.exp (-(gap j * z))) atTop (𝓝 0) := by
  sorry

end Coelestis.ChemicalEngineering
