import Coelestis.ChemicalEngineering.GraetzModalLimit

/-!
# CE-10 · Uniform spectral-gap tail for the downstream Graetz expansion

The proof specializes the already established tail theorem by deriving strict
positivity of each gap from a common positive lower bound.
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
  apply graetz_tail_zero a gap ha
  intro j
  exact lt_of_lt_of_le hδ (hg j)

end Coelestis.ChemicalEngineering
