import Coelestis.DFT.ConstrainedSearchRealComplex

/-!
# Tests for DF-04 · real and complex constrained searches

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

/-- The lower bound applies to every real uniform state. -/
example (φ : Fin 3 → ℝ) (hDens : ∀ i, φ i ^ 2 = 1 / 3) :
    -(2 / 3 : ℝ) ≤ frustratedEnergy (fun i => (φ i : ℂ)) :=
  real_uniform_energy_ge φ hDens

/-- Known value: a state on one site has zero energy. -/
example : frustratedEnergy ![1, 0, 0] = 0 := by
  rw [frustratedEnergy_eq]
  simp

end CoelestisTest.DFT
