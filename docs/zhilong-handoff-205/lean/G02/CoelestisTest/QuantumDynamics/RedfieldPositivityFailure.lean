import Coelestis.QuantumDynamics.RedfieldPositivityFailure
import Mathlib.Tactic.FinCases

/-!
# Tests for QD-12 · hypotheses and the expectation in the orthogonal state

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics

open Coelestis.QuantumDynamics

open Matrix

/-- The coupling is Hermitian, as QD-12 requires. -/
example : thermalCouplingᴴ = thermalCoupling := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thermalCoupling, conjTranspose_apply]

/-- The generator output has zero trace. -/
example : (redfieldTerm thermalCoupling thermalIntegrated tiltedPureState).trace = 0 := by
  rw [redfieldTerm_tilted]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- The rate into the orthogonal state `(-4/5, 3/5)` is `-14/625`. -/
example : ![(-4 / 5 : ℂ), 3 / 5] ⬝ᵥ
    (redfieldTerm thermalCoupling thermalIntegrated tiltedPureState *ᵥ ![-4 / 5, 3 / 5]) =
      -14 / 625 := by
  rw [redfieldTerm_tilted]
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  norm_num

end CoelestisTest.QuantumDynamics
