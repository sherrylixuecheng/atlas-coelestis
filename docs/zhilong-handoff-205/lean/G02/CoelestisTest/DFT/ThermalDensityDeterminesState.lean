import Coelestis.DFT.ThermalDensityDeterminesState
import Mathlib.Tactic.FinCases

/-!
# Tests for DF-14 · one mode

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

open QM.Finite Matrix

/-- One fermionic mode: the site occupation is Hermitian and equal potentials satisfy the
density hypothesis, so the hypotheses can hold together. -/
example (v : Fin 1 → ℝ) :
    let N : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => diagonal ![0, 1]
    ∀ (hN : ∀ i, (N i).IsHermitian),
      gibbsState (coupledHamiltonian_isHermitian isHermitian_zero hN v) 1 =
        gibbsState (coupledHamiltonian_isHermitian isHermitian_zero hN v) 1 := by
  intro N hN
  exact gibbsState_eq_of_expectations isHermitian_zero hN one_pos v v fun _ => rfl

/-- The occupation of one mode is Hermitian. -/
example : (diagonal ![0, 1] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end CoelestisTest.DFT
