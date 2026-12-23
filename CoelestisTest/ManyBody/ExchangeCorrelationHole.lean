import Coelestis.ManyBody.ExchangeCorrelationHole
import QM.ManyBody.ModeRotation

set_option autoImplicit false

/-!
# Tests for the exchange–correlation hole sum rule

Known answer (independent of the theorems): by the Pauli principle the pair density vanishes in
a single spin orbital, `P(i, i) = 0` (antisymmetry of `D`), so the on-top hole in the reference
orbital is `n_xc(i, i) = −n_i`.

Non-vacuity: the occupation-number state `|{0}⟩` on two spin orbitals is a one-particle state
(`isNState_single`) with `n_0 = 1 ≠ 0` (`rdm1_single`), so every hypothesis of `xcHole_sum`
holds; the theorem gives `∑_j n_xc(0, j) = −1`.
-/

namespace Coelestis.ManyBody.Test.ExchangeCorrelationHole

open QM.ManyBody Matrix Coelestis.ManyBody

/-- Known answer: Pauli exclusion, `P(i, i) = 0`, hence `n_xc(i, i) = −n_i` when `n_i ≠ 0`. -/
example {M : ℕ} (Ψ : Fock M) (i : Fin M) : pairDensity Ψ i i = 0 := by
  have h := rdm2_swap_left Ψ i i (i, i)
  unfold pairDensity
  linear_combination h / 2

/-- Non-vacuity of `xcHole_sum`: the one-particle state `|{0}⟩` on two spin orbitals. -/
example : ∑ j, xcHole (EuclideanSpace.single ({0} : Finset (Fin 2)) 1) 0 j = -1 :=
  xcHole_sum (isNState_single ({0} : Finset (Fin 2))) 0 (by rw [rdm1_single]; simp)

end Coelestis.ManyBody.Test.ExchangeCorrelationHole
