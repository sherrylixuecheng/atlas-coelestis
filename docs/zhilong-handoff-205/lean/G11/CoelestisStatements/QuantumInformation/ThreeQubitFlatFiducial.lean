import AsymptoticMagic.PauliGroup

import Mathlib.Tactic

/-!
# QI-58 · A three-qubit state with sixty-three equal Pauli overlaps

The unnormalized state with amplitude `-1 + 2 i` at the zero string and `1` elsewhere has squared
norm `12`, and every nontrivial Pauli overlap has squared modulus `16`. After normalization all
squared overlaps are `1/9` and the fourth moment is `1 + 63/81 = 16/9 = 2·8/9`, so the uniform gap
of QI-58 is false for three qubits. The overlap is a sum of eight Gaussian integers; the finite
check is done on integer data with the kernel and then transported to `ℂ`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open AsymptoticMagic

/-- Real part of the integer amplitude. -/
def flatRe (x : F2 3) : ℤ := if x = 0 then -1 else 1

/-- Imaginary part of the integer amplitude. -/
def flatIm (x : F2 3) : ℤ := if x = 0 then 2 else 0

/-- The unnormalized three-qubit state. -/
noncomputable def flatFiducial : QState 3 :=
  fun x => (flatRe x : ℂ) + (flatIm x : ℂ) * Complex.I

/-- The squared norm is twelve. -/
theorem flatFiducial_norm : innerProd flatFiducial flatFiducial = 12 := by
  sorry

/-- Every nontrivial Pauli overlap has squared modulus sixteen. -/
theorem flatFiducial_overlap {p : PauliIdx 3} (hp : p ≠ 0) :
    Complex.normSq (innerProd flatFiducial (pauliApply p flatFiducial)) = 16 := by
  sorry

/-- The normalized fourth moment equals the Welch value `16/9`; stated without square roots. -/
theorem flatFiducial_moment :
    (∑ p : PauliIdx 3,
      (Complex.normSq (innerProd flatFiducial (pauliApply p flatFiducial)) / 12 ^ 2) ^ 2) =
        2 * 8 / (8 + 1) := by
  sorry

end Coelestis.QuantumInformation
