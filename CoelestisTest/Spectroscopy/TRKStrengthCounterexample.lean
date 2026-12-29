import Coelestis.Spectroscopy.TRKStrengthCounterexample

/-!
# Tests for the SP-06 two-level strength counterexample

An explicit real symmetric matrix witnesses the retained hypotheses at coupling 2.
The native strength then gives 8 for the upward transition.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy.Test

open Matrix Coelestis.Response

private def energies : Fin 2 → ℝ := ![0, 1]

private def position : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 2, 0]

example : position.IsHermitian ∧ IsSimpleGround energies 0 ∧ position 1 0 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [position, conjTranspose_apply]
  · intro n hn
    fin_cases n
    · exact absurd rfl hn
    · simp [energies]
  · norm_num [position]

example : oscillatorStrength 1 1 energies position 0 1 = 8 := by
  norm_num [oscillatorStrength, energies, position, Complex.normSq_apply]

end Coelestis.Spectroscopy.Test
