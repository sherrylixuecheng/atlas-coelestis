import Coelestis.AMOPhysics.StirapDarkState

/-!
# Tests for AM-38

A nonzero pair of simultaneous couplings gives the dark vector `(4/5, 0, −3/5)`
even at nonzero one-photon detuning. At zero detuning the same couplings give
the bright energies `±5/2`, and separated endpoints recover the two bare states.
-/

namespace Coelestis.AMOPhysics.Test

open Matrix

example : ∃ pump stokes : ℝ, 0 < pump ^ 2 + stokes ^ 2 := ⟨3, 4, by norm_num⟩

example :
    stirapDark 3 4 = ![(4 : ℂ) / 5, 0, -(3 : ℂ) / 5] ∧
    stirapHamiltonian 7 3 4 *ᵥ stirapDark 3 4 = 0 := by
  refine ⟨?_, (stirap_dark_state 7 3 4 (by norm_num)).1⟩
  have h : √((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [stirapDark, h]

example (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - stirapHamiltonian 0 3 4).det =
      z * (z - 5 / 2) * (z + 5 / 2) := by
  rw [stirap_characteristic]
  simp
  ring

example : stirapDark 0 4 = ![1, 0, 0] ∧ stirapDark 3 0 = ![0, 0, -1] :=
  stirap_dark_endpoints 3 4 (by norm_num) (by norm_num)

end Coelestis.AMOPhysics.Test
