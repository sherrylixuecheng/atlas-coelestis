import Coelestis.Response.RamseyShielding
import CoelestisTest.Response.Polarizability

/-!
# Tests for RS-13

The ground level is zero and the excited level has energy four. The transition elements
in the ground-state row are `i` and `2i`, and the direct matrix is five times the identity.
The conjugate excited-state column gives a real numerator of two, hence the paramagnetic
term is minus one and the total is four.
-/

namespace Coelestis.Response.Test

open Matrix FQChem.StatePrep.PerturbationTheory

private noncomputable def directShielding : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal (fun _ => 5)

private theorem directShielding_hermitian : directShielding.IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [directShielding]
  · simp [directShielding, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]

private theorem known_answer :
    ramseyShielding (twoLevelEnergies 4) (twoLevelDipole Complex.I 0)
      (twoLevelDipole (2 * Complex.I) 0) directShielding 0 = 4 := by
  have hstates : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  norm_num [ramseyShielding, hstates, directShielding, twoLevelEnergies, twoLevelDipole,
    Complex.mul_re, Complex.mul_im]

example :
    let A := twoLevelDipole Complex.I 0
    let B := twoLevelDipole (2 * Complex.I) 0
    directShielding 0 0 + (∑ n, A 0 n * firstResponse (twoLevelEnergies 4) B 0 n) +
      (∑ n, B 0 n * firstResponse (twoLevelEnergies 4) A 0 n) = 4 := by
  simpa only [known_answer, Complex.ofReal_ofNat] using
    ramsey_mixedEnergy_coefficient (twoLevelEnergies 4)
      (twoLevelDipole Complex.I 0) (twoLevelDipole (2 * Complex.I) 0) directShielding 0
      (twoLevel_ground (by norm_num : (0 : ℝ) < 4)) (twoLevel_hermitian _ 0)
      (twoLevel_hermitian _ 0) directShielding_hermitian

end Coelestis.Response.Test
