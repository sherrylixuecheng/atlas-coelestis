import Coelestis.QuantumFieldTheory.SchwingerDiracSpinBlocks

set_option autoImplicit false

open Matrix Complex Polynomial

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

-- The two coordinate pairs evolve independently, with the same entries.
example : schwingerDiracSpinDirectSum 2 3 *ᵥ ![(1 : ℂ), 0, 0, 1] = ![2, 3, 3, -2] := by
  funext i
  fin_cases i <;> norm_num [schwingerDiracSpinDirectSum, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]

-- Nonzero mass and transverse momentum give two distinct twofold energy roots.
example :
    rootMultiplicity 13 (schwingerDiracFourHamiltonian 3 4 0 12).charpoly = 2 ∧
      rootMultiplicity (-13) (schwingerDiracFourHamiltonian 3 4 0 12).charpoly = 2 := by
  have hRoot : Real.sqrt ((12 : ℝ) ^ 2 + (3 ^ 2 + 4 ^ 2 + 0 ^ 2)) = 13 := by
    rw [show (12 : ℝ) ^ 2 + (3 ^ 2 + 4 ^ 2 + 0 ^ 2) = 13 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h := schwinger_dirac_energy_multiplicity_two 3 4 0 12 (by norm_num)
  dsimp only at h
  simpa only [hRoot, Complex.ofReal_ofNat] using h

end CoelestisTest.QuantumFieldTheory
