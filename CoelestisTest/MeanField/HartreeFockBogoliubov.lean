import Coelestis.MeanField.HartreeFockBogoliubov
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# MF-11 tests

A pair of orbitals with half occupation and skew pairing of amplitude one half gives a
Hermitian generalized density that is a projection. Its normal density is not idempotent.
The doubled density of the unpaired vacuum tests the particle–hole block convention.
-/

namespace Coelestis.MeanField

open Matrix

private noncomputable def halfDensity : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, 0; 0, 1 / 2]

private noncomputable def halfPairing : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 / 2; -(1 / 2), 0]

private theorem halfDensity_hermitian : halfDensity.IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [halfDensity, conjTranspose_apply]

private theorem halfPairing_skew : halfPairingᵀ = -halfPairing := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [halfPairing, transpose_apply]

private theorem halfPairing_ne_zero : halfPairing ≠ 0 := by
  intro h
  have hEntry := congrFun (congrFun h 0) 1
  norm_num [halfPairing] at hEntry

example :
    (hfbDensity halfDensity halfPairing).IsHermitian ∧
      hfbDensity halfDensity halfPairing * hfbDensity halfDensity halfPairing =
        hfbDensity halfDensity halfPairing ∧
      halfDensity * halfDensity ≠ halfDensity := by
  have h := (hfbDensity_projection_iff halfDensity halfPairing
    halfDensity_hermitian halfPairing_skew).mpr (by
      constructor <;> (ext i j; fin_cases i <;> fin_cases j) <;>
        norm_num [halfDensity, halfPairing, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.add_apply,
          Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.transpose_apply, map_ofNat])
  refine ⟨h.1, h.2, ?_⟩
  exact fun hIdem => halfPairing_ne_zero
    ((hfb_normal_idempotent_iff_no_pairing halfDensity halfPairing
      halfDensity_hermitian halfPairing_skew h.2).mp hIdem)

example :
    hfbDensity (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = fromBlocks 0 0 0 1 := by
  simp [hfbDensity]

end Coelestis.MeanField
