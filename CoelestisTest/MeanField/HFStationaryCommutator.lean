import Coelestis.MeanField.HFStationaryCommutator

/-!
# Tests for MF-17 · Rotational first variations and the Fock commutator

1. **The hypotheses hold together with nonzero data**: core Hamiltonian `h = diag(1, 2)`,
   no two-electron integrals, occupied projector `P = diag(1, 0)`. The Fock matrix commutes with
   `Pᵀ`, so `hf_rotational_stationarity_iff` gives a vanishing first variation for the concrete
   real rotation generator `K = [[0, 1], [-1, 0]]`.
2. **Known answer**: with `V = 0` the Fock matrix is the core Hamiltonian.
-/

set_option autoImplicit false

namespace CoelestisTest.MeanField

open Coelestis.MeanField QM.ManyBody Matrix

private def hDiag : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
private def Pocc : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def Krot : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

private theorem hDiag_herm : hDiag.IsHermitian := Matrix.IsHermitian.ext fun i j => by
  fin_cases i <;> fin_cases j <;> simp [hDiag]

private theorem Pocc_herm : Pocc.IsHermitian := Matrix.IsHermitian.ext fun i j => by
  fin_cases i <;> fin_cases j <;> simp [Pocc]

-- Known answer: without two-electron integrals the Fock matrix is `h`.
private theorem fock_eq : fockMat hDiag 0 Pocc = hDiag := by
  ext a b
  simp [fockMat]

private theorem fock_comm : fockMat hDiag 0 Pocc * Poccᵀ = Poccᵀ * fockMat hDiag 0 Pocc := by
  rw [fock_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hDiag, Pocc, Matrix.mul_apply, Fin.sum_univ_two]

-- Test 1: the stationarity theorem applied to concrete nonzero data and a concrete generator.
example : (trace ((fockMat hDiag 0 Pocc)ᵀ * (Krot * Pocc - Pocc * Krot))).re = 0 :=
  (hf_rotational_stationarity_iff (P := Pocc) Pocc_herm hDiag 0 hDiag_herm isHermitian_zero).2
    fock_comm Krot (by ext i j; fin_cases i <;> fin_cases j <;> simp [Krot])

end CoelestisTest.MeanField
