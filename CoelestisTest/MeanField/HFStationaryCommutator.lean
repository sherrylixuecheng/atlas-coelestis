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

/-!
## Tests for MF-17 · Hartree–Fock energy derivative along unitary rotations

1. **Non-vacuity**: core Hamiltonian `h = diag(1, 2)`, no two-electron integrals, occupied
   projector `P = diag(1, 0)`. The Fock matrix commutes with `Pᵀ`, so `hf_rotation_stationary_iff`
   gives a vanishing energy derivative along the concrete rotation `K = [[0, 1], [-1, 0]]`.
2. **Known answer**: with `h = [[0, 1], [1, 0]]`, `V = 0`, `P = diag(1, 0)` and the same `K`,
   `P(t)` is the projector onto `(cos t, −sin t)`, so `E(t) = 2 Re γ₀₁ = −sin 2t` and the
   derivative at `0` is `−2`.
3. **Known answer**: the rotation starts at `P`.

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace CoelestisTest.MeanField.MF17Rotation

open Coelestis.MeanField QM.ManyBody Matrix

private def hDiag : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
private def hOff : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def Pocc : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def Krot : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

private theorem hDiag_herm : hDiag.IsHermitian := Matrix.IsHermitian.ext fun i j => by
  fin_cases i <;> fin_cases j <;> simp [hDiag]

private theorem Pocc_herm : Pocc.IsHermitian := Matrix.IsHermitian.ext fun i j => by
  fin_cases i <;> fin_cases j <;> simp [Pocc]

private theorem fock_eq : fockMat hDiag 0 Pocc = hDiag := by
  ext a b
  simp [fockMat]

private theorem fockOff_eq : fockMat hOff 0 Pocc = hOff := by
  ext a b
  simp [fockMat]

private theorem fock_comm : fockMat hDiag 0 Pocc * Poccᵀ = Poccᵀ * fockMat hDiag 0 Pocc := by
  rw [fock_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hDiag, Pocc, Matrix.mul_apply, Fin.sum_univ_two]

-- Test 1: a concrete stationary density, with a nonzero skew-adjoint generator.
example : HasDerivAt (fun t : ℝ => hfEnergy hDiag 0 (unitaryRotatedDensity Krot Pocc t)) 0 0 :=
  (hf_rotation_stationary_iff (P := Pocc) Pocc_herm hDiag 0 hDiag_herm isHermitian_zero).2
    fock_comm Krot (by ext i j; fin_cases i <;> fin_cases j <;> simp [Krot])

-- Test 2: a non-stationary density with a known slope `−2`.
example : HasDerivAt (fun t : ℝ => hfEnergy hOff 0 (unitaryRotatedDensity Krot Pocc t)) (-2) 0 := by
  have hd := hfEnergy_unitaryRotatedDensity_hasDerivAt hOff 0 Krot Pocc
  rw [fockOff_eq] at hd
  convert hd using 1
  norm_num [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, hOff, Krot, Pocc]

-- Test 3: the curve starts at the given density.
example : unitaryRotatedDensity Krot Pocc 0 = Pocc := unitaryRotatedDensity_zero Krot Pocc

end CoelestisTest.MeanField.MF17Rotation
