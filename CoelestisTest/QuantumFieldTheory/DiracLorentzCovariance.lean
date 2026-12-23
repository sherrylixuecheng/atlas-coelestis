import Coelestis.QuantumFieldTheory.DiracLorentzCovariance

/-! Witnesses and known-answer checks for `DiracLorentzCovariance` (QF-89). -/

set_option autoImplicit false

open Matrix MatrixGroups Module
open Fermion Fermion.Dirac
open scoped Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- Witness: the Dirac-equation hypothesis holds with a nonzero amplitude
(massless spinor at zero momentum, first chiral basis vector). -/
example : chiralBasis 0 ≠ 0 ∧ gammaMatrix 0 (chiralBasis 0) = ((0 : ℝ) : ℂ) • chiralBasis 0 :=
  ⟨chiralBasis.ne_zero 0, by simp⟩

/-- Known answer: the plane wave equals its amplitude at the origin. -/
example (p : Lorentz.Vector) (u : Dirac) : diracPlaneWave p u 0 = u := by
  simp [diracPlaneWave]

/-- Known answer: the spinor matrix of the identity element is the identity block matrix. -/
example : (fromBlocks (1 : SL(2, ℂ)).1 0 0 ((1 : SL(2, ℂ)).1⁻¹)ᴴ).submatrix
      (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm = 1 := by
  rw [← dirac_rep_toMatrix, map_one, LinearMap.toMatrix_one]

/-- The covariance theorem applied to the witness above. -/
example (A : SL(2, ℂ)) :
    gammaMatrix (Lorentz.SL2C.toLorentzGroup A • 0) (Dirac.rep A (chiralBasis 0)) =
      ((0 : ℝ) : ℂ) • Dirac.rep A (chiralBasis 0) :=
  dirac_amplitude_lorentz_covariant A 0 0 (chiralBasis 0) (by simp)

/-- Known answer for a non-identity element: the central element `−1 ∈ SL(2, ℂ)` (a `2π`
rotation) acts on Dirac spinors as `−1`. -/
example : LinearMap.toMatrix chiralBasis chiralBasis (Dirac.rep (-1 : SL(2, ℂ))) = -1 := by
  rw [dirac_rep_toMatrix]
  have h1 : (-1 : SL(2, ℂ)).1 = (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  have hinv : (-1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = -1 := Matrix.inv_eq_left_inv (by simp)
  have hb : fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (-1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    rw [← fromBlocks_one, fromBlocks_neg, neg_zero]
  rw [h1, hinv, conjTranspose_neg, conjTranspose_one, hb]
  ext i j
  simp [Matrix.one_apply]

end Coelestis.QuantumFieldTheory
