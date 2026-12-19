import Coelestis.QuantumFieldTheory.DiracLorentzCovariance

/-! Witnesses and known-answer checks for `DiracLorentzCovariance` (QF-141). -/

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

end Coelestis.QuantumFieldTheory
