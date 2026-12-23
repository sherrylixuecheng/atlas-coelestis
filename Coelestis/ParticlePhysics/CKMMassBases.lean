import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# PP-29 · CKM matrix from unitary mass bases

Write the up- and down-type left-handed weak-basis vectors as U u and D d,
where u and d are mass-basis columns and U and D are unitary. With a
flavor-diagonal weak-basis current, rotating both columns gives the coefficient
U†D in the charged current. Its unitarity follows from that of the two bases.
The rotations are input from mass diagonalization, whose existence is not at issue.
-/

namespace Coelestis.ParticlePhysics

open Matrix
open scoped Matrix

/-- Relative left-handed flavor rotation from down-type to up-type mass coordinates. -/
def ckmFromMassBases {n : Type*} [Fintype n] (U D : Matrix n n ℂ) : Matrix n n ℂ :=
  Uᴴ * D

/-- The charged-current mixing coefficient is unitary when the mass bases are unitary. -/
theorem ckm_from_mass_bases_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U D : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (hD : D ∈ unitaryGroup n ℂ) :
    ckmFromMassBases U D ∈ unitaryGroup n ℂ := by
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hDD : D * Dᴴ = 1 := mem_unitaryGroup_iff.mp hD
  apply mem_unitaryGroup_iff.mpr
  change (Uᴴ * D) * (Uᴴ * D)ᴴ = 1
  rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc Uᴴ D,
    ← mul_assoc D Dᴴ U, hDD, one_mul, hUU]

/-- Rotating both weak-basis columns inserts the CKM coefficient between the mass columns. -/
theorem ckm_charged_current {n : Type*} [Fintype n]
    (U D : Matrix n n ℂ) (u d : Matrix n (Fin 1) ℂ) :
    (U * u)ᴴ * (D * d) = uᴴ * (ckmFromMassBases U D * d) := by
  simp only [ckmFromMassBases, conjTranspose_mul, Matrix.mul_assoc]

end Coelestis.ParticlePhysics
