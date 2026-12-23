import Coelestis.QuantumDynamics.EgorovShear

/-!
# Tests for the finite three-point Egorov shear (QD-14)

The chirp is unitary on a nontrivial configuration space. The first Weyl
shift has entry 1 from position 0 to 1. Its Heisenberg evolution has
entry χ(2) there, which differs from 1.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics.EgorovShearTest

open scoped BigOperators Matrix

example : (shearChirp (n := 3))ᴴ * shearChirp = 1 :=
  shearChirp_unitary.1

private noncomputable def firstShift : ZMod 3 × ZMod 3 → ℂ :=
  Pi.single (1, 0) 1

private theorem firstShift_quantization :
    shearWeylQuantization firstShift = shearWeylMode 1 0 := by
  classical
  rw [shearWeylQuantization, Finset.sum_eq_single (1, 0)]
  · simp [firstShift]
  · intro k _ hk
    simp [firstShift, Pi.single_eq_of_ne hk]
  · simp

example : shearWeylQuantization firstShift 1 0 = 1 := by
  rw [firstShift_quantization]
  simp [shearWeylMode]

private theorem firstShift_evolved :
    ((shearChirp (n := 3))ᴴ * shearWeylQuantization firstShift * shearChirp :
      Matrix (ZMod 3) (ZMod 3) ℂ) 1 0 =
      ZMod.stdAddChar (2 : ZMod 3) := by
  rw [firstShift_quantization, shearChirp, Matrix.mul_diagonal,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul]
  simp only [shearWeylMode, zero_add, ite_true, one_pow, mul_one, add_zero,
    AddChar.map_zero_eq_one, Pi.star_apply, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  calc
    star (ZMod.stdAddChar (1 : ZMod 3)) = ZMod.stdAddChar (-1 : ZMod 3) := by
      rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
      exact (Circle.coe_inv_eq_conj _).symm
    _ = ZMod.stdAddChar (2 : ZMod 3) :=
      congrArg (fun x : ZMod 3 => ZMod.stdAddChar x) (by decide)

example : ZMod.stdAddChar (2 : ZMod 3) ≠ 1 := by
  intro h
  have h' := ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm)
  exact (by decide : (2 : ZMod 3) ≠ 0) h'

/-- Egorov covariance on the first Weyl shift: the quantization of the pulled-back
classical symbol has the same entry `χ(2)` as the direct Heisenberg evolution. -/
example :
    shearWeylQuantization (shearFourierPullback firstShift) 1 0 =
      ZMod.stdAddChar (2 : ZMod 3) := by
  rw [← egorov_finite_shear]
  exact firstShift_evolved

/-- The classical side: shifting the momentum by `2q` evaluates the pulled-back symbol. -/
example (q p : ZMod 3) :
    shearFourierSymbol firstShift q (p + 2 * q) =
      shearFourierSymbol (shearFourierPullback firstShift) q p :=
  shearFourierSymbol_pullback firstShift q p

end Coelestis.QuantumDynamics.EgorovShearTest
