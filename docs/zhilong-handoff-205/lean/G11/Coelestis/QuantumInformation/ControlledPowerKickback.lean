import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# QI-140 · The joint register-target state after controlled powers

The register-controlled power `Σ_x |x⟩⟨x| ⊗ U^x` is the block-diagonal matrix with blocks `U^x`.
It is the product of the `t` bit-controlled gates `U^(2^m)`, by binary expansion of `x`. On a
target eigenvector it leaves the target unchanged and multiplies the register amplitude at `x` by
`c^x`. For `c = exp (2 π i φ)` and uniform amplitudes this is the phase state used by the existing
readout theorems, so their input is derived from the circuit. Unitarity is not needed here.

Not covered: preparation of the uniform register, the inverse Fourier circuit, gate counts.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Σ_x |x⟩⟨x| ⊗ U^x`; the target index comes first, as in `Matrix.blockDiagonal`. -/
noncomputable def controlledPower (U : Matrix ι ι ℂ) (t : ℕ) :
    Matrix (ι × Fin (2 ^ t)) (ι × Fin (2 ^ t)) ℂ :=
  blockDiagonal fun x : Fin (2 ^ t) => U ^ (x : ℕ)

/-- The gate `U^(2^m)` controlled by bit `m` of the register. -/
noncomputable def bitControlledPower (U : Matrix ι ι ℂ) (t m : ℕ) :
    Matrix (ι × Fin (2 ^ t)) (ι × Fin (2 ^ t)) ℂ :=
  blockDiagonal fun x : Fin (2 ^ t) => U ^ (2 ^ m * ((x : ℕ).testBit m).toNat)

/-- The product of the first `m` bit-controlled gates. -/
noncomputable def controlledStages (U : Matrix ι ι ℂ) (t : ℕ) :
    ℕ → Matrix (ι × Fin (2 ^ t)) (ι × Fin (2 ^ t)) ℂ
  | 0 => 1
  | m + 1 => controlledStages U t m * bitControlledPower U t m

private lemma controlledStages_eq (U : Matrix ι ι ℂ) (t m : ℕ) :
    controlledStages U t m = blockDiagonal fun x : Fin (2 ^ t) => U ^ ((x : ℕ) % 2 ^ m) := by
  induction m with
  | zero =>
      have h : (fun x : Fin (2 ^ t) => U ^ ((x : ℕ) % 2 ^ 0)) = 1 := by
        ext x : 1
        rw [pow_zero, Nat.mod_one, pow_zero]
        rfl
      rw [h, Matrix.blockDiagonal_one]
      rfl
  | succ m ih =>
      rw [controlledStages, ih, bitControlledPower, ← Matrix.blockDiagonal_mul]
      congr 1
      ext x : 1
      rw [← pow_add, ← Nat.mod_two_pow_succ]

/-- The `t` bit-controlled gates compose to the register-controlled power. -/
theorem controlledStages_eq_controlledPower (U : Matrix ι ι ℂ) (t : ℕ) :
    controlledStages U t t = controlledPower U t := by
  rw [controlledStages_eq, controlledPower]
  congr 1
  ext x : 1
  rw [Nat.mod_eq_of_lt x.isLt]

private lemma pow_eigenvector {U : Matrix ι ι ℂ} {v : ι → ℂ} {c : ℂ} (hEig : U *ᵥ v = c • v)
    (x : ℕ) : (U ^ x) *ᵥ v = c ^ x • v := by
  induction x with
  | zero => simp
  | succ x ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hEig, Matrix.mulVec_smul, ih, smul_smul,
      pow_succ, mul_comm]

/-- Joint phase kickback: the output is a product of the unchanged eigenvector and the
phase-modulated register. -/
theorem controlledPower_kickback {U : Matrix ι ι ℂ} {v : ι → ℂ} {c : ℂ} (hEig : U *ᵥ v = c • v)
    {t : ℕ} (amp : Fin (2 ^ t) → ℂ) :
    controlledPower U t *ᵥ (fun q => v q.1 * amp q.2) =
      fun q => v q.1 * (c ^ (q.2 : ℕ) * amp q.2) := by
  ext ⟨i, x⟩
  have hBlock := congrFun (pow_eigenvector hEig (x : ℕ)) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hBlock
  simp only [controlledPower, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  calc ∑ j, (U ^ (x : ℕ)) i j * (v j * amp x)
      = (∑ j, (U ^ (x : ℕ)) i j * v j) * amp x := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    _ = v i * (c ^ (x : ℕ) * amp x) := by rw [hBlock]; ring

end Coelestis.QuantumInformation
