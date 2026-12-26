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

/-- The `t` bit-controlled gates compose to the register-controlled power. -/
theorem controlledStages_eq_controlledPower (U : Matrix ι ι ℂ) (t : ℕ) :
    controlledStages U t t = controlledPower U t := by
  sorry

/-- Joint phase kickback: the output is a product of the unchanged eigenvector and the
phase-modulated register. -/
theorem controlledPower_kickback {U : Matrix ι ι ℂ} {v : ι → ℂ} {c : ℂ} (hEig : U *ᵥ v = c • v)
    {t : ℕ} (amp : Fin (2 ^ t) → ℂ) :
    controlledPower U t *ᵥ (fun q => v q.1 * amp q.2) =
      fun q => v q.1 * (c ^ (q.2 : ℕ) * amp q.2) := by
  sorry

end Coelestis.QuantumInformation
