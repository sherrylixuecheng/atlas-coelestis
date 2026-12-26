import Coelestis.QuantumInformation.PhaseKickbackExact
import Mathlib.Data.Matrix.Block

/-!
# Phase kickback through the controlled-`U^j` gate on register ⊗ system (QI-141)

**Theory.** In quantum phase estimation the controlled stage acts on system ⊗ counting
register by `|w⟩ ⊗ |j⟩ ↦ U^j|w⟩ ⊗ |j⟩`. Fed the product of an eigenvector `v`
(`U v = e^{2πi k/2ᵗ} v`, `k < 2ᵗ`) with the uniform register state `(1/√2ᵗ) Σ_j |j⟩` (the output
of the Hadamard layer), it returns the product of `v` with column `k` of the normalized Fourier
matrix: the phase is kicked back onto the register and the system is untouched. The inverse QFT
then reads `k` with probability `1` (QI-141.3).

**Setting and assumptions.** `U` is any complex square matrix on a finite index type `ι`;
unitarity is not needed for the identities. The joint space is `ι × Fin T` (system first). The
controlled stage is the block-diagonal matrix `controlledPow T U` with block `U^j` on register
value `j` (Mathlib `Matrix.blockDiagonal`). The eigen-equation is the hypothesis `hEig`.
Fourier conventions, `phaseColumn`, `prob` and `applyQFTinv` are those of QI-140 (csd-lean4).

**Proof sketch.** Block-diagonal action on a product state gives `ψ j · (U^j w)` on branch `j`;
QI-141.1 gives `U^j v = (√2ᵗ · F_{jk}) v`; cancel `√2ᵗ` against the uniform amplitude.

**Not covered.** Decomposing `controlledPow` into the `t` binary-controlled gates
`controlled-U^{2^m}`; unitarity; non-dyadic phases; superpositions of eigenvectors.

Catalogue id: QI-141 (proposed QI-141.5, QI-141.6). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open QuantumInfo
open scoped Matrix

/-- The controlled stage of phase estimation on system ⊗ register (system index first):
`|w⟩ ⊗ |j⟩ ↦ U^j |w⟩ ⊗ |j⟩`, the block-diagonal matrix with blocks `U^j`. -/
noncomputable def controlledPow {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ℕ)
    (U : Matrix ι ι ℂ) : Matrix (ι × Fin T) (ι × Fin T) ℂ :=
  Matrix.blockDiagonal (fun j : Fin T => U ^ (j : ℕ))

/-- The product state `w ⊗ ψ` of a system vector and a register vector. -/
def productState {ι : Type*} {T : ℕ} (w : ι → ℂ) (ψ : Fin T → ℂ) : ι × Fin T → ℂ :=
  fun p => w p.1 * ψ p.2

/-- The controlled stage acts on a product state branchwise: register value `j` carries
`ψ j · U^j w`. -/
theorem controlledPow_mulVec_productState {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (U : Matrix ι ι ℂ) (w : ι → ℂ) (ψ : Fin T → ℂ) :
    controlledPow T U *ᵥ productState w ψ = fun p => ψ p.2 * ((U ^ (p.2 : ℕ)) *ᵥ w) p.1 := by
  funext p
  obtain ⟨a, j⟩ := p
  simp only [controlledPow, productState, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply', ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => by ring)

/-- **Controlled phase kickback.** For an eigenvector `v` with `U v = e^{2πi k/2ᵗ} v`, `k < 2ᵗ`,
the controlled stage maps `v ⊗ (uniform register state)` to `v ⊗ (Fourier column k)`. -/
theorem controlledPow_kickback {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} {v : ι → ℂ} {t k : ℕ} (hk : k < 2 ^ t)
    (hEig : U *ᵥ v = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (2 : ℂ) ^ t) • v) :
    controlledPow (2 ^ t) U *ᵥ
        productState v (fun _ : Fin (2 ^ t) => (Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℂ)⁻¹)
      = productState v (fun j => phaseColumn (2 ^ t) ⟨k, hk⟩ j) := by
  have hsqrt : (Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.two_pow_pos t)))
  rw [controlledPow_mulVec_productState]
  funext p
  obtain ⟨a, j⟩ := p
  dsimp only
  rw [kickback_eq_phaseColumn hk hEig j]
  simp only [productState, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- **Controlled kickback with readout.** After the controlled stage the register factor of the
joint state is the Fourier column `k`, which the inverse QFT reads as `k` with probability `1`. -/
theorem controlledPow_kickback_readout {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} {v : ι → ℂ} {t k : ℕ} (hk : k < 2 ^ t)
    (hEig : U *ᵥ v = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (2 : ℂ) ^ t) • v) :
    ∃ ψ : EuclideanSpace ℂ (Fin (2 ^ t)),
      controlledPow (2 ^ t) U *ᵥ
          productState v (fun _ : Fin (2 ^ t) => (Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℂ)⁻¹)
        = productState v (fun j => ψ j) ∧
      prob (applyQFTinv (2 ^ t) ψ) ⟨k, hk⟩ = 1 :=
  ⟨phaseColumn (2 ^ t) ⟨k, hk⟩, controlledPow_kickback hk hEig,
    phase_estimation_exact (2 ^ t) ⟨k, hk⟩⟩

end Coelestis.QuantumInformation
