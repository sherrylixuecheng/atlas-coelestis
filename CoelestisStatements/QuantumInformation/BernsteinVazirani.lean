import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Fin

/-!
# QI-21 · Bernstein–Vazirani algorithm (statement)

**Theory.** An oracle evaluates `f(x) = s · x mod 2` for an unknown `s ∈ {0,1}ⁿ`. A single
query in the circuit `H^⊗n U_f H^⊗n` applied to `|0…0⟩` produces exactly the basis state
`|s⟩`, so a computational-basis measurement returns `s` with probability `1`.

**Setting.** `n` qubits; bit strings are `Fin n → ZMod 2` and the computational basis of
`(ℂ²)^⊗n` is indexed by them, so states are vectors `(Fin n → ZMod 2) → ℂ` and gates are
matrices over that index type. The dot product is Mathlib's `dotProduct` in `ZMod 2`. The
sign `(−1)^b` of a bit is `bvSign b`. The Walsh–Hadamard gate `H^⊗n` is defined by its
entries `(−1)^{x·y}/√2ⁿ`; the phase oracle is the diagonal matrix with entries `(−1)^{f(x)}`.
The standard bit oracle `U_f |x⟩|b⟩ = |x⟩|b ⊕ f(x)⟩` on `n + 1` qubits is also modelled
(index type `(Fin n → ZMod 2) × ZMod 2`), and phase kickback with the ancilla in
`|−⟩ = (|0⟩ − |1⟩)/√2` reduces it to the phase oracle.

**Results.**
* `bv_sum_sign_dotProduct`: `∑ₓ (−1)^{t·x} = 2ⁿ [t = 0]` (character orthogonality on
  `(ZMod 2)ⁿ`).
* `bvHadamard_mul_self`, `bvHadamard_mem_unitaryGroup`: `H^⊗n` is its own inverse and unitary.
* `bernsteinVazirani_phase`: `H^⊗n O_f H^⊗n |0…0⟩ = |s⟩` for the phase oracle of `f = s · _`.
* `bernsteinVazirani_phase_prob`: the probability of outcome `y` is `1` if `y = s`, else `0`.
* `bvStandardOracle_ket`, `bvStandardOracle_kickback`: `U_f` acts as `|x,b⟩ ↦ |x,b+f x⟩`, and
  `U_f (ψ ⊗ |−⟩) = (O_f ψ) ⊗ |−⟩` for every `f` and `ψ`.
* `bernsteinVazirani_standard`, `bernsteinVazirani_standard_prob`: with the standard oracle and
  an ancilla in `|−⟩`, `(H^⊗n ⊗ 1) U_f (H^⊗n ⊗ 1) |0…0⟩|−⟩ = |s⟩|−⟩`, and measuring the first
  `n` qubits gives `s` with probability `1`.

**Not covered.** The recursive Fourier sampling problem and the quantum–classical query
separation of the same paper; classical lower bounds; noise. The ancilla is prepared in
`|−⟩` directly (the usual `X` then `H` on `|0⟩` is not modelled separately).

**Proof sketch.** For `t ≠ 0` pick `i` with `tᵢ = 1`; the translation `x ↦ x + eᵢ` flips the
sign of `(−1)^{t·x}`, so the sum equals its negative and vanishes. Then
`(H O_f H |0⟩)_y = 2⁻ⁿ ∑ₓ (−1)^{(y+s)·x} = [y = s]`. Phase kickback is the identity
`(−1)^{b + f x} = (−1)^{f x} (−1)^b` together with `U_f` being a permutation matrix.

Catalogue: QI-21.
-/

namespace Coelestis.QuantumInformation

open Matrix
open scoped Kronecker

/-- The sign `(−1)^b` of a bit `b ∈ ZMod 2`. -/
def bvSign (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

/-- Computational-basis vector `|x⟩`. -/
def bvKet {ι : Type*} [DecidableEq ι] (x : ι) : ι → ℂ := Pi.single x 1

/-- The Walsh–Hadamard gate `H^⊗n`, with entries `(−1)^{x·y} / √2ⁿ`. -/
noncomputable def bvHadamard (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun x y => bvSign (x ⬝ᵥ y) / ((Real.sqrt 2 : ℂ)) ^ n

/-- Phase oracle `O_f |x⟩ = (−1)^{f x} |x⟩`. -/
def bvPhaseOracle {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.diagonal fun x => bvSign (f x)

/-- Standard bit oracle `U_f |x⟩|b⟩ = |x⟩|b + f x⟩` on `n + 1` qubits (a permutation matrix). -/
def bvStandardOracle {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Matrix ((Fin n → ZMod 2) × ZMod 2) ((Fin n → ZMod 2) × ZMod 2) ℂ :=
  Matrix.of fun p q => if q = (p.1, p.2 + f p.1) then 1 else 0

/-- The ancilla state `|−⟩ = (|0⟩ − |1⟩)/√2`. -/
noncomputable def bvMinus : ZMod 2 → ℂ := fun b => bvSign b / (Real.sqrt 2 : ℂ)

/-- Product vector `ψ ⊗ φ`. -/
def bvTensor {α β : Type*} (ψ : α → ℂ) (φ : β → ℂ) : α × β → ℂ := fun p => ψ p.1 * φ p.2

/-- Character orthogonality on `(ZMod 2)ⁿ`: `∑ₓ (−1)^{t·x} = 2ⁿ` if `t = 0` and `0` otherwise. -/
theorem bv_sum_sign_dotProduct {n : ℕ} (t : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, bvSign (t ⬝ᵥ x) = if t = 0 then (2 : ℂ) ^ n else 0 := by
  sorry

/-- `H^⊗n` is its own inverse. -/
theorem bvHadamard_mul_self (n : ℕ) : bvHadamard n * bvHadamard n = 1 := by
  sorry

/-- `H^⊗n` is Hermitian. -/
theorem bvHadamard_conjTranspose (n : ℕ) : (bvHadamard n)ᴴ = bvHadamard n := by
  sorry

/-- `H^⊗n` is unitary. -/
theorem bvHadamard_mem_unitaryGroup (n : ℕ) :
    bvHadamard n ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ := by
  sorry

/-- The Bernstein–Vazirani state: `H^⊗n O_f H^⊗n |0…0⟩`. -/
noncomputable def bvOutput {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : (Fin n → ZMod 2) → ℂ :=
  bvHadamard n *ᵥ (bvPhaseOracle f *ᵥ (bvHadamard n *ᵥ bvKet 0))

/-- **Bernstein–Vazirani (phase oracle).** For `f x = s · x`, one query gives exactly `|s⟩`. -/
theorem bernsteinVazirani_phase {n : ℕ} (s : Fin n → ZMod 2) :
    bvOutput (fun x => s ⬝ᵥ x) = bvKet s := by
  sorry

/-- Measurement statistics: outcome `y` has probability `1` if `y = s` and `0` otherwise. -/
theorem bernsteinVazirani_phase_prob {n : ℕ} (s y : Fin n → ZMod 2) :
    Complex.normSq (bvOutput (fun x => s ⬝ᵥ x) y) = if y = s then 1 else 0 := by
  sorry

/-- The standard oracle acts on basis states by `|x, b⟩ ↦ |x, b + f x⟩`. -/
theorem bvStandardOracle_ket {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) (b : ZMod 2) :
    bvStandardOracle f *ᵥ bvKet (x, b) = bvKet (x, b + f x) := by
  sorry

/-- **Phase kickback.** With the ancilla in `|−⟩`, `U_f (ψ ⊗ |−⟩) = (O_f ψ) ⊗ |−⟩`. -/
theorem bvStandardOracle_kickback {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (ψ : (Fin n → ZMod 2) → ℂ) :
    bvStandardOracle f *ᵥ bvTensor ψ bvMinus = bvTensor (bvPhaseOracle f *ᵥ ψ) bvMinus := by
  sorry

/-- The full standard circuit `(H^⊗n ⊗ 1) U_f (H^⊗n ⊗ 1)` applied to `|0…0⟩|−⟩`. -/
noncomputable def bvStandardOutput {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (Fin n → ZMod 2) × ZMod 2 → ℂ :=
  (bvHadamard n ⊗ₖ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) *ᵥ (bvStandardOracle f *ᵥ
    ((bvHadamard n ⊗ₖ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) *ᵥ bvTensor (bvKet 0) bvMinus))

/-- **Bernstein–Vazirani (standard oracle with `|−⟩` ancilla).** The output is `|s⟩ ⊗ |−⟩`. -/
theorem bernsteinVazirani_standard {n : ℕ} (s : Fin n → ZMod 2) :
    bvStandardOutput (fun x => s ⬝ᵥ x) = bvTensor (bvKet s) bvMinus := by
  sorry

/-- Measuring the first `n` qubits of the standard circuit gives `y` with probability
`[y = s]` (marginal over the ancilla). -/
theorem bernsteinVazirani_standard_prob {n : ℕ} (s y : Fin n → ZMod 2) :
    ∑ b : ZMod 2, Complex.normSq (bvStandardOutput (fun x => s ⬝ᵥ x) (y, b))
      = if y = s then 1 else 0 := by
  sorry

end Coelestis.QuantumInformation
