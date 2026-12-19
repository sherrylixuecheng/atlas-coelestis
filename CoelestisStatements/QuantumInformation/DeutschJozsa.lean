import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# QI-20 · Deutsch–Jozsa algorithm (statement)

**Theory.** Deutsch and Jozsa: a function `f : {0,1}ⁿ → {0,1}` is promised to be either constant
or balanced (exactly half of the `2ⁿ` inputs give `1`). Prepare `n + 1` qubits in `|0…0⟩|1⟩`,
apply a Hadamard gate to every qubit, query the oracle `U_f |x, b⟩ = |x, b ⊕ f x⟩` once, apply
Hadamard gates to the first `n` qubits and measure them. Because the ancilla is in
`|−⟩ = (|0⟩ − |1⟩)/√2`, the oracle acts as the phase oracle `|x⟩ ↦ (−1)^{f x} |x⟩` (phase
kickback), and the final state is `∑_y A(y) |y⟩ ⊗ |−⟩` with
`A(y) = 2⁻ⁿ ∑_x (−1)^{f x + x·y}`. The amplitude of `|0…0⟩` is `2⁻ⁿ ∑_x (−1)^{f x}`, of modulus `1`
for constant `f` and `0` for balanced `f`. So the outcome is all zeros with probability `1` if
`f` is constant and with probability `0` if `f` is balanced: one query decides with certainty.

**Setting and conventions.** Version: the standard circuit
`(H^{⊗n} ⊗ I) · U_f · (H^{⊗n} ⊗ H)` on `|0…0⟩|1⟩`, ideal gates, ideal projective measurement in
the computational basis. Bit strings are `DJBits n = Fin n → Fin 2`; `x·y = ∑ᵢ xᵢ yᵢ` (only its
parity enters). States of the `n + 1` qubits are vectors `DJBits n × Fin 2 → ℂ`, the first
component being the `n`-qubit register and the second the ancilla; gates are matrices acting by
`mulVec`, and `A ⊗ B` is Mathlib's Kronecker product `A ⊗ₖ B`. The single-qubit Hadamard has
entries `H a b = (−1)^{ab}/√2`; `H^{⊗n}` is defined by its entries `(−1)^{x·y}/√2ⁿ`, and it is
proved to equal the entrywise `n`-fold product of single-qubit Hadamards and to be unitary. The
oracle `U_f` is the permutation matrix of `(x, b) ↦ (x, b + f x)` (addition in `Fin 2` is XOR);
it is queried exactly once in the circuit. The probability that the register reads `0…0` is the
Born marginal `∑_b |ψ(0…0, b)|²`; the final state is shown to be normalized. Constant means
`∃ c, ∀ x, f x = c`; balanced means `2 · #{x | f x = 1} = 2ⁿ`. Physical assumptions (the promise)
are explicit hypotheses.

**Not covered here.** Classical lower bounds (a deterministic classical algorithm needs
`2^{n−1} + 1` queries in the worst case) and bounded-error classical algorithms; noisy gates; the
original 1992 two-query version of the circuit; functions violating the promise (for those
`djProbZeros_eq` still gives the all-zeros probability `|2⁻ⁿ ∑_x (−1)^{f x}|²`, but nothing is
decided).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/QuantumInformation/DeutschJozsa.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
Catalogue id QI-20 (propositions QI-20.1–QI-20.11).
-/

namespace Coelestis.QuantumInformation

open Matrix Complex
open scoped Kronecker ComplexConjugate

/-- Bit strings of length `n`: computational-basis labels of `n` qubits. -/
abbrev DJBits (n : ℕ) := Fin n → Fin 2

/-- The bitwise dot product `x·y = ∑ᵢ xᵢ yᵢ` (as a natural number; only its parity is used). -/
def djDot {n : ℕ} (x y : DJBits n) : ℕ := ∑ i, (x i : ℕ) * (y i : ℕ)

/-- The single-qubit Hadamard gate `H = [[1, 1], [1, −1]]/√2`, entries `(−1)^{ab}/√2`. -/
noncomputable def djH : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => (-1) ^ ((a : ℕ) * (b : ℕ)) / (Real.sqrt 2 : ℂ)

/-- The `n`-qubit Hadamard transform `H^{⊗n}`, entries `(−1)^{x·y}/√2ⁿ`. -/
noncomputable def djHadamard (n : ℕ) : Matrix (DJBits n) (DJBits n) ℂ :=
  fun x y => (-1) ^ djDot x y / (Real.sqrt 2 : ℂ) ^ n

/-- The oracle `U_f |x, b⟩ = |x, b ⊕ f x⟩` on `n + 1` qubits, as a permutation matrix: the entry
`⟨p|U_f|q⟩` is `1` iff `q = (p.1, p.2 + f p.1)`, equivalently `p = (q.1, q.2 + f q.1)`. -/
def djOracle {n : ℕ} (f : DJBits n → Fin 2) :
    Matrix (DJBits n × Fin 2) (DJBits n × Fin 2) ℂ :=
  fun p q => if q.1 = p.1 ∧ q.2 = p.2 + f p.1 then 1 else 0

/-- The initial state `|0…0⟩|1⟩`. -/
def djInit (n : ℕ) : DJBits n × Fin 2 → ℂ :=
  fun p => if p.1 = 0 ∧ p.2 = 1 then 1 else 0

/-- The output state of the Deutsch–Jozsa circuit `(H^{⊗n} ⊗ I) U_f (H^{⊗n} ⊗ H) |0…0⟩|1⟩`,
with a single oracle query. -/
noncomputable def djFinalState {n : ℕ} (f : DJBits n → Fin 2) : DJBits n × Fin 2 → ℂ :=
  (djHadamard n ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
    (djOracle f *ᵥ ((djHadamard n ⊗ₖ djH) *ᵥ djInit n))

/-- The ancilla state `|−⟩ = (|0⟩ − |1⟩)/√2 = H|1⟩`. -/
noncomputable def djMinus : Fin 2 → ℂ := fun b => (-1) ^ (b : ℕ) / (Real.sqrt 2 : ℂ)

/-- The register amplitude `A(y) = 2⁻ⁿ ∑_x (−1)^{f x + x·y}` of the output state. -/
noncomputable def djAmp {n : ℕ} (f : DJBits n → Fin 2) (y : DJBits n) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ x, (-1) ^ ((f x : ℕ) + djDot x y)

/-- Born probability that measuring the first `n` qubits of the output gives `0…0`
(marginal over the ancilla). -/
noncomputable def djProbZeros {n : ℕ} (f : DJBits n → Fin 2) : ℝ :=
  ∑ b : Fin 2, ‖djFinalState f (0, b)‖ ^ 2

/-- `f` is constant. -/
def djConstant {n : ℕ} (f : DJBits n → Fin 2) : Prop := ∃ c, ∀ x, f x = c

/-- `f` is balanced: exactly half of the `2ⁿ` inputs give `1`. -/
def djBalanced {n : ℕ} (f : DJBits n → Fin 2) : Prop :=
  2 * (Finset.univ.filter fun x => f x = 1).card = 2 ^ n

/-- QI-20.1. `H^{⊗n}` is the `n`-fold tensor power of the single-qubit Hadamard:
`⟨x|H^{⊗n}|y⟩ = ∏ᵢ ⟨xᵢ|H|yᵢ⟩`. -/
theorem djHadamard_apply_eq_prod {n : ℕ} (x y : DJBits n) :
    djHadamard n x y = ∏ i, djH (x i) (y i) := by
  sorry

/-- Proof auxiliary · QI-20.12. -/
theorem djH_mul_self : djH * djH = 1 := by
  sorry

/-- Formalization result · QI-20.13. -/
theorem djHadamard_mul_self (n : ℕ) : djHadamard n * djHadamard n = 1 := by
  sorry

/-- QI-20.2. `H^{⊗n}` is unitary. -/
theorem djHadamard_mem_unitaryGroup (n : ℕ) :
    djHadamard n ∈ Matrix.unitaryGroup (DJBits n) ℂ := by
  sorry

/-- QI-20.3. The oracle acts on basis states as `U_f |x, b⟩ = |x, b ⊕ f x⟩`. -/
theorem djOracle_mulVec_basis {n : ℕ} (f : DJBits n → Fin 2) (x : DJBits n) (b : Fin 2) :
    djOracle f *ᵥ Pi.single (x, b) 1 = Pi.single (x, b + f x) 1 := by
  sorry

/-- Formalization result · QI-20.14. -/
theorem djOracle_mul_self {n : ℕ} (f : DJBits n → Fin 2) : djOracle f * djOracle f = 1 := by
  sorry

/-- Formalization result · QI-20.15. -/
theorem djOracle_mulVec_apply {n : ℕ} (f : DJBits n → Fin 2) (v : DJBits n × Fin 2 → ℂ)
    (x : DJBits n) (b : Fin 2) : (djOracle f *ᵥ v) (x, b) = v (x, b + f x) := by
  sorry

/-- QI-20.4. The oracle `U_f` is unitary. -/
theorem djOracle_mem_unitaryGroup {n : ℕ} (f : DJBits n → Fin 2) :
    djOracle f ∈ Matrix.unitaryGroup (DJBits n × Fin 2) ℂ := by
  sorry

/-- QI-20.5. Phase kickback: on states `φ ⊗ |−⟩` the oracle acts as the phase oracle
`|x⟩ ↦ (−1)^{f x} |x⟩` on the register, leaving the ancilla in `|−⟩`. -/
theorem djOracle_phaseKickback {n : ℕ} (f : DJBits n → Fin 2) (φ : DJBits n → ℂ) :
    djOracle f *ᵥ (fun p => φ p.1 * djMinus p.2) =
      fun p => (-1) ^ (f p.1 : ℕ) * (φ p.1 * djMinus p.2) := by
  sorry

/-- QI-20.6. The output state of the circuit is `∑_y A(y) |y⟩ ⊗ |−⟩` with
`A(y) = 2⁻ⁿ ∑_x (−1)^{f x + x·y}`. -/
theorem djFinalState_eq {n : ℕ} (f : DJBits n → Fin 2) :
    djFinalState f = fun p => djAmp f p.1 * djMinus p.2 := by
  sorry

/-- QI-20.7. The output state is normalized: `∑_p |ψ(p)|² = 1`. -/
theorem djFinalState_norm {n : ℕ} (f : DJBits n → Fin 2) :
    ∑ p, ‖djFinalState f p‖ ^ 2 = 1 := by
  sorry

/-- QI-20.8. The probability of reading `0…0` on the register is
`|2⁻ⁿ ∑_x (−1)^{f x}|²` (for any `f`). -/
theorem djProbZeros_eq {n : ℕ} (f : DJBits n → Fin 2) :
    djProbZeros f = ‖((2 : ℂ) ^ n)⁻¹ * ∑ x, (-1 : ℂ) ^ (f x : ℕ)‖ ^ 2 := by
  sorry

/-- QI-20.9. If `f` is constant, the register reads `0…0` with probability `1`. -/
theorem djProbZeros_of_constant {n : ℕ} (f : DJBits n → Fin 2) (hConst : djConstant f) :
    djProbZeros f = 1 := by
  sorry

/-- QI-20.10. If `f` is balanced, the register reads `0…0` with probability `0`. -/
theorem djProbZeros_of_balanced {n : ℕ} (f : DJBits n → Fin 2) (hBal : djBalanced f) :
    djProbZeros f = 0 := by
  sorry

/-- Formalization result · QI-20.16. -/
theorem dj_not_constant_and_balanced {n : ℕ} (f : DJBits n → Fin 2) :
    ¬ (djConstant f ∧ djBalanced f) := by
  sorry

/-- QI-20.11. Deutsch–Jozsa: under the promise that `f` is constant or balanced, one query
decides which: the all-zeros probability is `1` iff `f` is constant and `0` iff `f` is
balanced. -/
theorem deutschJozsa_decides {n : ℕ} (f : DJBits n → Fin 2)
    (hPromise : djConstant f ∨ djBalanced f) :
    (djProbZeros f = 1 ↔ djConstant f) ∧ (djProbZeros f = 0 ↔ djBalanced f) := by
  sorry

end Coelestis.QuantumInformation
