import CoelestisStatements.QuantumInformation.TwoLevelUniversality
import CoelestisStatements.QuantumInformation.GottesmanKnill

/-!
# QI-132 · Exact universality of CNOT and single-qubit gates (statement)

**Theory.** Every unitary on `n ≥ 1` qubits is an exact finite product of CNOT gates and
single-qubit unitaries (Barenco et al. 1995). This is the second half of the textbook proof
(Nielsen–Chuang §4.5): QI-124 writes any `U ∈ U(d)` as a product of two-level unitaries, and
each two-level unitary on `n` qubits is a product of CNOTs and single-qubit gates (Gray-code
reduction to a multiply controlled single-qubit gate, then its decomposition).

**Setting.** `n` qubits with computational basis `Fin n → Fin 2` and complex matrices, as in
QI-25/QI-116. `gkSingle j G` is the single-qubit matrix `G` on qubit `j` tensored with
identities, and `gkCnot j t` is CNOT with control `j` and target `t`; both are reused from
`GottesmanKnill`. A CNOT requires `j ≠ t` (for `j = t` the matrix `gkCnot j j` is not a
permutation). The gate set `cnotSingleGates n` contains every single-qubit *unitary* on every
qubit and every CNOT; products are `Submonoid.closure`, i.e. finite products. Two-level
unitaries are QI-124's `IsTwoLevelUnitary` on `Fin (2 ^ n)`, transported to
`Fin n → Fin 2` by Mathlib's `finFunctionFinEquiv`. The choice of this bijection does not
matter: a different bijection conjugates by a permutation matrix, which preserves both the
two-level class and the statement.

**Results.**
* `twoLevel_mem_closure_cnotSingle`: every two-level unitary on `n` qubits is a finite product
  of CNOTs and single-qubit unitaries.
* `unitary_mem_closure_cnotSingle`: hence (with QI-124) every `U ∈ U(2ⁿ)`, `n ≥ 1`, is such a
  product.

**Version.** Exact universality with an infinite gate set (all of `U(2)` on each qubit). No
ancilla qubits, no global phase freedom (the phase is absorbed in single-qubit gates).

**Not covered.** Gate counts (the `O(n² 4ⁿ)` bound), approximate universality of a finite gate
set (Solovay–Kitaev), ancilla-assisted constructions, and qudits. `n = 0` is excluded: the
gate set is empty and only the identity is generated, while `U(1)` has nontrivial phases.

References: Barenco et al., Phys. Rev. A 52, 3457 (1995), doi:10.1103/PhysRevA.52.3457,
arXiv:quant-ph/9503016. Catalogue id: not yet assigned (completes QI-124).
Statement draft by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix

/-- The gate set: all single-qubit unitaries on any qubit and all CNOTs with distinct control
and target. -/
def cnotSingleGates (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  {M | (∃ j : Fin n, ∃ G ∈ Matrix.unitaryGroup (Fin 2) ℂ, M = gkSingle j G) ∨
    ∃ j t : Fin n, j ≠ t ∧ M = gkCnot j t}

/-- A `2ⁿ × 2ⁿ` matrix indexed by `Fin (2 ^ n)`, read on the qubit basis `Fin n → Fin 2`. -/
def toQubitBasis (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ ≃ Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.reindex finFunctionFinEquiv.symm finFunctionFinEquiv.symm

/-- **Two-level unitaries from CNOT and single-qubit gates.** Every two-level unitary on `n`
qubits is an exact finite product of CNOTs and single-qubit unitaries. -/
theorem twoLevel_mem_closure_cnotSingle (n : ℕ) (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hTwoLevel : IsTwoLevelUnitary V) :
    toQubitBasis n V ∈ Submonoid.closure (cnotSingleGates n) := by
  sorry

/-- **Exact universality.** Every unitary on `n ≥ 1` qubits is an exact finite product of CNOTs
and single-qubit unitaries. -/
theorem unitary_mem_closure_cnotSingle (n : ℕ) (hn : 1 ≤ n)
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) :
    U ∈ Submonoid.closure (cnotSingleGates n) := by
  sorry

end Coelestis.QuantumInformation
