import Coelestis.QuantumInformation.StabilizerBasisPreparation

/-!
# QI-25 · Gottesman–Knill theorem for Clifford-prepared inputs (assembly)

**Theory.** Gottesman–Knill: a quantum computation that starts from a stabilizer state, applies
Clifford gates (H, S, CNOT) and measures Pauli observables can be simulated classically with a
cost polynomial in the number of qubits, gates and measurements.

**Version (reading fixed by the project owner on 2026-12-18).** The stabilizer input is given
by a Clifford circuit `Q` that prepares it from a computational basis state `|a⟩`, and the
complexity is measured by operation counts (a random-access slot model, as in QI-117 and
QI-118). Inputs given as stabilizer-generator tableaux and a Turing-machine runtime model are
separate versions and are not covered.

**Setting.** `n` qubits; gates `GkGate n` (H, S, CNOT on distinct qubits) with matrices
`gkCircuitMat`; the input state is the column `Q |a⟩`; a Clifford circuit `P` follows; then a
list `xs` of signed Pauli observables is measured in order, each paired with a supplied bit used
as an independent fair coin whenever the outcome is random. The classical simulator is
`gkRun` on the Pauli decoder of the whole preparation `gkBasisPrep a ++ (Q ++ P)` (QI-117,
QI-121). No assumption is made beyond these data.

**Result** (`gottesmanKnill_cliffordPrepared`). The simulator returns one outcome per
measurement; its operation count is at most
`|xs| · (9 (4n + |Q| + |P|) + 2 |xs| (n + 1))`, polynomial in the numbers of qubits, gates and
measurements; and the sequence of physical projections `(1 ± P_k)/2` of the returned outcomes,
applied to `P Q |a⟩`, has squared norm equal to the simulator's path weight (a factor `1/2` for
each random outcome, `1` for each deterministic one), i.e. the joint Born probability of the
returned outcome sequence.

**Proof sketch.** Assembly of `gk_basis_input_sampling` (QI-121.1, which builds on
`gkPrepared_sampling`, QI-117.1, the counted propagation `gkCountedPropagation_spec`, QI-118.1,
and Clifford conjugation tracking, QI-116.1) applied to the circuit `Q ++ P`, together with the
composition rule `gkCircuitMat (Q ++ P) = gkCircuitMat P * gkCircuitMat Q`.

**Not covered.** Synthesis of a preparation circuit from arbitrary stabilizer generators,
Aaronson–Gottesman tableau complexity, bit complexity or machine runtime, qudits.

Catalogue id QI-25 (QI-25.1). Covering entries: QI-116, QI-117, QI-118, QI-121.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.QuantumInformation

variable {n : ℕ}

private theorem gkAssembly_circuitMat_append (A B : List (GkGate n)) :
    gkCircuitMat (A ++ B) = gkCircuitMat B * gkCircuitMat A := by
  induction A with
  | nil => simp [gkCircuitMat]
  | cons g gs ih => simp only [List.cons_append, gkCircuitMat, ih, mul_assoc]

/-- **(QI-25.1) Gottesman–Knill for Clifford-prepared inputs.** For a computational basis
state `|a⟩`, a Clifford preparation circuit `Q`, a Clifford circuit `P` and signed Pauli
measurements `xs` (with fair coins), the classical simulator returns one outcome per
measurement using at most `|xs| (9 (4n + |Q| + |P|) + 2 |xs| (n + 1))` counted operations, and
the projected state `Π_{x_k, b_k} ⋯ Π_{x_1, b_1} P Q |a⟩` of the returned outcomes has squared
norm equal to the simulator's path weight. -/
theorem gottesmanKnill_cliffordPrepared (a : Fin n → Fin 2) (Q P : List (GkGate n))
    (xs : List (GkObs n × Bool)) :
    let C := gkDecoder (gkBasisPrep a ++ (Q ++ P))
    let r := gkRun C [] xs
    r.1.length = xs.length ∧
    r.2.2 ≤ xs.length * (9 * (4 * n + Q.length + P.length) + 2 * xs.length * (n + 1)) ∧
    ∃ V : GkOp n,
      gkProjected xs r.1 (gkCircuitMat P * (gkCircuitMat Q * Matrix.single a 0 1)) =
        V * gkZeroCol n ∧
      (∑ i, star (V i 0) * V i 0) = (gkPathWeight C [] xs 1 : ℂ) := by
  dsimp only
  obtain ⟨hlen, hcost, V, hV, hweight⟩ := gk_basis_input_sampling a (Q ++ P) xs
  rw [gkAssembly_circuitMat_append, mul_assoc] at hV
  rw [List.length_append, ← add_assoc] at hcost
  exact ⟨hlen, hcost, V, hV, hweight⟩

end Coelestis.QuantumInformation
