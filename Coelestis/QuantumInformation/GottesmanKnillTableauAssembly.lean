import Coelestis.QuantumInformation.StabilizerTableauCompile

/-!
# Gottesman–Knill theorem with stabilizer-tableau input: assembly (QI-125)

Theory. Gottesman (1998): a quantum computation that starts from a stabilizer state, applies
Clifford gates and measures Pauli operators can be simulated efficiently on a classical computer.
Here the stabilizer input is a tableau of `n` signed Pauli generators (sign bits `s`, labels
`p`) on `n` qubits.

This module gathers the results proved in
`Coelestis.QuantumInformation.StabilizerTableauInput` (a signed Z-type tableau fixes a
computational basis state; a preparation circuit `Q|a⟩` of at most `15 n²` gates exists; the
composition with the Clifford-input simulator QI-25.1) and
`Coelestis.QuantumInformation.StabilizerTableauCompile` (a computable elimination that outputs
`Q` and `a` within `6 n³ + 23 n²` counted operations; the sampler's path weight is `2^{-k}`;
the end-to-end counted algorithm). The table lists the declarations indexed directly in their defining modules.

Setting and inputs: rows pairwise commuting (`hComm`) and binary symplectic vectors linearly
independent over Z/2 (`hIndep`). Complexity is counted in the operation model of QI-25.1 (unit
cost per site operation).

Not covered: Turing-machine bit complexity, tableaux with fewer than `n` rows, the
Aaronson–Gottesman destabilizer tableau, and qudits.

Catalogue id: QI-125. Written by Claude Opus 5.5 medium.

| Proposition | Declaration | Module |
| --- | --- | --- |
| QI-125.1 | `gk_zType_basis_state` | `StabilizerTableauInput` |
| QI-125.2 | `gk_tableau_preparation` | `StabilizerTableauInput` |
| QI-125.4 | `gk_tableau_compile` | `StabilizerTableauCompile` |
| QI-125.5 | `gkPathWeight_eq_two_pow` | `StabilizerTableauCompile` |
| QI-125.6 | `gottesmanKnill_tableauAlgorithm` | `StabilizerTableauCompile` |
-/

set_option autoImplicit false

open Matrix

namespace Coelestis.QuantumInformation

section
variable {n : ℕ}

/-- **(QI-125.3) Gottesman–Knill with stabilizer-tableau input.** For `n` pairwise commuting
signed Pauli generators on `n` qubits with linearly independent binary vectors, there are a
Clifford circuit `Q` of at most `15 n²` gates and a bit string `a`, depending on the tableau
only, such that every vector stabilized by the tableau is a multiple of `Q|a⟩`, and for every
Clifford circuit `P` and signed Pauli measurements `xs` (with fair coins) the classical sampler
returns one outcome per measurement within `|xs| (9 (4n + 15n² + |P|) + 2|xs|(n+1))` counted
operations; for every normalized stabilized `ψ`, the projected state of the returned outcomes
applied to `Pψ` has squared norm equal to the sampler's path weight. -/
theorem tableau_gottesmanKnill (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
    (hComm : ∀ i j, gkSymp (gkBits (p i)) (gkBits (p j)) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (p i)) :
    ∃ (Q : List (GkGate n)) (a : Fin n → Fin 2), Q.length ≤ 15 * n ^ 2 ∧
      (∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
        ∃ c : ℂ, ψ = c • (gkCircuitMat Q *ᵥ gkBasisVec a)) ∧
      ∀ (P : List (GkGate n)) (xs : List (GkObs n × Bool)),
        let C := gkDecoder (gkBasisPrep a ++ (Q ++ P))
        let r := gkRun C [] xs
        r.1.length = xs.length ∧
        r.2.2 ≤ xs.length * (9 * (4 * n + 15 * n ^ 2 + P.length) + 2 * xs.length * (n + 1)) ∧
        ∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
          (∑ b, star (ψ b) * ψ b) = 1 →
          ∃ W : GkOp n, gkProjected xs r.1 (gkCircuitMat P * gkStateCol ψ) = W * gkZeroCol n ∧
            (∑ i, star (W i 0) * W i 0) = (gkPathWeight C [] xs 1 : ℂ) :=
  gottesmanKnill_tableauInput s p hComm hIndep

end
end Coelestis.QuantumInformation
