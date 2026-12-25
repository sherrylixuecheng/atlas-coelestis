import Coelestis.QuantumInformation.StabilizerTableauCompile

/-!
# Gottesman–Knill theorem with stabilizer-tableau input: assembly (QI-125)

Theory. Gottesman (1998): a quantum computation that starts from a stabilizer state, applies
Clifford gates and measures Pauli operators can be simulated efficiently on a classical computer.
Here the stabilizer input is a tableau of `n` signed Pauli generators (sign bits `s`, labels
`p`) on `n` qubits.

This module re-exposes, under one module, the results proved in
`Coelestis.QuantumInformation.StabilizerTableauInput` (a signed Z-type tableau fixes a
computational basis state; a preparation circuit `Q|a⟩` of at most `15 n²` gates exists; the
composition with the Clifford-input simulator QI-25.1) and
`Coelestis.QuantumInformation.StabilizerTableauCompile` (a computable elimination that outputs
`Q` and `a` within `6 n³ + 23 n²` counted operations; the sampler's path weight is `2^{-k}`;
the end-to-end counted algorithm). Each theorem below is a wrapper with the hypotheses of the
original intact.

Setting and inputs: rows pairwise commuting (`hComm`) and binary symplectic vectors linearly
independent over Z/2 (`hIndep`). Complexity is counted in the operation model of QI-25.1 (unit
cost per site operation).

Not covered: Turing-machine bit complexity, tableaux with fewer than `n` rows, the
Aaronson–Gottesman destabilizer tableau, and qudits.

Catalogue id: QI-125. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix

namespace Coelestis.QuantumInformation

section
variable {n : ℕ}

/-- **(QI-125.1) Signed Z-type tableau fixes a computational basis state.** If `n` signed
Z-type strings `(-1)^{s i} Z^{q i}` (every label `I` or `Z`) have binary vectors spanning every
single-qubit `Z_k`, there is a bit string `a` such that `|a⟩` is stabilized by all of them, and
every vector stabilized by all of them is `v a • |a⟩`. -/
theorem tableau_zType_basis_state (s : Fin n → Bool) (q : Fin n → Fin n → Fin 4)
    (hZType : ∀ i j, q i j = 0 ∨ q i j = 3)
    (hSpan : ∀ k, gkZVec k ∈ Submodule.span (ZMod 2) (Set.range fun i => gkBits (q i))) :
    ∃ a : Fin n → Fin 2,
      (∀ i, gkPauliMat (gkSignPhase (s i), q i) *ᵥ gkBasisVec a = gkBasisVec a) ∧
      ∀ v : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), q i) *ᵥ v = v) →
        v = v a • gkBasisVec a :=
  gk_zType_basis_state s q hZType hSpan

/-- **(QI-125.2) Preparation circuit from a stabilizer tableau.** For `n` pairwise commuting
signed Pauli generators on `n` qubits with linearly independent binary vectors, there are a
Clifford circuit `Q` of at most `15 n²` H/S/CNOT gates and a bit string `a` such that `Q|a⟩` is
stabilized by every generator, and every vector stabilized by every generator is a multiple of
`Q|a⟩`. -/
theorem tableau_preparation (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
    (hComm : ∀ i j, gkSymp (gkBits (p i)) (gkBits (p j)) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (p i)) :
    ∃ (Q : List (GkGate n)) (a : Fin n → Fin 2), Q.length ≤ 15 * n ^ 2 ∧
      (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ (gkCircuitMat Q *ᵥ gkBasisVec a) =
        gkCircuitMat Q *ᵥ gkBasisVec a) ∧
      ∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
        ∃ c : ℂ, ψ = c • (gkCircuitMat Q *ᵥ gkBasisVec a) :=
  gk_tableau_preparation s p hComm hIndep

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

section
variable {n : ℕ}

/-- **(QI-125.4) Counted compilation of a stabilizer tableau.** For `n` pairwise commuting,
binary-independent signed Pauli generators on `n` qubits, the computable compiler
`gkTableauCompile` returns a Clifford circuit `Q` of at most `15 n²` gates and a bit string `a`
using at most `6 n³ + 23 n²` counted operations, such that `Q|a⟩` is stabilized by every
generator and every vector stabilized by every generator is a multiple of `Q|a⟩`. -/
theorem tableau_compile (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
    (hComm : ∀ i j, gkSymp (gkBits (p i)) (gkBits (p j)) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (p i)) :
    (gkTableauCompile s p).1.length ≤ 15 * n ^ 2 ∧
      (gkTableauCompile s p).2.2 ≤ 6 * n ^ 3 + 23 * n ^ 2 ∧
      (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ
          (gkCircuitMat (gkTableauCompile s p).1 *ᵥ gkBasisVec (gkTableauCompile s p).2.1) =
        gkCircuitMat (gkTableauCompile s p).1 *ᵥ gkBasisVec (gkTableauCompile s p).2.1) ∧
      ∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
        ∃ c : ℂ, ψ = c • (gkCircuitMat (gkTableauCompile s p).1 *ᵥ
          gkBasisVec (gkTableauCompile s p).2.1) :=
  gk_tableau_compile s p hComm hIndep

/-- **(QI-125.5) Path weight from the sampler's history.** The path weight of the sequential
sampler, started from history `hist` with weight `w`, satisfies
`weight · 2^{|final history|} = w · 2^{|hist|}`: each random outcome adds one history word and
halves the weight, each deterministic one does neither. -/
theorem tableau_pathWeight_eq_two_pow (C : List (GkGate n)) (hist : List (GkWord n))
    (xs : List (GkObs n × Bool)) (w : ℝ) :
    gkPathWeight C hist xs w * 2 ^ (gkRun C hist xs).2.1.length = w * 2 ^ hist.length :=
  gkPathWeight_eq_two_pow C hist xs w

/-- **(QI-125.6) Gottesman–Knill with tableau input, as a counted algorithm.** For `n` pairwise
commuting, binary-independent signed Pauli generators on `n` qubits, a Clifford circuit `P` and
signed Pauli measurements `xs` (with fair coins), the computable procedure `gkTableauSimulate`
returns one outcome per measurement and an exponent `k`, uses at most
`6n³ + 23n² + n + 3(4n + 15n² + |P|) + |xs| (9 (4n + 15n² + |P|) + 2|xs|(n+1))` counted
operations, and for every normalized state `ψ` stabilized by the tableau the projected state of
the returned outcomes applied to `Pψ` has squared norm `2^{-k}` (the joint Born probability). -/
theorem tableau_gottesmanKnill_algorithm (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
    (hComm : ∀ i j, gkSymp (gkBits (p i)) (gkBits (p j)) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (p i))
    (P : List (GkGate n)) (xs : List (GkObs n × Bool)) :
    (gkTableauSimulate s p P xs).1.length = xs.length ∧
      (gkTableauSimulate s p P xs).2.2 ≤ 6 * n ^ 3 + 23 * n ^ 2 + n +
        3 * (4 * n + 15 * n ^ 2 + P.length) +
        xs.length * (9 * (4 * n + 15 * n ^ 2 + P.length) + 2 * xs.length * (n + 1)) ∧
      ∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
        (∑ b, star (ψ b) * ψ b) = 1 →
        ∃ W : GkOp n,
          gkProjected xs (gkTableauSimulate s p P xs).1 (gkCircuitMat P * gkStateCol ψ) =
            W * gkZeroCol n ∧
          (∑ i, star (W i 0) * W i 0) = 1 / 2 ^ (gkTableauSimulate s p P xs).2.1 :=
  gottesmanKnill_tableauAlgorithm s p hComm hIndep P xs

end

end Coelestis.QuantumInformation
