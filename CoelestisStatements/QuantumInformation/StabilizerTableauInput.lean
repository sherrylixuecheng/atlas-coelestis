import CoelestisStatements.QuantumInformation.StabilizerTableauSynthesis
import CoelestisStatements.QuantumInformation.GottesmanKnillAssembly

/-!
# QI-125 · Gottesman–Knill theorem with stabilizer-tableau input

**Theory.** Gottesman–Knill: a Clifford circuit acting on a stabilizer state, followed by Pauli
measurements, can be simulated classically at a cost polynomial in the numbers of qubits, gates
and measurements. In this version the stabilizer input is given by its *tableau*: `n` signed
Pauli generators on `n` qubits, not by a preparation circuit.

**Setting.** `n` qubits; the tableau is a sign bit `s i : Bool` and a Pauli label string
`p i : Fin n → Fin 4` for each row `i : Fin n`, i.e. the generators `(-1)^{s i} P_{p i}`
(`gkPauliMat (gkSignPhase (s i), p i)`). Explicit hypotheses: the rows commute (`hComm`, the
binary symplectic form vanishes) and their binary symplectic vectors are linearly independent
over `ℤ/2` (`hIndep`). Gates, circuit matrices, the sampler `gkRun`, the operation count and the
path weight are those of QI-25.1 (`GottesmanKnillAssembly`, QI-117, QI-121). States are vectors
`(Fin n → Fin 2) → ℂ`; `gkBasisVec a` is the computational basis vector `|a⟩` and `gkStateCol ψ`
places `ψ` in the column used by QI-25.1.

**Results.**
* `gk_zType_basis_state` (QI-125.1): `n` signed Z-type generators whose binary vectors span every
  single-qubit `Z_k` stabilize a computational basis vector `|a⟩`, and every vector they
  stabilize is a multiple of `|a⟩`. The bit string `a` is the unique solution of the parity
  equations `Σ_j z_{ij} a_j = s_i` over `ℤ/2`; it is derived, not supplied.
* `gk_tableau_preparation` (QI-125.2): for a commuting, independent tableau there are a Clifford
  circuit `Q` of at most `15 n²` H/S/CNOT gates and a bit string `a` such that `Q|a⟩` is
  stabilized by every tableau generator and every stabilized vector is a multiple of `Q|a⟩`.
* `gottesmanKnill_tableauInput` (QI-125.3): with `Q` and `a` from the tableau alone, for every
  further Clifford circuit `P` and every list of signed Pauli measurements (with fair coins), the
  classical sampler returns one outcome per measurement within
  `|xs| (9 (4n + 15n² + |P|) + 2|xs|(n+1))` counted operations, and for every normalized state `ψ`
  stabilized by the tableau, the projected state of the returned outcomes applied to `Pψ` has
  squared norm equal to the sampler's path weight (the joint Born probability).

**Proof sketch.** QI-137.3/.4 give an H/S/CNOT circuit `C` (at most `n (5n)` gates) after which
every generator is Z-type and their binary span contains every `Z_k`. The phases stay signs
(`gkCircuitUpdate_sign`). A signed Z-type string acts diagonally on the computational basis by
the sign `(-1)^{s + Σ_j z_j b_j}`, so a stabilized vector is supported on bit strings solving the
parity equations. Comparing the linear functionals `v ↦ Σ_j v_j^Z b_j` on the span shows the
solution is unique; injectivity of the parity map on the finite set `(ℤ/2)^n` gives
surjectivity, hence existence. Then `Q := gkDecoder C` (at most `3|C|` gates, matrix `U_C†`)
satisfies `ψ = c · Q|a⟩`, and QI-25.1 applied to `(a, Q, P)` gives the simulation; for
normalized `ψ`, `|c| = 1` by unitarity, which transfers the Born weight.

**Not covered.** The synthesis of `Q` and `a` from the tableau is proved to exist with the gate
bound above; it is not given as a counted classical algorithm, so the cost of computing `Q` and
`a` is not included in the operation count, and no Turing-machine bit-complexity bound is proved.
Tableaux with fewer than `n` rows (mixed stabilizer codes), the Aaronson–Gottesman
destabilizer tableau, and qudits are not covered.

Catalogue id QI-125 (QI-125.1–QI-125.3). Builds on QI-25.1, QI-121, QI-137.3, QI-137.4.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.QuantumInformation

variable {n : ℕ}

/-- The computational basis vector `|a⟩`. -/
def gkBasisVec (a : Fin n → Fin 2) : (Fin n → Fin 2) → ℂ := fun b => if b = a then 1 else 0

/-- A state vector placed in the column `0` of an operator, the state convention of QI-25.1. -/
def gkStateCol (ψ : (Fin n → Fin 2) → ℂ) : GkOp n :=
  Matrix.of fun b c => if c = 0 then ψ b else 0

/-- **(QI-125.1) Signed Z-type tableau fixes a computational basis state.** If `n` signed
Z-type strings `(-1)^{s i} Z^{q i}` (every label `I` or `Z`) have binary vectors spanning every
single-qubit `Z_k`, there is a bit string `a` such that `|a⟩` is stabilized by all of them, and
every vector stabilized by all of them is `v a • |a⟩`. -/
theorem gk_zType_basis_state (s : Fin n → Bool) (q : Fin n → Fin n → Fin 4)
    (hZType : ∀ i j, q i j = 0 ∨ q i j = 3)
    (hSpan : ∀ k, gkZVec k ∈ Submodule.span (ZMod 2) (Set.range fun i => gkBits (q i))) :
    ∃ a : Fin n → Fin 2,
      (∀ i, gkPauliMat (gkSignPhase (s i), q i) *ᵥ gkBasisVec a = gkBasisVec a) ∧
      ∀ v : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), q i) *ᵥ v = v) →
        v = v a • gkBasisVec a := by
  sorry

/-- **(QI-125.2) Preparation circuit from a stabilizer tableau.** For `n` pairwise commuting
signed Pauli generators on `n` qubits with linearly independent binary vectors, there are a
Clifford circuit `Q` of at most `15 n²` H/S/CNOT gates and a bit string `a` such that `Q|a⟩` is
stabilized by every generator, and every vector stabilized by every generator is a multiple of
`Q|a⟩`. -/
theorem gk_tableau_preparation (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
    (hComm : ∀ i j, gkSymp (gkBits (p i)) (gkBits (p j)) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (p i)) :
    ∃ (Q : List (GkGate n)) (a : Fin n → Fin 2), Q.length ≤ 15 * n ^ 2 ∧
      (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ (gkCircuitMat Q *ᵥ gkBasisVec a) =
        gkCircuitMat Q *ᵥ gkBasisVec a) ∧
      ∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
        ∃ c : ℂ, ψ = c • (gkCircuitMat Q *ᵥ gkBasisVec a) := by
  sorry

/-- **(QI-125.3) Gottesman–Knill with stabilizer-tableau input.** For `n` pairwise commuting
signed Pauli generators on `n` qubits with linearly independent binary vectors, there are a
Clifford circuit `Q` of at most `15 n²` gates and a bit string `a`, depending on the tableau
only, such that every vector stabilized by the tableau is a multiple of `Q|a⟩`, and for every
Clifford circuit `P` and signed Pauli measurements `xs` (with fair coins) the classical sampler
returns one outcome per measurement within `|xs| (9 (4n + 15n² + |P|) + 2|xs|(n+1))` counted
operations; for every normalized stabilized `ψ`, the projected state of the returned outcomes
applied to `Pψ` has squared norm equal to the sampler's path weight. -/
theorem gottesmanKnill_tableauInput (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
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
            (∑ i, star (W i 0) * W i 0) = (gkPathWeight C [] xs 1 : ℂ) := by
  sorry

end Coelestis.QuantumInformation
