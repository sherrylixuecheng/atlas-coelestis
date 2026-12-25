import CoelestisStatements.QuantumInformation.StabilizerTableauInput

/-!
# QI-125 · Gottesman–Knill with tableau input: a counted classical algorithm

**Theory.** Gottesman–Knill with the stabilizer input given as a tableau of `n` signed Pauli
generators on `n` qubits (QI-125). `StabilizerTableauInput` (QI-125.1–QI-125.3) shows that a
preparation circuit `Q` and a basis label `a` exist. This file gives an explicit computable
algorithm that outputs them from the tableau, proves it correct, and counts its operations;
it then composes it with the sampler of QI-25.1 into an end-to-end algorithm that, from the
tableau, a Clifford circuit `P` and signed Pauli measurements, returns the outcomes and the
exponent `k` of their joint Born probability `2^{-k}`.

**Setting.** As in QI-125.3: sign bits `s i`, Pauli labels `p i`, rows commuting (`hComm`) and
binary-independent (`hIndep`). The algorithm works on signed words `GkWord n`.

**Algorithm** (`gkElimStep`, `gkElimUpTo`, `gkSolveLabel`, `gkTableauCompile`). For rows
`R = 0, …, n-1`: find the first qubit `k` where row `R` is not the identity; emit the QI-136 row
circuit `gkRowCircuit` (local H/S normalization, then CNOTs into `k`), which sends row `R` to
`±Z_k` and acts only where row `R` is supported; conjugate every row by it (`gkCircuitUpdate`);
multiply row `R` into every other row whose Z-bit at `k` is set (`gkTimes`). After `n` rows every
row is a signed `Z` at its pivot and the pivots are a permutation; the label is `a_k = 1` iff the
row with pivot `k` has phase `-1`. Output `Q = gkDecoder C` (the inverse circuit).

**Cost model.** As in QI-25.1 (`gkCharge`), each step charges explicit operation counts: `n` for
the pivot scan, `|G|` for emitting the row circuit, `n |G|` for conjugating `n` rows gate by gate
(each gate touches at most two sites), and `n (n+1)` for the row products. The solver charges `n²`
(one scan per qubit), the inverse circuit `3|C|`, and the simulation adds `n` for the basis
preparation scan, `3` per gate for the decoder and the sampler's own count `gkRun`.

**Results.**
* `gk_tableau_compile` (QI-125.4): `Q` has at most `15 n²` gates, the compile count is at most
  `6 n³ + 23 n²`, `Q|a⟩` is stabilized by every generator and every stabilized vector is a
  multiple of `Q|a⟩`.
* `gkPathWeight_eq_two_pow` (QI-125.5): the sampler's path weight is `2^{-k}` with `k` the number
  of history words it creates (random outcomes).
* `gottesmanKnill_tableauAlgorithm` (QI-125.6): end-to-end, the algorithm returns one outcome per
  measurement and an exponent `k`, uses at most
  `6n³ + 23n² + n + 3(4n + 15n² + |P|) + |xs| (9 (4n + 15n² + |P|) + 2|xs|(n+1))` counted
  operations, and for every normalized state `ψ` stabilized by the tableau the projected state of
  the returned outcomes applied to `Pψ` has squared norm `2^{-k}`.

**Proof sketch.** The invariant after `r` rows (binary vectors linearly independent and
commuting, the first `r` rows equal to `Z` at distinct pivots, every other row zero at those
pivots, and every row stabilizing `U_C ψ`) is the QI-137.2 elimination invariant, preserved step
by step with the binary lemmas of `StabilizerTableauSynthesis` (opened with `open private`). At
`r = n` the rows are `i^{φ_j} Z_{π j}` with `π` a permutation; a vector stabilized by all of them
is supported on the single label `a` read off from the phases. The existence half uses
QI-125.2. The path weight identity is an induction along `gkRun`.

**Not covered.** A Turing-machine bit-complexity bound (the count is the operation model of
QI-25.1, with constant-size words per site); tableaux with fewer than `n` rows; the
Aaronson–Gottesman destabilizer tableau; qudits.

Catalogue id QI-125 (QI-125.4–QI-125.6). Builds on QI-125.1–QI-125.3, QI-136, QI-137.2, QI-25.1.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.QuantumInformation

variable {n : ℕ}

/-- The QI-136 row circuit for a Pauli label `p` and pivot `k`: normalize every site to `Z`,
then clear every other `Z` by a CNOT into `k`. -/
def gkRowCircuit (p : Fin n → Fin 4) (k : Fin n) : List (GkGate n) :=
  (List.finRange n).flatMap (fun j => gkDiagonalSite j (p j)) ++
    ((List.finRange n).filter (fun j => decide (j ≠ k ∧ p j ≠ 0))).flatMap (gkPivotGate k)

/-- Elimination state: emitted circuit, current signed rows, pivots, operation count. -/
abbrev GkElimState (n : ℕ) := List (GkGate n) × (Fin n → GkWord n) × (Fin n → Fin n) × ℕ

/-- One elimination step on row `R`. -/
def gkElimStep (R : Fin n) (st : GkElimState n) : GkElimState n :=
  match (List.finRange n).find? (fun k => decide ((st.2.1 R).2 k ≠ 0)) with
  | none => st
  | some k =>
    let G := gkRowCircuit (st.2.1 R).2 k
    let w' : Fin n → GkWord n := fun i => gkCircuitUpdate G (st.2.1 i)
    (st.1 ++ G,
      fun i => if i ≠ R ∧ gkZb ((w' i).2 k) = 1 then gkTimes (w' i) (w' R) else w' i,
      Function.update st.2.2.1 R k,
      st.2.2.2 + (n + G.length + n * G.length + n * (n + 1)))

/-- Initial state: no gates, the tableau rows, identity pivots, zero count. -/
def gkElimInit (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4) : GkElimState n :=
  ([], fun i => (gkSignPhase (s i), p i), id, 0)

/-- The elimination after the first `r` rows. -/
def gkElimUpTo (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4) : ℕ → GkElimState n
  | 0 => gkElimInit s p
  | r + 1 => if h : r < n then gkElimStep ⟨r, h⟩ (gkElimUpTo s p r) else gkElimUpTo s p r

/-- Read the basis label from the final rows: `a_k = 1` iff the row with pivot `k` has phase
`-1`. -/
def gkSolveLabel (st : GkElimState n) : Fin n → Fin 2 := fun k =>
  match (List.finRange n).find? (fun j => decide (st.2.2.1 j = k)) with
  | some j => if (st.2.1 j).1 = 2 then 1 else 0
  | none => 0

/-- Compile a tableau into a preparation circuit `Q`, a basis label `a` and an operation count. -/
def gkTableauCompile (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4) :
    List (GkGate n) × (Fin n → Fin 2) × ℕ :=
  let st := gkElimUpTo s p n
  (gkDecoder st.1, gkSolveLabel st, st.2.2.2 + n * n + 3 * st.1.length)

/-- End-to-end tableau-input simulation: outcomes, number `k` of random outcomes (the Born
probability is `2^{-k}`), total operation count. -/
def gkTableauSimulate (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4) (P : List (GkGate n))
    (xs : List (GkObs n × Bool)) : List Bool × ℕ × ℕ :=
  let cq := gkTableauCompile s p
  let circ := gkBasisPrep cq.2.1 ++ (cq.1 ++ P)
  let r := gkRun (gkDecoder circ) [] xs
  (r.1, r.2.1.length, cq.2.2 + (n + 3 * circ.length) + r.2.2)

/-- **(QI-125.4) Counted compilation of a stabilizer tableau.** For `n` pairwise commuting,
binary-independent signed Pauli generators on `n` qubits, the computable compiler
`gkTableauCompile` returns a Clifford circuit `Q` of at most `15 n²` gates and a bit string `a`
using at most `6 n³ + 23 n²` counted operations, such that `Q|a⟩` is stabilized by every
generator and every vector stabilized by every generator is a multiple of `Q|a⟩`. -/
theorem gk_tableau_compile (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
    (hComm : ∀ i j, gkSymp (gkBits (p i)) (gkBits (p j)) = 0)
    (hIndep : LinearIndependent (ZMod 2) fun i => gkBits (p i)) :
    (gkTableauCompile s p).1.length ≤ 15 * n ^ 2 ∧
      (gkTableauCompile s p).2.2 ≤ 6 * n ^ 3 + 23 * n ^ 2 ∧
      (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ
          (gkCircuitMat (gkTableauCompile s p).1 *ᵥ gkBasisVec (gkTableauCompile s p).2.1) =
        gkCircuitMat (gkTableauCompile s p).1 *ᵥ gkBasisVec (gkTableauCompile s p).2.1) ∧
      ∀ ψ : (Fin n → Fin 2) → ℂ, (∀ i, gkPauliMat (gkSignPhase (s i), p i) *ᵥ ψ = ψ) →
        ∃ c : ℂ, ψ = c • (gkCircuitMat (gkTableauCompile s p).1 *ᵥ
          gkBasisVec (gkTableauCompile s p).2.1) := by
  sorry

/-- **(QI-125.5) Path weight from the sampler's history.** The path weight of the sequential
sampler, started from history `hist` with weight `w`, satisfies
`weight · 2^{|final history|} = w · 2^{|hist|}`: each random outcome adds one history word and
halves the weight, each deterministic one does neither. -/
theorem gkPathWeight_eq_two_pow (C : List (GkGate n)) (hist : List (GkWord n))
    (xs : List (GkObs n × Bool)) (w : ℝ) :
    gkPathWeight C hist xs w * 2 ^ (gkRun C hist xs).2.1.length = w * 2 ^ hist.length := by
  sorry

/-- **(QI-125.6) Gottesman–Knill with tableau input, as a counted algorithm.** For `n` pairwise
commuting, binary-independent signed Pauli generators on `n` qubits, a Clifford circuit `P` and
signed Pauli measurements `xs` (with fair coins), the computable procedure `gkTableauSimulate`
returns one outcome per measurement and an exponent `k`, uses at most
`6n³ + 23n² + n + 3(4n + 15n² + |P|) + |xs| (9 (4n + 15n² + |P|) + 2|xs|(n+1))` counted
operations, and for every normalized state `ψ` stabilized by the tableau the projected state of
the returned outcomes applied to `Pψ` has squared norm `2^{-k}` (the joint Born probability). -/
theorem gottesmanKnill_tableauAlgorithm (s : Fin n → Bool) (p : Fin n → Fin n → Fin 4)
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
          (∑ i, star (W i 0) * W i 0) = 1 / 2 ^ (gkTableauSimulate s p P xs).2.1 := by
  sorry

end Coelestis.QuantumInformation
