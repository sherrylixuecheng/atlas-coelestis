import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# QA-20 · Mermin–Peres magic square and Hardy's paradox (statement)

**Theory.** Two no-go theorems for hidden variables without Bell inequalities.

*(a) Mermin–Peres magic square (Peres 1990, Mermin 1990): state-independent contextuality in
dimension 4.* Nine two-qubit Pauli observables in a 3 × 3 array
```
  X⊗1   1⊗X   X⊗X
  1⊗Z   Z⊗1   Z⊗Z
  X⊗Z   Z⊗X   Y⊗Y
```
are Hermitian with square `I` (eigenvalues `±1`); the three in each row and in each column commute
pairwise; every row multiplies to `+I`, and the columns multiply to `+I, +I, −I`. Hence no
noncontextual assignment of values to the nine observables can reproduce the product relations of
all six commuting triples: multiplying the row relations gives `+1`, the column relations `−1`.

*(b) Hardy's paradox (Hardy 1992, 1993): nonlocality without inequalities.* For two qubits in an
entangled pure state that is not maximally entangled, there are local dichotomic observables
`A₀, A₁` (Alice) and `B₀, B₁` (Bob) with
`P(a₀ = 1, b₀ = 1) = 0`, `P(a₁ = 1, b₀ = 0) = 0`, `P(a₀ = 0, b₁ = 1) = 0`, but
`P(a₁ = 1, b₁ = 1) > 0`. In a local deterministic hidden-variable model `a₁ = b₁ = 1` forces
`b₀ = 1` and `a₀ = 1`, contradicting the first condition, so the last probability is 0.
The largest Hardy probability over all states and observables is `(5√5 − 11)/2 ≈ 0.09`.

**Setting and assumptions.**
* Finite dimensions, explicit coordinates. Qubit operators are `Matrix (Fin 2) (Fin 2) ℂ`;
  two-qubit operators are Mathlib Kronecker products `A ⊗ₖ B` on index type `Fin 2 × Fin 2`.
  Mathlib has no Pauli matrices, so `pmPauliX/Y/Z` are defined here.
* Noncontextual value assignment (`IsMerminPeresValueAssignment`): one real value `v A` per
  observable `A` (the same in its row and its column), such that whenever a row or column triple
  multiplies to `s • I` the values multiply to `s`. Values `±1` are not required (the no-go holds
  without them, so it covers the `±1` case).
* A two-qubit pure state is given by its coefficient matrix `C` (`ψ = ∑ Cᵢⱼ |i⟩ ⊗ |j⟩`), normalized
  by `∑ |Cᵢⱼ|² = 1`. Entangled = not a product `aᵢ bⱼ`; maximally entangled = Alice's reduced
  density matrix `C Cᴴ` equals `I/2`.
* Projective measurements: a dichotomic observable is a rank-one projector `P = |u⟩⟨u|`
  (`‖u‖ = 1`), outcome 1 ↦ `P`, outcome 0 ↦ `1 − P`; joint probabilities follow the Born rule
  `⟨ψ, (P ⊗ Q) ψ⟩`.
* Local deterministic hidden variables (`lhvProb`): a measure `μ` on a measurable space `Λ` and
  response functions `A x λ`, `B y λ ∈ {0, 1}` (Bool) depending only on the local setting and `λ`;
  joint probabilities `μ {λ | A x λ = a ∧ B y λ = b}`. No measurability of the response functions
  is needed.

**Not covered.** Stochastic (non-deterministic) local hidden-variable models are not treated
directly (they reduce to deterministic ones by Fine's theorem, not formalized here); the converse
statements (product and maximally entangled states admit no Hardy argument) are not formalized;
the bound `hardy_prob_le` is proved for rank-one projective observables, not for the trivial
observables `0`, `I` or for POVMs; Hardy's ladder and multi-party/higher-dimensional versions, the
Kochen–Specker theorem in general (QA-12) and the Pusey–Barrett–Rudolph theorem are not covered.
QI-78.1 states the same square symbolically, as a sign-assignment count on Pauli words; here the
square is realized by 4 × 4 complex matrices.

Catalogue id QA-20 (propositions QA-20.1–QA-20.8).
-/

namespace Coelestis.AdvancedQuantum

open Matrix Complex MeasureTheory
open scoped Kronecker ComplexConjugate

/-- Pauli matrix `σ_x`. -/
def pmPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σ_y`. -/
def pmPauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- Pauli matrix `σ_z`. -/
def pmPauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The Mermin–Peres magic square of two-qubit observables (rows `i`, columns `j`), as 4 × 4
complex matrices on `ℂ² ⊗ ℂ²` (index type `Fin 2 × Fin 2`):
```
  X⊗1   1⊗X   X⊗X
  1⊗Z   Z⊗1   Z⊗Z
  X⊗Z   Z⊗X   Y⊗Y
```
-/
def merminPeresSquare : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![![pmPauliX ⊗ₖ 1, 1 ⊗ₖ pmPauliX, pmPauliX ⊗ₖ pmPauliX],
    ![1 ⊗ₖ pmPauliZ, pmPauliZ ⊗ₖ 1, pmPauliZ ⊗ₖ pmPauliZ],
    ![pmPauliX ⊗ₖ pmPauliZ, pmPauliZ ⊗ₖ pmPauliX, pmPauliY ⊗ₖ pmPauliY]]

/-- The sign of the product of column `j`: `+1, +1, −1`. -/
def merminPeresColumnSign : Fin 3 → ℝ := ![1, 1, -1]

/-- **QA-20.1 · The magic-square observables.** Each of the nine entries is Hermitian and squares
to the identity (so its eigenvalues are `±1`). -/
theorem merminPeresSquare_observable (i j : Fin 3) :
    (merminPeresSquare i j).IsHermitian ∧ merminPeresSquare i j * merminPeresSquare i j = 1 := by
  sorry

/-- **QA-20.2 · Compatibility.** The three observables in each row, and the three in each column,
commute pairwise. -/
theorem merminPeresSquare_commute (i j k : Fin 3) :
    Commute (merminPeresSquare i j) (merminPeresSquare i k) ∧
      Commute (merminPeresSquare j i) (merminPeresSquare k i) := by
  sorry

/-- **QA-20.3 · Products.** Every row multiplies to `+I`; the columns multiply to `+I`, `+I`, `−I`. -/
theorem merminPeresSquare_products :
    (∀ i, merminPeresSquare i 0 * merminPeresSquare i 1 * merminPeresSquare i 2 = 1) ∧
      ∀ j, merminPeresSquare 0 j * merminPeresSquare 1 j * merminPeresSquare 2 j =
        ((merminPeresColumnSign j : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  sorry

/-- A **noncontextual value assignment respecting the product rule** on the magic square: a
single real value `v A` for every observable `A` (so the value of `A` does not depend on the row or
column in which it is measured), such that whenever the three commuting observables of a row or of
a column multiply to `s • I`, their values multiply to `s`. (Values `±1` are not required; the
no-go holds without that.) -/
def IsMerminPeresValueAssignment (v : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → ℝ) : Prop :=
  (∀ (i : Fin 3) (s : ℝ),
      merminPeresSquare i 0 * merminPeresSquare i 1 * merminPeresSquare i 2 = (s : ℂ) • 1 →
        v (merminPeresSquare i 0) * v (merminPeresSquare i 1) * v (merminPeresSquare i 2) = s) ∧
    ∀ (j : Fin 3) (s : ℝ),
      merminPeresSquare 0 j * merminPeresSquare 1 j * merminPeresSquare 2 j = (s : ℂ) • 1 →
        v (merminPeresSquare 0 j) * v (merminPeresSquare 1 j) * v (merminPeresSquare 2 j) = s

/-- **QA-20.4 · Mermin–Peres theorem.** No noncontextual value assignment respects the product
rule in all six rows and columns of the magic square. -/
theorem merminPeres_no_value_assignment :
    ¬ ∃ v : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → ℝ, IsMerminPeresValueAssignment v := by
  sorry

/-- Squared norm `|u₀|² + |u₁|²` of a qubit vector. -/
def qubitNormSq (u : Fin 2 → ℂ) : ℝ := normSq (u 0) + normSq (u 1)

/-- The projector `|u⟩⟨u|` (rank one when `u` is a unit vector). -/
def qubitProj (u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec u (star u)

/-- A rank-one orthogonal projector on `ℂ²`: `P = |u⟩⟨u|` with `‖u‖ = 1`. A dichotomic projective
observable with outcomes `1` (projector `P`) and `0` (projector `1 − P`). -/
def IsQubitRankOneProjector (P : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ u : Fin 2 → ℂ, qubitNormSq u = 1 ∧ P = qubitProj u

/-- The projector for outcome `a` of the dichotomic observable `P`: `P` for `true` (outcome 1),
`1 − P` for `false` (outcome 0). -/
def outcomeProjector (P : Matrix (Fin 2) (Fin 2) ℂ) (a : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a then P else 1 - P

/-- The two-qubit vector `ψ = ∑ C i j |i⟩ ⊗ |j⟩` with coefficient matrix `C`. -/
def twoQubitVec (C : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 × Fin 2 → ℂ := fun p => C p.1 p.2

/-- Born-rule joint probability `⟨ψ, (P ⊗ Q) ψ⟩` for Alice's projector `P` and Bob's `Q`. -/
def hardyBornProb (C P Q : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (star (twoQubitVec C) ⬝ᵥ ((P ⊗ₖ Q) *ᵥ twoQubitVec C)).re

/-- The quantum probability of outcomes `a, b` for settings `x, y`, when Alice's observables are
`PA 0, PA 1` and Bob's are `PB 0, PB 1`. -/
def hardyQuantumProb (C : Matrix (Fin 2) (Fin 2) ℂ) (PA PB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Fin 2) (a b : Bool) : ℝ :=
  hardyBornProb C (outcomeProjector (PA x) a) (outcomeProjector (PB y) b)

/-- The state is normalized: `∑ |C i j|² = 1`. -/
def IsNormalizedTwoQubit (C : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∑ i, ∑ j, normSq (C i j) = 1

/-- The state is a product state `a ⊗ b`. -/
def IsProductTwoQubit (C : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ a b : Fin 2 → ℂ, ∀ i j, C i j = a i * b j

/-- The state is maximally entangled: Alice's reduced density matrix `C Cᴴ` is `I / 2`. -/
def IsMaximallyEntangledTwoQubit (C : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  C * Cᴴ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- **Hardy's conditions** on a table of joint probabilities `p x y a b` (settings `x, y ∈ {0, 1}`,
outcomes `a, b`): `P(a₀ = 1, b₀ = 1) = 0`, `P(a₁ = 1, b₀ = 0) = 0`, `P(a₀ = 0, b₁ = 1) = 0`, and
`P(a₁ = 1, b₁ = 1) > 0`. -/
def HardyConditions (p : Fin 2 → Fin 2 → Bool → Bool → ℝ) : Prop :=
  p 0 0 true true = 0 ∧ p 1 0 true false = 0 ∧ p 0 1 false true = 0 ∧ 0 < p 1 1 true true

/-- Joint probabilities of a **local deterministic hidden-variable model**: hidden variable
`λ ∈ Λ` distributed by `μ`, Alice's outcome `A x λ` depends only on her setting `x` and `λ`, Bob's
`B y λ` only on his setting `y` and `λ`. -/
def lhvProb {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) (A B : Fin 2 → Λ → Bool)
    (x y : Fin 2) (a b : Bool) : ℝ :=
  (μ {l | A x l = a ∧ B y l = b}).toReal

/-- **QA-20.5 · Local deterministic models obey Hardy's logic.** No local deterministic
hidden-variable model (with a finite measure) satisfies Hardy's conditions: the three zero
probabilities force `P(a₁ = 1, b₁ = 1) = 0`. -/
theorem lhv_not_hardy {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) [IsFiniteMeasure μ]
    (A B : Fin 2 → Λ → Bool) : ¬ HardyConditions (lhvProb μ A B) := by
  sorry

/-- The amplitude `⟨u ⊗ v, ψ⟩ = ∑ conj uᵢ conj vⱼ Cᵢⱼ`. -/
def hardyAmp (C : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (u i) * conj (v j) * C i j

/-- **QA-20.7 · Hardy's maximum.** For every normalized two-qubit state and rank-one projective
observables obeying the three Hardy zero conditions, `P(a₁ = 1, b₁ = 1) ≤ (5√5 − 11)/2`. -/
theorem hardy_prob_le (C : Matrix (Fin 2) (Fin 2) ℂ) (hNorm : IsNormalizedTwoQubit C)
    (PA PB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hPA : ∀ x, IsQubitRankOneProjector (PA x))
    (hPB : ∀ y, IsQubitRankOneProjector (PB y))
    (h00 : hardyQuantumProb C PA PB 0 0 true true = 0)
    (h10 : hardyQuantumProb C PA PB 1 0 true false = 0)
    (h01 : hardyQuantumProb C PA PB 0 1 false true = 0) :
    hardyQuantumProb C PA PB 1 1 true true ≤ (5 * Real.sqrt 5 - 11) / 2 := by
  sorry

/-- **QA-20.8 · Hardy's maximum is attained.** With `s = (√5 − 1)/2` (so `s² + s = 1`) and
`t = √s`, the state `ψ = −s |01⟩ − s |10⟩ + s t |11⟩` and the observables `u₀ = v₀ = |0⟩`,
`u₁ = v₁ = s |0⟩ + t |1⟩` satisfy Hardy's conditions with `P(a₁ = 1, b₁ = 1) = s⁵ = (5√5 − 11)/2`. -/
theorem hardy_prob_max_attained :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (PA PB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      IsNormalizedTwoQubit C ∧ (∀ x, IsQubitRankOneProjector (PA x)) ∧
        (∀ y, IsQubitRankOneProjector (PB y)) ∧ HardyConditions (hardyQuantumProb C PA PB) ∧
          hardyQuantumProb C PA PB 1 1 true true = (5 * Real.sqrt 5 - 11) / 2 := by
  sorry

/-- **QA-20.6 · Hardy's theorem (nonlocality without inequalities).** For every normalized
two-qubit pure state that is entangled (not a product state) and not maximally entangled, there
are rank-one projective observables `PA 0, PA 1` for Alice and `PB 0, PB 1` for Bob whose quantum
probabilities satisfy Hardy's conditions; hence no local deterministic hidden-variable model
(any probability space `Λ`) reproduces these probabilities. -/
theorem hardy_nonlocality (C : Matrix (Fin 2) (Fin 2) ℂ) (hNorm : IsNormalizedTwoQubit C)
    (hEnt : ¬ IsProductTwoQubit C) (hNotMax : ¬ IsMaximallyEntangledTwoQubit C) :
    ∃ PA PB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ x, IsQubitRankOneProjector (PA x)) ∧ (∀ y, IsQubitRankOneProjector (PB y)) ∧
        HardyConditions (hardyQuantumProb C PA PB) ∧
          ∀ (Λ : Type) [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ]
            (A B : Fin 2 → Λ → Bool), lhvProb μ A B ≠ hardyQuantumProb C PA PB := by
  sorry

end Coelestis.AdvancedQuantum
