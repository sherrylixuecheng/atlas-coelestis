import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# QA-20 · Mermin–Peres magic square and Hardy's paradox (proof)

Proofs of the statements in `CoelestisStatements/AdvancedQuantum/HardyMerminPeres.lean`, under the
same names. Catalogue id QA-20 (propositions QA-20.1–QA-20.8).

**Proof sketch.**
* *Mermin–Peres.* The nine observables are Kronecker products of Pauli matrices, so every product
  and commutator reduces, by `Matrix.mul_kronecker_mul`, to 2 × 2 Pauli identities checked entry
  by entry. A value map respecting the six product rules gives row products `1, 1, 1` and column
  products `1, 1, −1`; both triple products equal the product of all nine values, so `1 = −1`.
* *Local deterministic bound.* If `a₂ = 1` and `b₂ = 1` then `b₁ = 1` (else `{a₂ = 1, b₁ = 0}`),
  `a₁ = 1` (else `{a₁ = 0, b₂ = 1}`), so `{a₁ = 1, b₁ = 1}` occurs. The event `{a₂ = b₂ = 1}` is
  covered by three null events.
* *Hardy construction.* Write the state as a coefficient matrix `C` and `H = C Cᴴ` (Alice's reduced
  density matrix). With `amp C u v = ⟨u ⊗ v, ψ⟩`, choose `u₂ = w` with `w` not an eigenvector of `H`
  (one of `e₀, e₁, e₀ + e₁` works unless `H = I/2`), `u₁ = (Hw)^⊥`, `v₁ = Cᵀ w̄`,
  `v₂ = conj (adj C · u₁)`. Then the three Hardy amplitudes vanish identically and
  `amp C u₂ v₂ = det C · ⟨w, (Hw)^⊥⟩ ≠ 0`; a product state is exactly `det C = 0`. Normalizing the
  four vectors only rescales amplitudes by positive reals.
* *Maximum.* Expand in the product basis `{u₁, u₁^⊥} ⊗ {v₁, v₁^⊥}`: with `p, p', q, q'` the
  coefficients of `u₂, v₂` and `α, β, γ` the state amplitudes, the Hardy conditions give
  `p α = −p' γ`, `q β = −q' γ` and `amp C u₂ v₂ = −p' q' γ`. With `x = |p|²`, `y = |q|²` the
  normalization gives `|γ|² (x + y − x y) ≤ x y`, so `P ≤ x y (1 − x)(1 − y) / (x + y − x y)`;
  with `m = √(x y)` this is `≤ m (1 − m)² / (2 − m)`, and
  `m (1 − m)² − c (2 − m) = (m − m₀)² (m − (√5 − 1))` with `m₀ = (3 − √5)/2`, `c = (5√5 − 11)/2`.
-/

namespace Coelestis.AdvancedQuantum

open Matrix Complex MeasureTheory
open scoped Kronecker ComplexConjugate

/-! ## Mermin–Peres magic square -/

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

section Pauli

@[simp] lemma merminPeresSquare_00 : merminPeresSquare 0 0 = pmPauliX ⊗ₖ 1 := rfl

@[simp] lemma merminPeresSquare_01 : merminPeresSquare 0 1 = 1 ⊗ₖ pmPauliX := rfl

@[simp] lemma merminPeresSquare_02 : merminPeresSquare 0 2 = pmPauliX ⊗ₖ pmPauliX := rfl

@[simp] lemma merminPeresSquare_10 : merminPeresSquare 1 0 = 1 ⊗ₖ pmPauliZ := rfl

@[simp] lemma merminPeresSquare_11 : merminPeresSquare 1 1 = pmPauliZ ⊗ₖ 1 := rfl

@[simp] lemma merminPeresSquare_12 : merminPeresSquare 1 2 = pmPauliZ ⊗ₖ pmPauliZ := rfl

@[simp] lemma merminPeresSquare_20 : merminPeresSquare 2 0 = pmPauliX ⊗ₖ pmPauliZ := rfl

@[simp] lemma merminPeresSquare_21 : merminPeresSquare 2 1 = pmPauliZ ⊗ₖ pmPauliX := rfl

@[simp] lemma merminPeresSquare_22 : merminPeresSquare 2 2 = pmPauliY ⊗ₖ pmPauliY := rfl

lemma pmPauliX_mul_self : pmPauliX * pmPauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pmPauliX]

lemma pmPauliY_mul_self : pmPauliY * pmPauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pmPauliY]

lemma pmPauliZ_mul_self : pmPauliZ * pmPauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pmPauliZ]

lemma pmPauliX_anticomm_Z : pmPauliX * pmPauliZ = -(pmPauliZ * pmPauliX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pmPauliX, pmPauliZ]

lemma pmPauliX_anticomm_Y : pmPauliX * pmPauliY = -(pmPauliY * pmPauliX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pmPauliX, pmPauliY]

lemma pmPauliZ_anticomm_Y : pmPauliZ * pmPauliY = -(pmPauliY * pmPauliZ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pmPauliZ, pmPauliY]

private lemma pmPauliZ_anticomm_X : pmPauliZ * pmPauliX = -(pmPauliX * pmPauliZ) := by
  rw [pmPauliX_anticomm_Z, neg_neg]

private lemma pmPauliY_anticomm_X : pmPauliY * pmPauliX = -(pmPauliX * pmPauliY) := by
  rw [pmPauliX_anticomm_Y, neg_neg]

private lemma pmPauliY_anticomm_Z : pmPauliY * pmPauliZ = -(pmPauliZ * pmPauliY) := by
  rw [pmPauliZ_anticomm_Y, neg_neg]

lemma pmPauliXZY : pmPauliX * pmPauliZ * pmPauliY = (-I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pmPauliX, pmPauliZ, pmPauliY, Matrix.mul_apply]

lemma pmPauliZXY : pmPauliZ * pmPauliX * pmPauliY = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pmPauliX, pmPauliZ, pmPauliY, Matrix.mul_apply]

lemma pmPauliX_isHermitian : pmPauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pmPauliX]

lemma pmPauliY_isHermitian : pmPauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pmPauliY]

lemma pmPauliZ_isHermitian : pmPauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pmPauliZ]

lemma kron_commute_of_commute {A B C D : Matrix (Fin 2) (Fin 2) ℂ} (hAC : Commute A C)
    (hBD : Commute B D) : Commute (A ⊗ₖ B) (C ⊗ₖ D) := by
  unfold Commute SemiconjBy
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hAC.eq, hBD.eq]

lemma kron_commute_of_anticommute {A B C D : Matrix (Fin 2) (Fin 2) ℂ} (hAC : A * C = -(C * A))
    (hBD : B * D = -(D * B)) : Commute (A ⊗ₖ B) (C ⊗ₖ D) := by
  unfold Commute SemiconjBy
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hAC, hBD]
  ext; simp [kroneckerMap_apply]

lemma isHermitian_kron {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  unfold IsHermitian at *
  rw [conjTranspose_kronecker, hA, hB]

end Pauli

/-- **QA-20.1 · The magic-square observables.** Each of the nine entries is Hermitian and squares
to the identity (so its eigenvalues are `±1`). -/
theorem merminPeresSquare_observable (i j : Fin 3) :
    (merminPeresSquare i j).IsHermitian ∧ merminPeresSquare i j * merminPeresSquare i j = 1 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := isHermitian_one
  have hX := pmPauliX_isHermitian
  have hY := pmPauliY_isHermitian
  have hZ := pmPauliZ_isHermitian
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, merminPeresSquare_00,
      merminPeresSquare_01, merminPeresSquare_02, merminPeresSquare_10, merminPeresSquare_11,
      merminPeresSquare_12, merminPeresSquare_20, merminPeresSquare_21, merminPeresSquare_22] <;>
    refine ⟨isHermitian_kron (by assumption) (by assumption), ?_⟩ <;>
    rw [← mul_kronecker_mul] <;>
    simp [pmPauliX_mul_self, pmPauliY_mul_self, pmPauliZ_mul_self]

/-- **QA-20.2 · Compatibility.** The three observables in each row, and the three in each column,
commute pairwise. -/
theorem merminPeresSquare_commute (i j k : Fin 3) :
    Commute (merminPeresSquare i j) (merminPeresSquare i k) ∧
      Commute (merminPeresSquare j i) (merminPeresSquare k i) := by
  have hc : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, (A = 1 ∨ B = 1 ∨ A = B) → Commute A B := by
    rintro A B (rfl | rfl | rfl)
    exacts [Commute.one_left _, Commute.one_right _, Commute.refl _]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, merminPeresSquare_00,
      merminPeresSquare_01, merminPeresSquare_02, merminPeresSquare_10, merminPeresSquare_11,
      merminPeresSquare_12, merminPeresSquare_20, merminPeresSquare_21, merminPeresSquare_22] <;>
    refine ⟨?_, ?_⟩ <;>
    first
    | (refine kron_commute_of_commute (hc _ _ ?_) (hc _ _ ?_) <;>
        first
        | exact Or.inl (by with_reducible rfl)
        | exact Or.inr (Or.inl (by with_reducible rfl))
        | exact Or.inr (Or.inr (by with_reducible rfl)))
    | (refine kron_commute_of_anticommute ?_ ?_ <;>
        first
        | with_reducible exact pmPauliX_anticomm_Z | with_reducible exact pmPauliX_anticomm_Y
        | with_reducible exact pmPauliZ_anticomm_Y | with_reducible exact pmPauliZ_anticomm_X
        | with_reducible exact pmPauliY_anticomm_X | with_reducible exact pmPauliY_anticomm_Z)

/-- **QA-20.3 · Products.** Every row multiplies to `+I`; the columns multiply to `+I`, `+I`, `−I`. -/
theorem merminPeresSquare_products :
    (∀ i, merminPeresSquare i 0 * merminPeresSquare i 1 * merminPeresSquare i 2 = 1) ∧
      ∀ j, merminPeresSquare 0 j * merminPeresSquare 1 j * merminPeresSquare 2 j =
        ((merminPeresColumnSign j : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, merminPeresSquare_00,
        merminPeresSquare_01, merminPeresSquare_02, merminPeresSquare_10, merminPeresSquare_11,
        merminPeresSquare_12, merminPeresSquare_20, merminPeresSquare_21,
        merminPeresSquare_22] <;>
      rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    · simp [pmPauliX_mul_self]
    · simp [pmPauliZ_mul_self]
    · rw [pmPauliXZY, pmPauliZXY, smul_kronecker, kronecker_smul, smul_smul, one_kronecker_one]
      simp
  · fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, merminPeresSquare_00,
        merminPeresSquare_01, merminPeresSquare_02, merminPeresSquare_10, merminPeresSquare_11,
        merminPeresSquare_12, merminPeresSquare_20, merminPeresSquare_21,
        merminPeresSquare_22] <;>
      rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    · simp [pmPauliX_mul_self, pmPauliZ_mul_self, merminPeresColumnSign]
    · simp [pmPauliX_mul_self, pmPauliZ_mul_self, merminPeresColumnSign]
    · have hXZY : pmPauliX * pmPauliZ * pmPauliY = (-I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
        pmPauliXZY
      rw [hXZY, smul_kronecker, kronecker_smul, smul_smul, one_kronecker_one]
      simp [merminPeresColumnSign]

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
  rintro ⟨v, hRow, hCol⟩
  obtain ⟨hR, hC⟩ := merminPeresSquare_products
  have hr : ∀ i, v (merminPeresSquare i 0) * v (merminPeresSquare i 1) *
      v (merminPeresSquare i 2) = 1 := fun i => hRow i 1 (by rw [hR i]; simp)
  have hc : ∀ j, v (merminPeresSquare 0 j) * v (merminPeresSquare 1 j) *
      v (merminPeresSquare 2 j) = merminPeresColumnSign j := fun j => hCol j _ (hC j)
  have e : (v (merminPeresSquare 0 0) * v (merminPeresSquare 0 1) * v (merminPeresSquare 0 2)) *
      (v (merminPeresSquare 1 0) * v (merminPeresSquare 1 1) * v (merminPeresSquare 1 2)) *
      (v (merminPeresSquare 2 0) * v (merminPeresSquare 2 1) * v (merminPeresSquare 2 2)) =
      (v (merminPeresSquare 0 0) * v (merminPeresSquare 1 0) * v (merminPeresSquare 2 0)) *
      (v (merminPeresSquare 0 1) * v (merminPeresSquare 1 1) * v (merminPeresSquare 2 1)) *
      (v (merminPeresSquare 0 2) * v (merminPeresSquare 1 2) * v (merminPeresSquare 2 2)) := by
    ring
  rw [hr 0, hr 1, hr 2, hc 0, hc 1, hc 2] at e
  norm_num [merminPeresColumnSign] at e

/-! ## Hardy's paradox -/

/-- Squared norm `|u₀|² + |u₁|²` of a qubit vector. -/
def qubitNormSq (u : Fin 2 → ℂ) : ℝ := normSq (u 0) + normSq (u 1)

/-- Inner product `⟨a, b⟩ = conj a₀ b₀ + conj a₁ b₁` on `ℂ²` (conjugate-linear in `a`). -/
private def qubitInner (a b : Fin 2 → ℂ) : ℂ := conj (a 0) * b 0 + conj (a 1) * b 1

/-- The orthogonal vector `u^⊥ = (−conj u₁, conj u₀)`. -/
private def qubitPerp (u : Fin 2 → ℂ) : Fin 2 → ℂ := ![-conj (u 1), conj (u 0)]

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
  rintro ⟨h00, h10, h01, hpos⟩
  have null : ∀ x y a b, lhvProb μ A B x y a b = 0 → μ {l | A x l = a ∧ B y l = b} = 0 := by
    intro x y a b h
    rcases (ENNReal.toReal_eq_zero_iff _).1 h with h | h
    · exact h
    · exact absurd h (measure_ne_top μ _)
  have hsub : {l | A 1 l = true ∧ B 1 l = true} ⊆
      ({l | A 0 l = true ∧ B 0 l = true} ∪ {l | A 1 l = true ∧ B 0 l = false}) ∪
        {l | A 0 l = false ∧ B 1 l = true} := by
    rintro l ⟨hA, hB⟩
    cases hB0 : B 0 l <;> cases hA0 : A 0 l <;> simp_all
  have hz : μ {l | A 1 l = true ∧ B 1 l = true} = 0 :=
    measure_mono_null hsub (measure_union_null (measure_union_null (null _ _ _ _ h00)
      (null _ _ _ _ h10)) (null _ _ _ _ h01))
  simp [lhvProb, hz] at hpos

/-! ### Qubit vectors, projectors and amplitudes -/

/-- The amplitude `⟨u ⊗ v, ψ⟩ = ∑ conj uᵢ conj vⱼ Cᵢⱼ`. -/
def hardyAmp (C : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (u i) * conj (v j) * C i j

/-- Outcome vector: `u` for outcome 1 (`true`), `u^⊥` for outcome 0. -/
private def outcomeVec (u : Fin 2 → ℂ) (a : Bool) : Fin 2 → ℂ := if a then u else qubitPerp u

private lemma qubitNormSq_eq_one_iff {u : Fin 2 → ℂ} :
    qubitNormSq u = 1 ↔ u 0 * conj (u 0) + u 1 * conj (u 1) = 1 := by
  rw [mul_conj, mul_conj, qubitNormSq]
  exact_mod_cast Iff.rfl

lemma qubitProj_isHermitian (u : Fin 2 → ℂ) : (qubitProj u).IsHermitian := by
  ext i j
  simp [qubitProj, vecMulVec_apply, mul_comm]

lemma qubitProj_mul_self {u : Fin 2 → ℂ} (hu : qubitNormSq u = 1) :
    qubitProj u * qubitProj u = qubitProj u := by
  have h := qubitNormSq_eq_one_iff.1 hu
  ext i j
  simp only [qubitProj, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_two, Pi.star_apply,
    RCLike.star_def]
  linear_combination (u i * conj (u j)) * h

lemma one_sub_qubitProj {u : Fin 2 → ℂ} (hu : qubitNormSq u = 1) :
    1 - qubitProj u = qubitProj (qubitPerp u) := by
  have h := qubitNormSq_eq_one_iff.1 hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitProj, qubitPerp, vecMulVec_apply] <;>
    first | ring1 | linear_combination h | linear_combination -h

lemma qubitNormSq_qubitPerp (u : Fin 2 → ℂ) : qubitNormSq (qubitPerp u) = qubitNormSq u := by
  simp [qubitNormSq, qubitPerp, add_comm]

lemma hardyBornProb_qubitProj (C : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    hardyBornProb C (qubitProj u) (qubitProj v) = normSq (hardyAmp C u v) := by
  have h : star (twoQubitVec C) ⬝ᵥ ((qubitProj u ⊗ₖ qubitProj v) *ᵥ twoQubitVec C) =
      (normSq (hardyAmp C u v) : ℂ) := by
    rw [normSq_eq_conj_mul_self]
    simp only [dotProduct, mulVec, twoQubitVec, kroneckerMap_apply, qubitProj, vecMulVec_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, hardyAmp, map_add,
      map_mul, conj_conj]
    ring
  rw [hardyBornProb, h, ofReal_re]

/-- Probabilities of rank-one observables are squared amplitudes. -/
lemma hardyQuantumProb_eq {C : Matrix (Fin 2) (Fin 2) ℂ} {U V : Fin 2 → Fin 2 → ℂ}
    (hU : ∀ x, qubitNormSq (U x) = 1) (hV : ∀ y, qubitNormSq (V y) = 1) (x y : Fin 2)
    (a b : Bool) :
    hardyQuantumProb C (fun x => qubitProj (U x)) (fun y => qubitProj (V y)) x y a b =
      normSq (hardyAmp C (outcomeVec (U x) a) (outcomeVec (V y) b)) := by
  cases a <;> cases b <;>
    simp [hardyQuantumProb, outcomeProjector, outcomeVec, one_sub_qubitProj (hU x),
      one_sub_qubitProj (hV y), hardyBornProb_qubitProj]

lemma hardyAmp_smul (C : Matrix (Fin 2) (Fin 2) ℂ) (c d : ℂ) (u v : Fin 2 → ℂ) :
    hardyAmp C (c • u) (d • v) = conj c * conj d * hardyAmp C u v := by
  simp only [hardyAmp, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

lemma qubitPerp_smul (c : ℂ) (u : Fin 2 → ℂ) : qubitPerp (c • u) = conj c • qubitPerp u := by
  ext i; fin_cases i <;> simp [qubitPerp]

lemma qubitNormSq_smul (c : ℂ) (u : Fin 2 → ℂ) :
    qubitNormSq (c • u) = normSq c * qubitNormSq u := by
  simp [qubitNormSq]; ring

lemma qubitNormSq_nonneg (u : Fin 2 → ℂ) : 0 ≤ qubitNormSq u :=
  add_nonneg (normSq_nonneg _) (normSq_nonneg _)

lemma eq_zero_of_qubitNormSq_eq_zero {u : Fin 2 → ℂ} (h : qubitNormSq u = 0) : u = 0 := by
  have h0 : normSq (u 0) = 0 := by
    have := normSq_nonneg (u 0); have := normSq_nonneg (u 1); unfold qubitNormSq at h; linarith
  have h1 : normSq (u 1) = 0 := by
    have := normSq_nonneg (u 0); have := normSq_nonneg (u 1); unfold qubitNormSq at h; linarith
  ext i; fin_cases i
  · exact normSq_eq_zero.1 h0
  · exact normSq_eq_zero.1 h1

/-- Normalization `u / ‖u‖`. -/
private noncomputable def qubitNormalize (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (((Real.sqrt (qubitNormSq u))⁻¹ : ℝ) : ℂ) • u

lemma qubitNormSq_qubitNormalize {u : Fin 2 → ℂ} (hu : qubitNormSq u ≠ 0) :
    qubitNormSq (qubitNormalize u) = 1 := by
  have hpos : 0 < qubitNormSq u := lt_of_le_of_ne (qubitNormSq_nonneg u) (Ne.symm hu)
  rw [qubitNormalize, qubitNormSq_smul, normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hpos.le,
    inv_mul_cancel₀ hu]

/-- Normalizing rescales amplitudes by a nonzero factor. -/
lemma hardyAmp_qubitNormalize (C : Matrix (Fin 2) (Fin 2) ℂ) {u v : Fin 2 → ℂ}
    (hu : qubitNormSq u ≠ 0) (hv : qubitNormSq v ≠ 0) (a b : Bool) :
    ∃ k : ℂ, k ≠ 0 ∧ hardyAmp C (outcomeVec (qubitNormalize u) a)
      (outcomeVec (qubitNormalize v) b) = k * hardyAmp C (outcomeVec u a) (outcomeVec v b) := by
  have hpu : 0 < qubitNormSq u := lt_of_le_of_ne (qubitNormSq_nonneg u) (Ne.symm hu)
  have hpv : 0 < qubitNormSq v := lt_of_le_of_ne (qubitNormSq_nonneg v) (Ne.symm hv)
  set ku : ℂ := (((Real.sqrt (qubitNormSq u))⁻¹ : ℝ) : ℂ)
  set kv : ℂ := (((Real.sqrt (qubitNormSq v))⁻¹ : ℝ) : ℂ)
  have hku : ku ≠ 0 := by
    simp only [ku, ne_eq, ofReal_eq_zero, inv_eq_zero]; exact (Real.sqrt_pos.2 hpu).ne'
  have hkv : kv ≠ 0 := by
    simp only [kv, ne_eq, ofReal_eq_zero, inv_eq_zero]; exact (Real.sqrt_pos.2 hpv).ne'
  have hov : ∀ (r : ℝ) (w : Fin 2 → ℂ) (c : Bool),
      outcomeVec ((r : ℂ) • w) c = (r : ℂ) • outcomeVec w c := by
    intro r w c
    cases c
    · ext i; fin_cases i <;> simp [outcomeVec, qubitPerp]
    · simp [outcomeVec]
  refine ⟨ku * kv, mul_ne_zero hku hkv, ?_⟩
  simp only [qubitNormalize, ku, kv, hov, hardyAmp_smul, conj_ofReal]

/-! ### Expansion in a product basis -/

lemma hardyAmp_expand_left (C : Matrix (Fin 2) (Fin 2) ℂ) {e : Fin 2 → ℂ}
    (he : qubitNormSq e = 1) (a b : Fin 2 → ℂ) :
    hardyAmp C a b = conj (qubitInner e a) * hardyAmp C e b +
      conj (qubitInner (qubitPerp e) a) * hardyAmp C (qubitPerp e) b := by
  have h := qubitNormSq_eq_one_iff.1 he
  simp only [hardyAmp, qubitInner, qubitPerp, Fin.sum_univ_two, map_add, map_mul, map_neg,
    conj_conj, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-(conj (a 0) * conj (b 0) * C 0 0 + conj (a 0) * conj (b 1) * C 0 1 +
    (conj (a 1) * conj (b 0) * C 1 0 + conj (a 1) * conj (b 1) * C 1 1))) * h

lemma hardyAmp_expand_right (C : Matrix (Fin 2) (Fin 2) ℂ) {f : Fin 2 → ℂ}
    (hf : qubitNormSq f = 1) (a b : Fin 2 → ℂ) :
    hardyAmp C a b = conj (qubitInner f b) * hardyAmp C a f +
      conj (qubitInner (qubitPerp f) b) * hardyAmp C a (qubitPerp f) := by
  have h := qubitNormSq_eq_one_iff.1 hf
  simp only [hardyAmp, qubitInner, qubitPerp, Fin.sum_univ_two, map_add, map_mul, map_neg,
    conj_conj, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-(conj (a 0) * conj (b 0) * C 0 0 + conj (a 0) * conj (b 1) * C 0 1 +
    (conj (a 1) * conj (b 0) * C 1 0 + conj (a 1) * conj (b 1) * C 1 1))) * h

/-- Parseval identity in the orthonormal basis `{e, e^⊥}` of `ℂ²`. -/
lemma normSq_qubitInner_add {e : Fin 2 → ℂ} (he : qubitNormSq e = 1) (a : Fin 2 → ℂ) :
    normSq (qubitInner e a) + normSq (qubitInner (qubitPerp e) a) = qubitNormSq a := by
  have h : normSq (qubitInner e a) + normSq (qubitInner (qubitPerp e) a) =
      qubitNormSq e * qubitNormSq a := by
    simp only [qubitInner, qubitPerp, qubitNormSq, normSq_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
      neg_re, neg_im]
    ring
  rw [h, he, one_mul]

/-- The vector `j ↦ ∑ᵢ conj aᵢ Cᵢⱼ` (Bob's unnormalized conditional state after Alice finds `a`). -/
private def hardyRowVec (C : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun j => ∑ i, conj (a i) * C i j

lemma hardyAmp_eq_qubitInner (C : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2 → ℂ) :
    hardyAmp C a b = qubitInner b (hardyRowVec C a) := by
  simp only [hardyAmp, qubitInner, hardyRowVec, Fin.sum_univ_two]
  ring

/-- Normalization in the product basis `{e, e^⊥} ⊗ {f, f^⊥}`. -/
lemma hardyAmp_parseval (C : Matrix (Fin 2) (Fin 2) ℂ) {e f : Fin 2 → ℂ}
    (he : qubitNormSq e = 1) (hf : qubitNormSq f = 1) :
    normSq (hardyAmp C e f) + normSq (hardyAmp C e (qubitPerp f)) +
      normSq (hardyAmp C (qubitPerp e) f) + normSq (hardyAmp C (qubitPerp e) (qubitPerp f)) =
      ∑ i, ∑ j, normSq (C i j) := by
  have h1 := normSq_qubitInner_add hf (hardyRowVec C e)
  have h2 := normSq_qubitInner_add hf (hardyRowVec C (qubitPerp e))
  have col : ∀ (a : Fin 2 → ℂ) j, hardyRowVec C a j = qubitInner a (fun i => C i j) := by
    intro a j; simp [hardyRowVec, qubitInner, Fin.sum_univ_two]
  have h3 := normSq_qubitInner_add he (fun i => C i 0)
  have h4 := normSq_qubitInner_add he (fun i => C i 1)
  simp only [hardyAmp_eq_qubitInner]
  simp only [qubitNormSq, col] at h1 h2 h3 h4
  simp only [Fin.sum_univ_two]
  linarith

/-! ### Hardy's maximum -/

/-- `(5√5 − 11)/2 > 0`. -/
lemma hardyMax_pos : 0 < (5 * Real.sqrt 5 - 11) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have : (2.2 : ℝ) < Real.sqrt 5 := by
    rw [show (2.2 : ℝ) = Real.sqrt (2.2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The one-variable inequality `m²(1 − m)² ≤ c (2m − m²)` on `[0, 1]`, `c = (5√5 − 11)/2`,
from `m (1 − m)² − c (2 − m) = (m − m₀)² (m − (√5 − 1))`, `m₀ = (3 − √5)/2`. -/
private lemma hardy_poly_bound {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    m ^ 2 * (1 - m) ^ 2 ≤ (5 * Real.sqrt 5 - 11) / 2 * (2 * m - m ^ 2) := by
  set r := Real.sqrt 5
  have h5 : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : (2.2 : ℝ) < r := by
    rw [show (2.2 : ℝ) = Real.sqrt (2.2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hid : m ^ 2 * (1 - m) ^ 2 - (5 * r - 11) / 2 * (2 * m - m ^ 2) =
      m * (m - (3 - r) / 2) ^ 2 * (m - (r - 1)) := by
    linear_combination (m * ((3 / 4) * m + (r - 7) / 4)) * h5
  have : m * (m - (3 - r) / 2) ^ 2 * (m - (r - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hm0 (sq_nonneg _)) (by linarith)
  linarith

/-- The two-variable inequality `x y (1 − x)(1 − y) ≤ c (x + y − x y)` on `[0, 1]²`. -/
private lemma hardy_two_var_bound {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    x * y * ((1 - x) * (1 - y)) ≤ (5 * Real.sqrt 5 - 11) / 2 * (x + y - x * y) := by
  set m := Real.sqrt (x * y)
  have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm2 : m ^ 2 = x * y := Real.sq_sqrt hxy
  have hm1 : m ≤ 1 := by nlinarith [mul_le_mul hx1 hy1 hy0 zero_le_one]
  have hsum : 2 * m ≤ x + y := by nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2 * m)]
  have hc := hardyMax_pos
  have hprod : (1 - x) * (1 - y) ≤ (1 - m) ^ 2 := by nlinarith
  have hD : 2 * m - m ^ 2 ≤ x + y - x * y := by nlinarith
  calc x * y * ((1 - x) * (1 - y)) = m ^ 2 * ((1 - x) * (1 - y)) := by rw [hm2]
    _ ≤ m ^ 2 * (1 - m) ^ 2 := mul_le_mul_of_nonneg_left hprod (sq_nonneg m)
    _ ≤ (5 * Real.sqrt 5 - 11) / 2 * (2 * m - m ^ 2) := hardy_poly_bound hm0 hm1
    _ ≤ (5 * Real.sqrt 5 - 11) / 2 * (x + y - x * y) := mul_le_mul_of_nonneg_left hD hc.le

/-- The real optimization behind Hardy's maximum. `x = |p|²`, `y = |q|²` are the overlaps of
`u₂, v₂` with `u₁, v₁`; `A, B, G` the squared amplitudes `|α|², |β|², |γ|²`. -/
lemma hardy_real_bound {x y A B G : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hG0 : 0 ≤ G) (hA : x * A = (1 - x) * G)
    (hB : y * B = (1 - y) * G) (hsum : A + B + G ≤ 1) :
    (1 - x) * (1 - y) * G ≤ (5 * Real.sqrt 5 - 11) / 2 := by
  have hc := hardyMax_pos
  have hGD : G * (x + y - x * y) ≤ x * y := by
    have e : G * (x + y - x * y) = x * y * (A + B + G) := by
      linear_combination (-y) * hA + (-x) * hB
    rw [e]
    calc x * y * (A + B + G) ≤ x * y * 1 :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg hx0 hy0)
      _ = x * y := mul_one _
  have hDx : x ≤ x + y - x * y := by nlinarith
  rcases eq_or_lt_of_le (le_trans hx0 hDx) with hD | hD
  · -- `x + y − x y = 0` forces `x = y = 0`, then `G = 0`.
    have hx : x = 0 := by linarith
    have hG : G = 0 := by rw [hx] at hA; linarith
    rw [hG, mul_zero]; exact hc.le
  · have key := hardy_two_var_bound hx0 hx1 hy0 hy1
    have hprod : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
    have : (1 - x) * (1 - y) * G * (x + y - x * y) ≤
        (5 * Real.sqrt 5 - 11) / 2 * (x + y - x * y) := by
      calc (1 - x) * (1 - y) * G * (x + y - x * y) = (1 - x) * (1 - y) * (G * (x + y - x * y)) :=
            by ring
        _ ≤ (1 - x) * (1 - y) * (x * y) := mul_le_mul_of_nonneg_left hGD hprod
        _ = x * y * ((1 - x) * (1 - y)) := by ring
        _ ≤ _ := key
    exact le_of_mul_le_mul_right this hD

/-- **QA-20.7 · Hardy's maximum.** For every normalized two-qubit state and rank-one projective
observables obeying the three Hardy zero conditions, `P(a₁ = 1, b₁ = 1) ≤ (5√5 − 11)/2`. -/
theorem hardy_prob_le (C : Matrix (Fin 2) (Fin 2) ℂ) (hNorm : IsNormalizedTwoQubit C)
    (PA PB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hPA : ∀ x, IsQubitRankOneProjector (PA x))
    (hPB : ∀ y, IsQubitRankOneProjector (PB y))
    (h00 : hardyQuantumProb C PA PB 0 0 true true = 0)
    (h10 : hardyQuantumProb C PA PB 1 0 true false = 0)
    (h01 : hardyQuantumProb C PA PB 0 1 false true = 0) :
    hardyQuantumProb C PA PB 1 1 true true ≤ (5 * Real.sqrt 5 - 11) / 2 := by
  choose U hU hPU using hPA
  choose V hV hPV using hPB
  have eA : PA = fun x => qubitProj (U x) := funext hPU
  have eB : PB = fun y => qubitProj (V y) := funext hPV
  subst eA eB
  simp only [hardyQuantumProb_eq hU hV, outcomeVec, ite_true, Bool.false_eq_true, ite_false,
    normSq_eq_zero] at h00 h10 h01 ⊢
  set e := U 0
  set f := V 0
  set p := conj (qubitInner e (U 1))
  set p' := conj (qubitInner (qubitPerp e) (U 1))
  set q := conj (qubitInner f (V 1))
  set q' := conj (qubitInner (qubitPerp f) (V 1))
  set α := hardyAmp C e (qubitPerp f)
  set β := hardyAmp C (qubitPerp e) f
  set γ := hardyAmp C (qubitPerp e) (qubitPerp f)
  have hpα : p * α = -(p' * γ) := by
    have := hardyAmp_expand_left C (hU 0) (U 1) (qubitPerp f)
    rw [h10] at this; linear_combination -this
  have hqβ : q * β + q' * γ = 0 := by
    have := hardyAmp_expand_right C (hV 0) (qubitPerp e) (V 1)
    rw [h01] at this; linear_combination -this
  have hT : hardyAmp C (U 1) (V 1) = -(q' * (p' * γ)) := by
    rw [hardyAmp_expand_left C (hU 0), hardyAmp_expand_right C (hV 0) e (V 1),
      hardyAmp_expand_right C (hV 0) (qubitPerp e) (V 1), h00]
    linear_combination q' * hpα + p' * hqβ
  have hpp : normSq p + normSq p' = 1 := by
    simp only [p, p', normSq_conj]; rw [normSq_qubitInner_add (hU 0), hU 1]
  have hqq : normSq q + normSq q' = 1 := by
    simp only [q, q', normSq_conj]; rw [normSq_qubitInner_add (hV 0), hV 1]
  have hpar := hardyAmp_parseval C (hU 0) (hV 0)
  rw [h00, show ∑ i, ∑ j, normSq (C i j) = 1 from hNorm] at hpar
  have hA : normSq p * normSq α = (1 - normSq p) * normSq γ := by
    rw [← normSq_mul, hpα, normSq_neg, normSq_mul]; congr 1; linarith
  have hB : normSq q * normSq β = (1 - normSq q) * normSq γ := by
    rw [← normSq_mul, show q * β = -(q' * γ) by linear_combination hqβ, normSq_neg, normSq_mul]
    congr 1; linarith
  have hb := hardy_real_bound (normSq_nonneg p) (by linarith [normSq_nonneg p'])
    (normSq_nonneg q) (by linarith [normSq_nonneg q']) (normSq_nonneg γ) hA hB
    (by simp only [map_zero] at hpar; linarith)
  rw [hT, normSq_neg, normSq_mul, normSq_mul]
  calc normSq q' * (normSq p' * normSq γ) = (1 - normSq p) * (1 - normSq q) * normSq γ := by
        rw [show normSq p' = 1 - normSq p by linarith, show normSq q' = 1 - normSq q by linarith]
        ring
    _ ≤ _ := hb

/-- **QA-20.8 · Hardy's maximum is attained.** With `s = (√5 − 1)/2` (so `s² + s = 1`) and
`t = √s`, the state `ψ = −s |01⟩ − s |10⟩ + s t |11⟩` and the observables `u₀ = v₀ = |0⟩`,
`u₁ = v₁ = s |0⟩ + t |1⟩` satisfy Hardy's conditions with `P(a₁ = 1, b₁ = 1) = s⁵ = (5√5 − 11)/2`. -/
theorem hardy_prob_max_attained :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (PA PB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      IsNormalizedTwoQubit C ∧ (∀ x, IsQubitRankOneProjector (PA x)) ∧
        (∀ y, IsQubitRankOneProjector (PB y)) ∧ HardyConditions (hardyQuantumProb C PA PB) ∧
          hardyQuantumProb C PA PB 1 1 true true = (5 * Real.sqrt 5 - 11) / 2 := by
  set s : ℝ := (Real.sqrt 5 - 1) / 2 with hs_def
  set t : ℝ := Real.sqrt s
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : s ^ 2 = 1 - s := by rw [hs_def]; linear_combination (1 / 4 : ℝ) * h5
  have hs0 : 0 ≤ s := by
    have : (1 : ℝ) ≤ Real.sqrt 5 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [hs_def]; linarith
  have ht2 : t ^ 2 = s := Real.sq_sqrt hs0
  set U : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![(s : ℂ), (t : ℂ)]]
  set C : Matrix (Fin 2) (Fin 2) ℂ := !![0, -(s : ℂ); -(s : ℂ), (s : ℂ) * t]
  have hU : ∀ x, qubitNormSq (U x) = 1 := by
    intro x; fin_cases x
    · simp [U, qubitNormSq]
    · simp [U, qubitNormSq, normSq_ofReal]; nlinarith
  have hamp : ∀ a b, hardyQuantumProb C (fun x => qubitProj (U x)) (fun y => qubitProj (U y))
      a b = fun c d => normSq (hardyAmp C (outcomeVec (U a) c) (outcomeVec (U b) d)) := by
    intro a b; funext c d; exact hardyQuantumProb_eq hU hU a b c d
  have ht2c : (t : ℂ) ^ 2 = s := by exact_mod_cast ht2
  have a00 : hardyAmp C (U 0) (U 0) = 0 := by simp [hardyAmp, Fin.sum_univ_two, U, C]
  have a10 : hardyAmp C (U 1) (qubitPerp (U 0)) = 0 := by
    simp [hardyAmp, Fin.sum_univ_two, U, C, qubitPerp]; linear_combination (s : ℂ) * ht2c
  have a01 : hardyAmp C (qubitPerp (U 0)) (U 1) = 0 := by
    simp [hardyAmp, Fin.sum_univ_two, U, C, qubitPerp]; linear_combination (s : ℂ) * ht2c
  have a11 : hardyAmp C (U 1) (U 1) = ((-(s ^ 2 * t) : ℝ) : ℂ) := by
    simp [hardyAmp, Fin.sum_univ_two, U, C]; linear_combination (s * t : ℂ) * ht2c
  have hs : 0 < s := by
    have : (2 : ℝ) < Real.sqrt 5 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hs_def]; linarith
  have ht : 0 < t := Real.sqrt_pos.2 hs
  have hP : normSq (hardyAmp C (U 1) (U 1)) = (5 * Real.sqrt 5 - 11) / 2 := by
    rw [a11, normSq_ofReal]
    have : s ^ 5 = (5 * Real.sqrt 5 - 11) / 2 := by
      have h55 : s ^ 5 = 5 * s - 3 := by linear_combination (s ^ 3 - s ^ 2 + 2 * s - 3) * hs2
      rw [h55, hs_def]; ring
    rw [← this]; nlinarith [ht2]
  refine ⟨C, fun x => qubitProj (U x), fun y => qubitProj (U y), ?_, fun x => ⟨U x, hU x, rfl⟩,
    fun y => ⟨U y, hU y, rfl⟩, ?_, ?_⟩
  · simp only [IsNormalizedTwoQubit, Fin.sum_univ_two, C, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      map_zero, normSq_neg, normSq_ofReal, normSq_mul]
    nlinarith
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hamp] <;> simp only [outcomeVec, ite_true,
      Bool.false_eq_true, ite_false]
    · rw [a00, map_zero]
    · rw [a10, map_zero]
    · rw [a01, map_zero]
    · rw [hP]; exact hardyMax_pos
  · rw [hamp]; simp only [outcomeVec, ite_true]; exact hP

/-! ### Hardy's construction for every entangled, not maximally entangled state -/

/-- A product state has vanishing determinant; contrapositively, entangled states have
`det C ≠ 0`. -/
lemma det_ne_zero_of_not_product {C : Matrix (Fin 2) (Fin 2) ℂ} (hEnt : ¬ IsProductTwoQubit C) :
    C 0 0 * C 1 1 - C 0 1 * C 1 0 ≠ 0 := by
  intro hdet
  apply hEnt
  by_cases h00 : C 0 0 = 0
  · by_cases h01 : C 0 1 = 0
    · refine ⟨![0, 1], ![C 1 0, C 1 1], fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [h00, h01]
    · have h10 : C 1 0 = 0 := by
        rw [h00, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.1 hdet).resolve_left h01
      refine ⟨![1, C 1 1 / C 0 1], ![0, C 0 1], fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [h00, h10, h01]
  · refine ⟨![1, C 1 0 / C 0 0], ![C 0 0, C 0 1], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [h00]
    field_simp
    linear_combination hdet

/-- `(C Cᴴ w)ᵢ = ∑ₖ (∑ⱼ Cᵢⱼ conj Cₖⱼ) wₖ`. -/
private def hardyReducedMulVec (C : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => ∑ k, (∑ j, C i j * conj (C k j)) * w k

/-- If the reduced density matrix `C Cᴴ` is not `I/2`, one of `e₀, e₁, e₀ + e₁` is not an
eigenvector of it. -/
lemma exists_not_eigenvector {C : Matrix (Fin 2) (Fin 2) ℂ} (hNorm : IsNormalizedTwoQubit C)
    (hNotMax : ¬ IsMaximallyEntangledTwoQubit C) :
    ∃ w : Fin 2 → ℂ, w 0 * hardyReducedMulVec C w 1 - w 1 * hardyReducedMulVec C w 0 ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  have h1 := hall ![1, 0]
  have h2 := hall ![0, 1]
  have h3 := hall ![1, 1]
  simp only [hardyReducedMulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero, zero_add, one_mul, zero_mul, sub_zero,
    zero_sub, neg_eq_zero] at h1 h2 h3
  have htr : C 0 0 * conj (C 0 0) + C 0 1 * conj (C 0 1) +
      (C 1 0 * conj (C 1 0) + C 1 1 * conj (C 1 1)) = 1 := by
    simp only [mul_conj]
    have := hNorm
    simp only [IsNormalizedTwoQubit, Fin.sum_univ_two] at this
    exact_mod_cast this
  apply hNotMax
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]
  · linear_combination (1 / 2 : ℂ) * htr - (1 / 2 : ℂ) * h3 + (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2
  · linear_combination h2
  · linear_combination h1
  · linear_combination (1 / 2 : ℂ) * htr + (1 / 2 : ℂ) * h3 - (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2

private lemma hardyAmp_zero_left (C : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2 → ℂ) : hardyAmp C 0 b = 0 := by
  simp [hardyAmp]

private lemma hardyAmp_zero_right (C : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2 → ℂ) :
    hardyAmp C a 0 = 0 := by
  simp [hardyAmp]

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
  have hdet := det_ne_zero_of_not_product hEnt
  obtain ⟨w, hw⟩ := exists_not_eigenvector hNorm hNotMax
  set z := hardyReducedMulVec C w
  set x := qubitPerp z
  set v1 := hardyRowVec C w
  set v2 : Fin 2 → ℂ := fun j => conj (![C 1 1 * x 0 - C 0 1 * x 1, -(C 1 0 * x 0) + C 0 0 * x 1] j)
  -- the four raw amplitudes
  have a00 : hardyAmp C x v1 = 0 := by
    simp only [x, v1, z, hardyAmp, hardyRowVec, hardyReducedMulVec, qubitPerp, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_neg, conj_conj]
    ring
  have a10 : hardyAmp C w (qubitPerp v1) = 0 := by
    simp only [v1, hardyAmp, hardyRowVec, qubitPerp, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, map_mul, map_neg, conj_conj]
    ring
  have a01 : hardyAmp C (qubitPerp x) v2 = 0 := by
    simp only [v2, hardyAmp, qubitPerp, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_neg, conj_conj]
    ring
  have a11' : hardyAmp C w v2 = (C 0 0 * C 1 1 - C 0 1 * C 1 0) * qubitInner w x := by
    simp only [v2, hardyAmp, qubitInner, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, conj_conj]
    ring
  have hinner : qubitInner w x = -conj (w 0 * z 1 - w 1 * z 0) := by
    simp only [x, qubitInner, qubitPerp, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
      map_mul]
    ring
  have a11 : hardyAmp C w v2 ≠ 0 := by
    rw [a11', hinner]
    exact mul_ne_zero hdet (neg_ne_zero.2 ((map_ne_zero _).2 hw))
  -- nonzero vectors
  have hw0 : qubitNormSq w ≠ 0 := fun h => a11 (by
    rw [eq_zero_of_qubitNormSq_eq_zero h, hardyAmp_zero_left])
  have hv20 : qubitNormSq v2 ≠ 0 := fun h => a11 (by
    rw [eq_zero_of_qubitNormSq_eq_zero h, hardyAmp_zero_right])
  have hv10 : qubitNormSq v1 ≠ 0 := fun h => a11 (by
    rw [hardyAmp_eq_qubitInner, show hardyRowVec C w = 0 from eq_zero_of_qubitNormSq_eq_zero h]
    simp [qubitInner])
  have hx0 : qubitNormSq x ≠ 0 := fun h => a11 (by
    rw [a11', eq_zero_of_qubitNormSq_eq_zero h]; simp [qubitInner])
  -- normalized observables
  set U : Fin 2 → Fin 2 → ℂ := ![qubitNormalize x, qubitNormalize w]
  set V : Fin 2 → Fin 2 → ℂ := ![qubitNormalize v1, qubitNormalize v2]
  have hU : ∀ i, qubitNormSq (U i) = 1 := by
    intro i; fin_cases i
    · exact qubitNormSq_qubitNormalize hx0
    · exact qubitNormSq_qubitNormalize hw0
  have hV : ∀ i, qubitNormSq (V i) = 1 := by
    intro i; fin_cases i
    · exact qubitNormSq_qubitNormalize hv10
    · exact qubitNormSq_qubitNormalize hv20
  have prob : ∀ {u v : Fin 2 → ℂ}, qubitNormSq u ≠ 0 → qubitNormSq v ≠ 0 → ∀ a b,
      (normSq (hardyAmp C (outcomeVec (qubitNormalize u) a) (outcomeVec (qubitNormalize v) b)) = 0
        ↔ hardyAmp C (outcomeVec u a) (outcomeVec v b) = 0) := by
    intro u v hu hv a b
    obtain ⟨k, hk, hk'⟩ := hardyAmp_qubitNormalize C hu hv a b
    rw [hk', normSq_eq_zero, mul_eq_zero, or_iff_right hk]
  have hHardy : HardyConditions (hardyQuantumProb C (fun i => qubitProj (U i))
      (fun j => qubitProj (V j))) := by
    simp only [HardyConditions, hardyQuantumProb_eq hU hV]
    refine ⟨(prob hx0 hv10 true true).2 a00, (prob hw0 hv10 true false).2 a10,
      (prob hx0 hv20 false true).2 a01, ?_⟩
    exact lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (fun h => a11 ((prob hw0 hv20 true true).1 h)))
  refine ⟨fun i => qubitProj (U i), fun j => qubitProj (V j), fun i => ⟨U i, hU i, rfl⟩,
    fun j => ⟨V j, hV j, rfl⟩, hHardy, ?_⟩
  intro Λ _ μ _ A B heq
  exact lhv_not_hardy μ A B (heq ▸ hHardy)

end Coelestis.AdvancedQuantum
