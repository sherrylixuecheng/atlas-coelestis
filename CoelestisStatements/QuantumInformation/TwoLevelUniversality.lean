import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# QI-124 · Two-level unitaries generate U(d) (statement)

**Theory.** A *two-level unitary* on `ℂ^d` acts as a `2 × 2` unitary on the span of two
computational basis vectors `e_i, e_j` (`i ≠ j`) and as the identity on all other basis vectors.
Every `d × d` unitary matrix (`d ≥ 2`) is a product of at most `d (d - 1) / 2` two-level
unitaries (the Givens / Reck–Zeilinger elimination, as presented in Nielsen–Chuang §4.5.1).
No separate diagonal phase factor is needed: the remaining `2 × 2` block at the last step is
itself a two-level unitary.

**Setting and conventions.** Matrices are `Matrix (Fin d) (Fin d) ℂ`; unitarity is Mathlib's
`Matrix.unitaryGroup`. `twoLevelEmbed G i j` places the `2 × 2` matrix `G` on rows and
columns `(i, j)`, in that order (`G 0 0` at `(i, i)`, `G 0 1` at `(i, j)`, `G 1 0` at `(j, i)`,
`G 1 1` at `(j, j)`), and the identity elsewhere. `IsTwoLevelUnitary V` says
`V = twoLevelEmbed G i j` for some `i ≠ j` and some `G ∈ U(2)`. The product of a list is
`List.prod` (the first element acts last on a column vector).

**Results.** Two-level unitaries are unitary (QI-124.1). Every `U ∈ U(d)` with `2 ≤ d` equals
`L.prod` for a list `L` of at most `d (d - 1) / 2` two-level unitaries (QI-124.2).

**Not covered here.** The second half of the textbook universality theorem: that every
two-level unitary on `n` qubits is a product of CNOTs and single-qubit gates (Gray-code
reduction to multiply controlled single-qubit gates, and their decomposition). Approximate
universality of a finite gate set (Solovay–Kitaev) is also not covered. `d = 1` is excluded,
since a `1 × 1` phase is not a product of two-level unitaries.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/QuantumInformation/TwoLevelUniversality.lean` under the same names.
Catalogue id QI-124 (propositions QI-124.1, QI-124.2).
-/

namespace Coelestis.QuantumInformation

open scoped ComplexConjugate

variable {d : ℕ}

/-- The `d × d` matrix that acts as the `2 × 2` matrix `G` on coordinates `(i, j)` and as the
identity on all other coordinates. -/
noncomputable def twoLevelEmbed (G : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun k l =>
    if k = i then (if l = i then G 0 0 else if l = j then G 0 1 else 0)
    else if k = j then (if l = i then G 1 0 else if l = j then G 1 1 else 0)
    else (1 : Matrix (Fin d) (Fin d) ℂ) k l

/-- `V` is a two-level unitary: a `2 × 2` unitary acting on two distinct coordinates. -/
def IsTwoLevelUnitary (V : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ i j : Fin d, i ≠ j ∧ ∃ G ∈ Matrix.unitaryGroup (Fin 2) ℂ, V = twoLevelEmbed G i j

/-- Proof auxiliary · Three cases for a finite index relative to two designated indices. -/
theorem fin_tri (k i j : Fin d) : k = i ∨ k = j ∨ (k ≠ i ∧ k ≠ j ∧ i ≠ k ∧ j ≠ k) := by
  sorry

/-- Proof auxiliary · Transposed identity entries agree after conjugation. -/
theorem conj_one_apply_swap (k l : Fin d) :
    conj ((1 : Matrix (Fin d) (Fin d) ℂ) l k) = (1 : Matrix (Fin d) (Fin d) ℂ) k l := by
  sorry

/-- Proof auxiliary · Transposed identity entries agree after applying star. -/
theorem star_one_apply_swap (k l : Fin d) :
    star ((1 : Matrix (Fin d) (Fin d) ℂ) l k) = (1 : Matrix (Fin d) (Fin d) ℂ) k l := by
  sorry

/-- Formalization result · Entry formula for a product of two-level embeddings. -/
theorem twoLevelEmbed_mul_apply (G : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin d} (hij : i ≠ j)
    (M : Matrix (Fin d) (Fin d) ℂ) (k l : Fin d) :
    (twoLevelEmbed G i j * M) k l =
      if k = i then G 0 0 * M i l + G 0 1 * M j l
      else if k = j then G 1 0 * M i l + G 1 1 * M j l else M k l := by
  sorry

/-- Formalization result · Two-level embedding preserves multiplication. -/
theorem twoLevelEmbed_mul (G H : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin d} (hij : i ≠ j) :
    twoLevelEmbed G i j * twoLevelEmbed H i j = twoLevelEmbed (G * H) i j := by
  sorry

/-- Formalization result · Two-level embedding preserves identity. -/
theorem twoLevelEmbed_one {i j : Fin d} (hij : i ≠ j) :
    twoLevelEmbed (1 : Matrix (Fin 2) (Fin 2) ℂ) i j = 1 := by
  sorry

/-- Formalization result · Two-level embedding preserves adjoint. -/
theorem twoLevelEmbed_star (G : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin d} (hij : i ≠ j) :
    star (twoLevelEmbed G i j) = twoLevelEmbed (star G) i j := by
  sorry

/-- Formalization result · Two-level embedding is injective. -/
theorem twoLevelEmbed_injective {G H : Matrix (Fin 2) (Fin 2) ℂ} {i j : Fin d} (hij : i ≠ j)
    (h : twoLevelEmbed G i j = twoLevelEmbed H i j) : G = H := by
  sorry

/-- Two-level embedding maps unitary matrices to unitary matrices. -/
theorem twoLevelEmbed_mem_unitaryGroup {G : Matrix (Fin 2) (Fin 2) ℂ} {i j : Fin d}
    (hij : i ≠ j) (hG : G ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    twoLevelEmbed G i j ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  sorry

/-- Unitarity of a two-level embedding implies unitarity of its block. -/
theorem mem_unitaryGroup_of_twoLevelEmbed {G : Matrix (Fin 2) (Fin 2) ℂ} {i j : Fin d}
    (hij : i ≠ j) (h : twoLevelEmbed G i j ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    G ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  sorry

/-- QI-124.1: a two-level unitary is unitary. -/
theorem IsTwoLevelUnitary.mem_unitaryGroup {V : Matrix (Fin d) (Fin d) ℂ}
    (hV : IsTwoLevelUnitary V) : V ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  sorry

/-- Formalization result · A standard basis column forces the corresponding standard basis row. -/
theorem row_eq_one_of_col_eq_one {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) {k : Fin d}
    (hcol : ∀ m, U m k = (1 : Matrix (Fin d) (Fin d) ℂ) m k) (l : Fin d) :
    U k l = (1 : Matrix (Fin d) (Fin d) ℂ) k l := by
  sorry

/-- Proof auxiliary · Left multiplication by a two-level embedding fixes off-block rows. -/
theorem twoLevelEmbed_mul_col (G : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin d} (hij : i ≠ j)
    {U : Matrix (Fin d) (Fin d) ℂ} {l : Fin d} (hli : l ≠ i) (hlj : l ≠ j)
    (hcol : ∀ m, U m l = (1 : Matrix (Fin d) (Fin d) ℂ) m l) (k : Fin d) :
    (twoLevelEmbed G i j * U) k l = (1 : Matrix (Fin d) (Fin d) ℂ) k l := by
  sorry

/-- Proof auxiliary · Right multiplication by a two-level embedding fixes off-block columns. -/
theorem twoLevelEmbed_mul_row (G : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin d} (hij : i ≠ j)
    (U : Matrix (Fin d) (Fin d) ℂ) {k : Fin d} (hki : k ≠ i) (hkj : k ≠ j) (l : Fin d) :
    (twoLevelEmbed G i j * U) k l = U k l := by
  sorry

theorem su2_mem_unitaryGroup (p q u w : ℂ) (hu : conj u = p) (hw : conj w = q)
    (h : p * u + q * w = 1) :
    (!![p, q; -w, u] : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  sorry

/-- Formalization result · Existence of a Givens unitary that clears one component. -/
theorem exists_givens (U : Matrix (Fin d) (Fin d) ℂ) {i j : Fin d} (hij : i ≠ j) (c : Fin d) :
    ∃ G ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      (twoLevelEmbed G i j * U) j c = 0 ∧
      ∃ x : ℝ, 0 ≤ x ∧ (twoLevelEmbed G i j * U) i c = x := by
  sorry

/-- Proof auxiliary · Successive two-level operations clear the designated row range. -/
theorem clear_rows (cc : Fin d) (m : ℕ) :
    ∀ U : Matrix (Fin d) (Fin d) ℂ, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
    (∀ l : Fin d, (l : ℕ) < cc → ∀ r, U r l = (1 : Matrix (Fin d) (Fin d) ℂ) r l) →
    (cc : ℕ) + 1 + m ≤ d →
    ∃ L : List (Matrix (Fin d) (Fin d) ℂ), ∃ U' : Matrix (Fin d) (Fin d) ℂ,
      L.length ≤ m ∧ (∀ V ∈ L, IsTwoLevelUnitary V) ∧ U = L.prod * U' ∧
      U' ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      (∀ l : Fin d, (l : ℕ) < cc → ∀ r, U' r l = (1 : Matrix (Fin d) (Fin d) ℂ) r l) ∧
      (∀ r : Fin d, d - m ≤ (r : ℕ) → U' r cc = 0) ∧
      (0 < m → ∃ x : ℝ, 0 ≤ x ∧ U' cc cc = x) := by
  sorry

/-- Formalization result · Two-level unitaries reduce one column to a standard basis column. -/
theorem clear_column (cc : Fin d) (hcc : (cc : ℕ) + 2 ≤ d) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hcols : ∀ l : Fin d, (l : ℕ) < cc → ∀ r, U r l = (1 : Matrix (Fin d) (Fin d) ℂ) r l) :
    ∃ L : List (Matrix (Fin d) (Fin d) ℂ), ∃ U' : Matrix (Fin d) (Fin d) ℂ,
      L.length ≤ d - 1 - cc ∧ (∀ V ∈ L, IsTwoLevelUnitary V) ∧ U = L.prod * U' ∧
      U' ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      ∀ l : Fin d, (l : ℕ) < cc + 1 → ∀ r, U' r l = (1 : Matrix (Fin d) (Fin d) ℂ) r l := by
  sorry

/-- Formalization result · A matrix with standard columns outside two indices is a two-level embedding. -/
theorem eq_twoLevelEmbed_of_cols {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) {i j : Fin d} (hij : i ≠ j)
    (hcols : ∀ l : Fin d, l ≠ i → l ≠ j → ∀ m, U m l = (1 : Matrix (Fin d) (Fin d) ℂ) m l) :
    U = twoLevelEmbed !![U i i, U i j; U j i, U j j] i j := by
  sorry

/-- Proof auxiliary · Inductive step of the two-level unitary factorization. -/
theorem decomp_aux (k : ℕ) :
    ∀ U : Matrix (Fin d) (Fin d) ℂ, U ∈ Matrix.unitaryGroup (Fin d) ℂ → k + 2 ≤ d →
    (∀ l : Fin d, (l : ℕ) < d - 2 - k → ∀ r, U r l = (1 : Matrix (Fin d) (Fin d) ℂ) r l) →
    ∃ L : List (Matrix (Fin d) (Fin d) ℂ), 2 * L.length ≤ (k + 2) * (k + 1) ∧
      (∀ V ∈ L, IsTwoLevelUnitary V) ∧ L.prod = U := by
  sorry

/-- QI-124.2: every unitary `U ∈ U(d)`, `d ≥ 2`, is a product of at most `d (d - 1) / 2`
two-level unitaries. -/
theorem exists_twoLevel_prod_eq (hd : 2 ≤ d) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ L : List (Matrix (Fin d) (Fin d) ℂ), L.length ≤ d * (d - 1) / 2 ∧
      (∀ V ∈ L, IsTwoLevelUnitary V) ∧ L.prod = U := by
  sorry

end Coelestis.QuantumInformation
