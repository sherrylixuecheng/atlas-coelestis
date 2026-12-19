import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.Basic

/-!
# QI-27 · Quantum Hamming bound for nondegenerate qubit codes (statement)

**Theory.** The quantum Hamming bound (Ekert–Macchiavello): a nondegenerate code of dimension `K`
in `n` qubits that corrects every Pauli error of weight at most `t` satisfies
`K · ∑_{j ≤ t} C(n, j) 3^j ≤ 2^n`; for `K = 2^k` this is `2^k ∑_{j ≤ t} C(n, j) 3^j ≤ 2^n`.

**Setting.** The `n`-qubit space is `EuclideanSpace ℂ (Fin n → Fin 2)` (dimension `2^n`). A
Pauli string is `p : Fin n → Fin 4`, read sitewise as `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`; its
matrix is the tensor product `⟨a| P_p |b⟩ = ∏ᵢ σ_{p i}(aᵢ, bᵢ)` (`hammingPauliString`), acting
through `Matrix.toEuclideanLin` (`hammingPauliOp`). Its weight is the number of non-identity
sites, and `hammingPauliBall n t` is the finite set `E_t` of Pauli strings of weight `≤ t`. A code
is any complex subspace `C`.

**Assumption (nondegeneracy), explicit hypothesis `hNondeg`.** For distinct Pauli strings
`p ≠ q` in `E_t`, the images are orthogonal: `⟪P_p x, P_q y⟫ = 0` for all `x, y ∈ C`. The other
half of "nondegenerate" in the catalogue note, that each image `P_p C` has full dimension
`dim C`, is not assumed: it is proved (`hammingPauliOp_finrank_map`) from unitarity of Pauli
strings (`hammingPauliString_conjTranspose_mul`).

**Results.**
* `hammingPauliBall_card`: `|E_t| = ∑_{j ≤ t} C(n, j) 3^j`.
* `hamming_sum_finrank_le_of_isOrtho`: pairwise orthogonal subspaces of a finite-dimensional
  inner-product space have total dimension at most the ambient dimension.
* `hamming_card_mul_finrank_le`: abstract bound — for a finite family of injective linear errors
  whose images of `C` are pairwise orthogonal, `|family| · dim C ≤ dim V`.
* `hammingPauliString_conjTranspose_mul`, `hammingPauliOp_finrank_map`: Pauli strings are
  unitary, hence each image `P_p C` has dimension `dim C`.
* `quantumHamming_bound`, `quantumHamming_bound_pow`: the quantum Hamming bound.

**Not covered.** Degenerate codes (the bound is not known to hold in general for them); the
link from the Knill–Laflamme conditions of QI-15 to nondegeneracy (here nondegeneracy is the
hypothesis itself, not derived from a correction property); qudit codes; error sets other than
Pauli strings of bounded weight (other than via the abstract lemma).

**Proof sketch.** Count: group strings by their support `S`; strings with support exactly `S`
form the box `∏ᵢ (if i ∈ S then {X, Y, Z} else {I})` of size `3^|S|`, and summing over `S` by
cardinality gives `∑_j C(n, j) 3^j`. Dimension: by induction over the finite family, each new
subspace is orthogonal to the supremum of the earlier ones, hence disjoint from it, so the
dimension of the supremum is additive and bounded by `dim V`. Unitarity of a Pauli string is
sitewise unitarity of `I, X, Y, Z` pushed through `∏ᵢ ∑ₓ = ∑_b ∏ᵢ`; injective maps preserve the
dimension of `C`.

Catalogue: QI-27.
-/

open Module Finset Matrix

namespace Coelestis.QuantumInformation

section Abstract
variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- Pairwise orthogonal subspaces have total dimension at most the ambient dimension. -/
theorem hamming_sum_finrank_le_of_isOrtho {ι : Type*} (s : Finset ι) (W : ι → Submodule 𝕜 V)
    (hOrtho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → W i ⟂ W j) :
    ∑ i ∈ s, finrank 𝕜 (W i) ≤ finrank 𝕜 V := by
  sorry

/-- Abstract nondegenerate Hamming bound: a finite family of injective errors whose images of the
code `C` are pairwise orthogonal satisfies `|family| · dim C ≤ dim V`. -/
theorem hamming_card_mul_finrank_le {ι : Type*} (s : Finset ι) (E : ι → V →ₗ[𝕜] V)
    (C : Submodule 𝕜 V) (hInj : ∀ i ∈ s, Function.Injective (E i))
    (hNondeg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ C, ∀ y ∈ C, inner 𝕜 (E i x) (E j y) = 0) :
    s.card * finrank 𝕜 C ≤ finrank 𝕜 V := by
  sorry

end Abstract

/-- Weight of a Pauli string: number of non-identity sites. -/
def hammingPauliWeight {n : ℕ} (p : Fin n → Fin 4) : ℕ := (univ.filter fun i => p i ≠ 0).card

/-- The set `E_t` of `n`-qubit Pauli strings of weight at most `t`. -/
def hammingPauliBall (n t : ℕ) : Finset (Fin n → Fin 4) :=
  univ.filter fun p => hammingPauliWeight p ≤ t

/-- The number of `n`-qubit Pauli strings of weight at most `t` is `∑_{j ≤ t} C(n, j) 3^j`. -/
theorem hammingPauliBall_card (n t : ℕ) :
    (hammingPauliBall n t).card = ∑ j ∈ range (t + 1), n.choose j * 3 ^ j := by
  sorry

/-- Single-qubit Pauli matrices indexed by `Fin 4`: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
def hammingPauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The `n`-qubit Pauli string `P_p = σ_{p 0} ⊗ ⋯ ⊗ σ_{p (n-1)}` as a matrix on `Fin n → Fin 2`. -/
def hammingPauliString {n : ℕ} (p : Fin n → Fin 4) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => ∏ i, hammingPauli (p i) (a i) (b i)

/-- The Pauli string `P_p` acting on the `n`-qubit Hilbert space. -/
noncomputable def hammingPauliOp {n : ℕ} (p : Fin n → Fin 4) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) :=
  Matrix.toEuclideanLin (hammingPauliString p)

/-- Formalization result · QI-27.8. -/
theorem hammingPauli_conjTranspose_mul (a : Fin 4) :
    (hammingPauli a)ᴴ * hammingPauli a = 1 := by
  sorry

/-- Pauli strings are unitary: `P_pᴴ P_p = 1`. -/
theorem hammingPauliString_conjTranspose_mul {n : ℕ} (p : Fin n → Fin 4) :
    (hammingPauliString p)ᴴ * hammingPauliString p = 1 := by
  sorry

/-- Formalization result · QI-27.9. -/
theorem hammingPauliOp_injective {n : ℕ} (p : Fin n → Fin 4) :
    Function.Injective (hammingPauliOp p) := by
  sorry

/-- Full dimension of error images: `dim (P_p C) = dim C` for every code `C`. -/
theorem hammingPauliOp_finrank_map {n : ℕ} (p : Fin n → Fin 4)
    (C : Submodule ℂ (EuclideanSpace ℂ (Fin n → Fin 2))) :
    finrank ℂ (C.map (hammingPauliOp p)) = finrank ℂ C := by
  sorry

/-- Quantum Hamming bound for nondegenerate `n`-qubit codes correcting `t` errors:
`(∑_{j ≤ t} C(n, j) 3^j) · dim C ≤ 2^n`. -/
theorem quantumHamming_bound {n t : ℕ} (C : Submodule ℂ (EuclideanSpace ℂ (Fin n → Fin 2)))
    (hNondeg : ∀ p ∈ hammingPauliBall n t, ∀ q ∈ hammingPauliBall n t, p ≠ q →
      ∀ x ∈ C, ∀ y ∈ C, inner ℂ (hammingPauliOp p x) (hammingPauliOp q y) = 0) :
    (∑ j ∈ range (t + 1), n.choose j * 3 ^ j) * finrank ℂ C ≤ 2 ^ n := by
  sorry

/-- Quantum Hamming bound in the form `2^k ∑_{j ≤ t} C(n, j) 3^j ≤ 2^n` for a code of
dimension `2^k`. -/
theorem quantumHamming_bound_pow {n k t : ℕ}
    (C : Submodule ℂ (EuclideanSpace ℂ (Fin n → Fin 2))) (hDim : finrank ℂ C = 2 ^ k)
    (hNondeg : ∀ p ∈ hammingPauliBall n t, ∀ q ∈ hammingPauliBall n t, p ≠ q →
      ∀ x ∈ C, ∀ y ∈ C, inner ℂ (hammingPauliOp p x) (hammingPauliOp q y) = 0) :
    2 ^ k * ∑ j ∈ range (t + 1), n.choose j * 3 ^ j ≤ 2 ^ n := by
  sorry

end Coelestis.QuantumInformation
