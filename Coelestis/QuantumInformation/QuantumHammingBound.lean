import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.Basic

/-!
# QI-27 · Quantum Hamming bound for nondegenerate qubit codes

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
  classical
  suffices h : ∑ i ∈ s, finrank 𝕜 (W i) = finrank 𝕜 ↥(⨆ i ∈ s, W i) from
    h ▸ Submodule.finrank_le _
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), W i) = ⊥ := by
      simp only [Finset.notMem_empty, iSup_false, iSup_bot]
    rw [sum_empty, hbot, finrank_bot]
  | insert a s ha ih =>
    have hOrtho' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → W i ⟂ W j := fun i hi j hj hij =>
      hOrtho i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hperp : W a ⟂ ⨆ i ∈ s, W i := by
      refine Submodule.isOrtho_iSup_right.2 fun i => Submodule.isOrtho_iSup_right.2 fun hi => ?_
      exact hOrtho a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [sum_insert ha, ih hOrtho', Finset.iSup_insert,
      ← Submodule.finrank_sup_add_finrank_inf_eq, hperp.disjoint.eq_bot, finrank_bot, add_zero]

/-- Abstract nondegenerate Hamming bound: a finite family of injective errors whose images of the
code `C` are pairwise orthogonal satisfies `|family| · dim C ≤ dim V`. -/
theorem hamming_card_mul_finrank_le {ι : Type*} (s : Finset ι) (E : ι → V →ₗ[𝕜] V)
    (C : Submodule 𝕜 V) (hInj : ∀ i ∈ s, Function.Injective (E i))
    (hNondeg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ C, ∀ y ∈ C, inner 𝕜 (E i x) (E j y) = 0) :
    s.card * finrank 𝕜 C ≤ finrank 𝕜 V := by
  have hdim : ∀ i ∈ s, finrank 𝕜 (C.map (E i)) = finrank 𝕜 C := fun i hi =>
    (Submodule.equivMapOfInjective (E i) (hInj i hi) C).finrank_eq.symm
  have key := hamming_sum_finrank_le_of_isOrtho s (fun i => C.map (E i)) (by
    intro i hi j hj hij
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hNondeg i hi j hj hij x hx y hy)
  rw [sum_congr rfl hdim, sum_const, smul_eq_mul] at key
  exact key

end Abstract

/-- Weight of a Pauli string: number of non-identity sites. -/
def hammingPauliWeight {n : ℕ} (p : Fin n → Fin 4) : ℕ := (univ.filter fun i => p i ≠ 0).card

/-- The set `E_t` of `n`-qubit Pauli strings of weight at most `t`. -/
def hammingPauliBall (n t : ℕ) : Finset (Fin n → Fin 4) :=
  univ.filter fun p => hammingPauliWeight p ≤ t

/-- The number of `n`-qubit Pauli strings of weight at most `t` is `∑_{j ≤ t} C(n, j) 3^j`. -/
theorem hammingPauliBall_card (n t : ℕ) :
    (hammingPauliBall n t).card = ∑ j ∈ range (t + 1), n.choose j * 3 ^ j := by
  classical
  let T : Finset (Fin n) → (i : Fin n) → Finset (Fin 4) := fun S i =>
    if i ∈ S then {1, 2, 3} else {0}
  have hfib : ∀ S : Finset (Fin n),
      (univ.filter fun p : Fin n → Fin 4 => (univ.filter fun i => p i ≠ 0) = S) =
        Fintype.piFinset (T S) := by
    intro S
    ext p
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, T]
    constructor
    · rintro rfl i
      simp only [mem_filter, mem_univ, true_and]
      generalize p i = a
      fin_cases a <;> simp
    · intro h
      ext i
      have hi := h i
      by_cases hS : i ∈ S <;> simp only [hS, ite_true, ite_false] at hi <;> simp [hS] <;>
        revert hi <;> generalize p i = a <;> fin_cases a <;> simp
  have hcardS : ∀ S : Finset (Fin n), (Fintype.piFinset (T S)).card = 3 ^ S.card := by
    intro S
    rw [Fintype.card_piFinset]
    simp only [T, apply_ite Finset.card, card_singleton]
    rw [show (#({1, 2, 3} : Finset (Fin 4))) = 3 from rfl, prod_ite_mem, univ_inter, prod_const]
  have h1 : (hammingPauliBall n t).card =
      ∑ S ∈ (univ : Finset (Fin n)).powerset, if S.card ≤ t then 3 ^ S.card else 0 := by
    rw [card_eq_sum_card_fiberwise (f := fun p => univ.filter fun i => p i ≠ 0)
      (t := univ.powerset) (fun _ _ => mem_powerset.2 (subset_univ _))]
    refine sum_congr rfl fun S _ => ?_
    rw [hammingPauliBall, filter_filter]
    split_ifs with hS
    · rw [← hcardS, ← hfib]; congr 1; ext p; simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [hammingPauliWeight, h]; exact hS, h⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro p - ⟨hp, rfl⟩; exact hS hp
  rw [h1, sum_powerset_apply_card (f := fun m => if m ≤ t then 3 ^ m else 0), card_univ,
    Fintype.card_fin]
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [← sum_filter]
  refine sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
  · simp only [mem_filter, mem_range] at hj ⊢; omega
  · simp only [mem_filter, mem_range, not_and, not_le] at hj hj'
    rw [Nat.choose_eq_zero_of_lt (by by_contra h; exact absurd (hj' (by omega)) (by omega)),
      zero_mul]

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

theorem hammingPauli_conjTranspose_mul (a : Fin 4) :
    (hammingPauli a)ᴴ * hammingPauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hammingPauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli strings are unitary: `P_pᴴ P_p = 1`. -/
theorem hammingPauliString_conjTranspose_mul {n : ℕ} (p : Fin n → Fin 4) :
    (hammingPauliString p)ᴴ * hammingPauliString p = 1 := by
  classical
  ext a c
  have hsite : ∀ i, ∑ x : Fin 2, star (hammingPauli (p i) x (a i)) * hammingPauli (p i) x (c i)
      = (1 : Matrix (Fin 2) (Fin 2) ℂ) (a i) (c i) := fun i => by
    rw [← hammingPauli_conjTranspose_mul (p i), Matrix.mul_apply]; rfl
  calc ((hammingPauliString p)ᴴ * hammingPauliString p) a c
      = ∑ b : Fin n → Fin 2, ∏ i, star (hammingPauli (p i) (b i) (a i)) *
          hammingPauli (p i) (b i) (c i) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hammingPauliString,
          Matrix.of_apply, star_prod, ← prod_mul_distrib]
    _ = ∏ i, ∑ x : Fin 2, star (hammingPauli (p i) x (a i)) * hammingPauli (p i) x (c i) := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) a c := by
        simp only [hsite, Matrix.one_apply, prod_boole, funext_iff, mem_univ, true_implies]

theorem hammingPauliOp_injective {n : ℕ} (p : Fin n → Fin 4) :
    Function.Injective (hammingPauliOp p) := by
  intro x y hxy
  have h := congrArg (fun v => (hammingPauliString p)ᴴ *ᵥ (WithLp.ofLp v)) hxy
  simp only [hammingPauliOp, Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec,
    hammingPauliString_conjTranspose_mul, Matrix.one_mulVec] at h
  exact WithLp.ofLp_injective 2 h

/-- Full dimension of error images: `dim (P_p C) = dim C` for every code `C`. -/
theorem hammingPauliOp_finrank_map {n : ℕ} (p : Fin n → Fin 4)
    (C : Submodule ℂ (EuclideanSpace ℂ (Fin n → Fin 2))) :
    finrank ℂ (C.map (hammingPauliOp p)) = finrank ℂ C :=
  (Submodule.equivMapOfInjective _ (hammingPauliOp_injective p) C).finrank_eq.symm

/-- Quantum Hamming bound for nondegenerate `n`-qubit codes correcting `t` errors:
`(∑_{j ≤ t} C(n, j) 3^j) · dim C ≤ 2^n`. -/
theorem quantumHamming_bound {n t : ℕ} (C : Submodule ℂ (EuclideanSpace ℂ (Fin n → Fin 2)))
    (hNondeg : ∀ p ∈ hammingPauliBall n t, ∀ q ∈ hammingPauliBall n t, p ≠ q →
      ∀ x ∈ C, ∀ y ∈ C, inner ℂ (hammingPauliOp p x) (hammingPauliOp q y) = 0) :
    (∑ j ∈ range (t + 1), n.choose j * 3 ^ j) * finrank ℂ C ≤ 2 ^ n := by
  have h := hamming_card_mul_finrank_le (hammingPauliBall n t) hammingPauliOp C
    (fun p _ => hammingPauliOp_injective p) hNondeg
  rwa [hammingPauliBall_card, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at h

/-- Quantum Hamming bound in the form `2^k ∑_{j ≤ t} C(n, j) 3^j ≤ 2^n` for a code of
dimension `2^k`. -/
theorem quantumHamming_bound_pow {n k t : ℕ}
    (C : Submodule ℂ (EuclideanSpace ℂ (Fin n → Fin 2))) (hDim : finrank ℂ C = 2 ^ k)
    (hNondeg : ∀ p ∈ hammingPauliBall n t, ∀ q ∈ hammingPauliBall n t, p ≠ q →
      ∀ x ∈ C, ∀ y ∈ C, inner ℂ (hammingPauliOp p x) (hammingPauliOp q y) = 0) :
    2 ^ k * ∑ j ∈ range (t + 1), n.choose j * 3 ^ j ≤ 2 ^ n := by
  rw [mul_comm, ← hDim]; exact quantumHamming_bound C hNondeg

end Coelestis.QuantumInformation
