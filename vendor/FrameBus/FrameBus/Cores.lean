/-
Cores.lean — machine-checked cores for the paper
"The Frame Bus: Exact Amplification and Catalysis of Complexness
References in Real Quantum Networks."

Four targets (the algebraic hearts of Sections 3-5):

L1. The frame-bus identity Σ₂ = τ₄: the bilinear kronecker identity
    (1+K)⊗(1+K) + (1−K)⊗(1−K) = 2·(1 + K⊗K), instantiated at
    K = J⊗J. With the normalizations of the paper
    (ρ± = ¼(1±K), Σ₂ = ½(ρ₊⊗ρ₊+ρ₋⊗ρ₋), τ₄ = 1/16·(1+J⊗J⊗J⊗J))
    this is exactly Σ₂ = τ₄ after clearing the factor 32.

L2. The charge-code weight bound: a nonzero even-parity word on n
    pair blocks has at least two nonzero blocks; since each pair
    block occupies two rebits, the rebit weight of every nonzero
    codeword of C_n is ≥ 4 — hence C_n has no weight-2 codeword and
    the per-pair dichotomy gives zero unassisted pairwise rate.

L3. The amplifier operator algebra (n = 2 nesting M4 ⊗ M4, sites
    ordered ((a₁,b₁),(ã,b̃))): the local parity measurements
    Ma = (J⊗1)⊗(J⊗1), Mb = (1⊗J)⊗(1⊗J) satisfy
      Ma · Mb = K₁ · K_aux         (the syndrome identity),
      Ma · K₁ = K₁ · Ma,  Mb · K₁ = K₁ · Mb   (nondemolition),
      K₁² = 1                       (sharpness engine),
    and K·(1±K) = ±(1±K) (sharpness of a character on its
    eigenprojector), which together drive the deterministic
    h = −s and the survival of the anchor pair.

L4. The seed-placement span lemma at n = 2 over 𝔽₂: with
    c = p₁+p₂ the bus code generator and the seed word placed on
    pair 1 (paux = p₁), both pair words p₁, p₂ lie in
    span{c, paux}; with the seed placed across pairs
    (q = e_{a₁}+e_{a₂}), NO pair word lies in span{c, q} —
    placement is load-bearing.

Everything is kernel-checked; no `native_decide`, no `sorry`.
-/
import Mathlib

open Matrix
open Kronecker

namespace FrameBus

/-! ## Basic objects -/

/-- The antisymmetric unit `J`. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- `J² = -1`. -/
theorem J_sq : J * J = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-! ## L1: the frame-bus identity Σ₂ = τ₄ -/

/-- The bilinear heart of `Σ₂ = τ₄`: for any square matrix `K`,
`(1+K)⊗(1+K) + (1−K)⊗(1−K) = 2·(1 + K⊗K)`.
Instantiated at `K = J⊗ₖJ` this is the frame-bus/τ₄ identity after
clearing normalizations (`32·Σ₂ = 2·(16·τ₄)`). -/
theorem bus_eq_tau {N : Type*} [Fintype N] [DecidableEq N]
    (K : Matrix N N ℝ) :
    (1 + K) ⊗ₖ (1 + K) + (1 - K) ⊗ₖ (1 - K)
      = (2 : ℝ) • (1 + K ⊗ₖ K) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.kronecker_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, smul_eq_mul]
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [hik, hjl] <;> ring

/-- The 4-rebit frame character `K₂ = J⊗ₖJ`. -/
def K2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := J ⊗ₖ J

/-- `K₂² = 1`: the pair character is an involution. -/
theorem K2_sq : K2 * K2 = 1 := by
  have h : K2 * K2
      = (-1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
        (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [K2, ← Matrix.mul_kronecker_mul, J_sq]
  rw [h]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.kronecker_apply, Matrix.neg_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [hik, hjl] <;> norm_num

/-- The frame-bus identity at its home instance: with
`K₂ = J⊗ₖJ`, the state identity `Σ₂ = τ₄` (normalizations
cleared). The right-hand kronecker square `K₂ ⊗ₖ K₂` is the
four-fold `J`-string of `τ₄`. -/
theorem bus_two_eq_tau4 :
    (1 + K2) ⊗ₖ (1 + K2) + (1 - K2) ⊗ₖ (1 - K2)
      = (2 : ℝ) • (1 + K2 ⊗ₖ K2) :=
  bus_eq_tau K2

/-! ## L2: the charge-code weight bound -/

/-- A nonzero even-parity block word has at least two nonzero
blocks. This is the code-theoretic heart of the zero-rate theorem:
the frame-bus code `C_n` consists of even-parity block words, each
nonzero block occupying two rebits, so every nonzero codeword has
rebit weight `≥ 4` and in particular `C_n` has no weight-2
codeword. -/
theorem even_word_two_blocks {n : ℕ} (x : Fin n → ZMod 2)
    (hsum : ∑ i, x i = 0) (hx : x ≠ 0) :
    2 ≤ (Finset.univ.filter fun i => x i ≠ 0).card := by
  by_contra h
  have hle : (Finset.univ.filter fun i => x i ≠ 0).card ≤ 1 := by
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · -- empty support: x = 0
    apply hx
    funext i
    rw [Pi.zero_apply]
    by_contra hi
    have hmem : i ∈ Finset.univ.filter fun j => x j ≠ 0 := by
      simp [Finset.mem_filter, hi]
    have := Finset.card_eq_zero.mp h0
    rw [this] at hmem
    exact absurd hmem (Finset.notMem_empty i)
  · -- singleton support {a}: the sum equals x a ≠ 0, contradiction
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hxa : x a ≠ 0 := by
      have hmem : a ∈ Finset.univ.filter fun j => x j ≠ 0 := by
        rw [ha]; exact Finset.mem_singleton_self a
      simpa using hmem
    have hzero : ∀ i, i ≠ a → x i = 0 := by
      intro i hia
      by_contra hi
      have hmem : i ∈ Finset.univ.filter fun j => x j ≠ 0 := by
        simp [Finset.mem_filter, hi]
      rw [ha, Finset.mem_singleton] at hmem
      exact hia hmem
    have hsum' : ∑ i, x i = x a :=
      Finset.sum_eq_single a (fun i _ hia => hzero i hia)
        (fun ha' => absurd (Finset.mem_univ a) ha')
    rw [hsum'] at hsum
    exact hxa hsum

/-- Rebit weight of a block word: each pair block occupies two
rebits. -/
def rebitWeight {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  2 * (Finset.univ.filter fun i => x i ≠ 0).card

/-- Every nonzero even-parity block word has rebit weight `≥ 4`:
the frame-bus code has no weight-2 codeword. -/
theorem no_weight_two {n : ℕ} (x : Fin n → ZMod 2)
    (hsum : ∑ i, x i = 0) (hx : x ≠ 0) :
    4 ≤ rebitWeight x := by
  have := even_word_two_blocks x hsum hx
  unfold rebitWeight
  omega

/-! ## L3: the amplifier operator algebra (n = 2) -/

/-- Sixteen-dimensional carrier: pair 1 = (a₁,b₁), auxiliary pair
= (ã,b̃), nested as `M4 ⊗ M4`. -/
abbrev M16 :=
  Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
         ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ

/-- Anchor-pair character `K₁ = (J⊗J)⊗(1⊗1)`. -/
def K1 : M16 := K2 ⊗ₖ 1

/-- Auxiliary-pair character `K_aux = (1⊗1)⊗(J⊗J)`. -/
def Kaux : M16 := 1 ⊗ₖ K2

/-- Holder-a parity measurement `Ma = (J⊗1)⊗(J⊗1)`: acts on `a₁`
and `ã`, both held by the holder of `a₁`. Local, real, symmetric. -/
def Ma : M16 := (J ⊗ₖ 1) ⊗ₖ (J ⊗ₖ 1)

/-- Holder-b parity measurement `Mb = (1⊗J)⊗(1⊗J)`. -/
def Mb : M16 := (1 ⊗ₖ J) ⊗ₖ (1 ⊗ₖ J)

/-- The syndrome identity: the product of the two local outcomes
measures exactly `K₁·K_aux`, whence `h = x_a x_b = -s`
deterministically. -/
theorem syndrome_identity : Ma * Mb = K1 * Kaux := by
  simp only [Ma, Mb, K1, Kaux, K2, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one]

/-- Nondemolition: `Ma` commutes with the anchor character. -/
theorem Ma_nondemolition : Ma * K1 = K1 * Ma := by
  simp only [Ma, K1, K2, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one]

/-- Nondemolition: `Mb` commutes with the anchor character. -/
theorem Mb_nondemolition : Mb * K1 = K1 * Mb := by
  simp only [Mb, K1, K2, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one]

/-- `K₁² = 1`. -/
theorem K1_sq : K1 * K1 = 1 := by
  simp only [K1, ← Matrix.mul_kronecker_mul, K2_sq, one_mul,
    Matrix.one_kronecker_one]

/-- Sharpness engine: an involutive character acts as `+1` on its
`+`-eigenprojector. Applied to `ρ₊ = ¼(1+K)`. -/
theorem sharp_pos {N : Type*} [Fintype N] [DecidableEq N]
    (K : Matrix N N ℝ) (h : K * K = 1) :
    K * (1 + K) = 1 + K := by
  rw [mul_add, mul_one, h, add_comm]

/-- Sharpness engine: an involutive character acts as `-1` on its
`−`-eigenprojector. Applied to `ρ₋ = ¼(1−K) = Ω`. -/
theorem sharp_neg {N : Type*} [Fintype N] [DecidableEq N]
    (K : Matrix N N ℝ) (h : K * K = 1) :
    K * (1 - K) = -(1 - K) := by
  rw [mul_sub, mul_one, h, neg_sub]

/-! ## L4: the seed-placement span lemma (n = 2, 𝔽₂) -/

/-- Rebit labels for two pairs: `a₁, b₁, a₂, b₂`. -/
abbrev V4 := Fin 4 → ZMod 2

/-- Pair word of pair 1. -/
def p1 : V4 := ![1, 1, 0, 0]
/-- Pair word of pair 2. -/
def p2 : V4 := ![0, 0, 1, 1]
/-- The frame-bus code generator `c = p₁ + p₂`. -/
def cgen : V4 := ![1, 1, 1, 1]
/-- Cross word: a seed placed across pairs (`a₁` with `a₂`). -/
def qcross : V4 := ![1, 0, 1, 0]

/-- Correct placement opens everything: with the seed on pair 1,
both pair words are reachable — `p₁` is the seed word itself and
`p₂ = c + p₁`. -/
theorem placement_pair_opens : p2 = cgen + p1 := by decide

/-- Wrong placement opens nothing: with the seed placed across the
pairs, neither pair word lies in `span{c, q}` — every
`𝔽₂`-combination of `c` and `q` differs from `p₁` and from `p₂`. -/
theorem placement_cross_closed :
    ∀ α β : ZMod 2, α • cgen + β • qcross ≠ p1 ∧
                    α • cgen + β • qcross ≠ p2 := by decide

end FrameBus
