module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import QLDF.Algebra

/-!
# Literal Quantum Latin Square & Punctured Orthonormal Array Theory (`QLDF.QuantumLatin`)

Defines the literal mathematical objects matching the 2026 quantum combinatorial
design literature (`arXiv:2607.19969v2`, `arXiv:2608.12607v1`, `arXiv:2609.24653v1`,
`arXiv:2609.29070v1`) over an arbitrary commutative `StarField K`:
- Unit vectors, Hermitian inner product, orthonormal bases, `IsQLS`, `RayEq`,
  `HasCardinality`, `IsMCQLS`, `IsMCISQLS`, `IsPuncturedArray`.
- General structural theorems:
  1. `rayEq_unit_phase`: projective equivalence of unit vectors is multiplication
     by a unit-modulus phase `star c * c = 1`.
  2. `phiHadamard_isQLS`: Schur-product construction `Φ(H, M)` from any two
     complex Hadamard matrices of order `n`.
  3. `diagExt_isQLS`: Diagonal extension of any punctured orthonormal array of
     order `k + 1` in `K^k` yields a `QLS(k + 1)`.
  4. `bridgeQLS_isQLS`: General `(k + 1, k)` QLS Bridge Theorem for all `k ≥ 1`.
  5. `cyclicSchurPunctured_isPunctured`: General Cyclic Schur-Unitary Punctured-Array Theorem.
  6. `blockTensorMCISQLS_core`: Universal Multiplicative Closure Theorem for `MCISQLS`
     across ALL parities (`MCISQLS(n) × MCISQLS(m) × MCQLS(m) → MCISQLS(n * m)`).
-/

namespace QLDF.QuantumLatin

open QLDF.Algebra

@[expose] public section

variable {K : Type} [StarField K]

/-- A vector in `K^n`. -/
abbrev Vec (K : Type) (n : Nat) := Fin n → K

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑ k, star (u k) * v k`. -/
def inner {n : Nat} (u v : Vec K n) : K :=
  finSum n (fun k => StarRing.star (u k) * v k)

/-- Standard computational basis vector `|i⟩ ∈ K^n`. -/
def stdBasis {n : Nat} (i : Fin n) : Vec K n :=
  fun k => if k = i then 1 else 0

/-- Scalar multiplication on `K^n`. -/
def smulVec {n : Nat} (c : K) (u : Vec K n) : Vec K n :=
  fun k => c * u k

/-- Matrix-vector product `(U v)_a = ∑ b, U a b * v b`. -/
def matVec {n : Nat} (U : Fin n → Fin n → K) (v : Vec K n) : Vec K n :=
  fun a => finSum n (fun b => U a b * v b)

/-- A matrix `U : n × n` is unitary if `U† U = I` and `U U† = I`. -/
def IsUnitary {n : Nat} (U : Fin n → Fin n → K) : Prop :=
  (∀ i j : Fin n, finSum n (fun r => StarRing.star (U r i) * U r j) = if i = j then 1 else 0) ∧
  (∀ i j : Fin n, finSum n (fun r => U i r * StarRing.star (U j r)) = if i = j then 1 else 0)

/-- A family of `n` vectors in `K^n` forms an orthonormal basis. -/
def IsONB {n : Nat} (b : Fin n → Vec K n) : Prop :=
  ∀ i j : Fin n, inner (b i) (b j) = if i = j then 1 else 0

/-- Literal definition of a Quantum Latin Square of order `n` over `K`. -/
def IsQLS {n : Nat} (Q : Fin n → Fin n → Vec K n) : Prop :=
  (∀ i : Fin n, IsONB (Q i)) ∧ (∀ j : Fin n, IsONB (fun i => Q i j))

/-- Projective ray equivalence: `u ~ v` iff `∃ c ≠ 0, u = c • v`. -/
def RayEq {n : Nat} (u v : Vec K n) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∀ k : Fin n, u k = c * v k

/-- Exact cardinality of a `QLS(n)` as the number of distinct projective rays. -/
def HasCardinality {n : Nat} (Q : Fin n → Fin n → Vec K n) (c : Nat) : Prop :=
  ∃ reps : Fin c → Vec K n,
    (∀ r s : Fin c, r ≠ s → ¬ RayEq (reps r) (reps s)) ∧
    (∀ i j : Fin n, ∃ r : Fin c, RayEq (Q i j) (reps r)) ∧
    (∀ r : Fin c, ∃ i j : Fin n, RayEq (Q i j) (reps r))

/-- Maximal-cardinality Quantum Latin Square (`card = n^2`). -/
def IsMCQLS {n : Nat} (Q : Fin n → Fin n → Vec K n) : Prop :=
  IsQLS Q ∧ HasCardinality Q (n * n)

/-- Maximal-cardinality Symmetric Idempotent QLS (`MCISQLS(n)` of `arXiv:2609.24653`). -/
def IsMCISQLS {n : Nat} (Q : Fin n → Fin n → Vec K n) : Prop :=
  IsQLS Q ∧
  (∀ i j : Fin n, RayEq (Q i j) (Q j i)) ∧
  (∀ i : Fin n, RayEq (Q i i) (stdBasis i)) ∧
  HasCardinality Q (n * (n + 1) / 2)

/-- Punctured orthonormal array of order `k + 1` in `K^k` (used in `arXiv:2607.19969v2` QLS bridges). -/
def IsPuncturedArray {k : Nat} (D : Fin (k + 1) → Fin (k + 1) → Vec K k) : Prop :=
  (∀ i : Fin (k + 1), ∀ j1 j2 : Fin (k + 1), j1 ≠ i → j2 ≠ i →
    inner (D i j1) (D i j2) = if j1 = j2 then 1 else 0) ∧
  (∀ j : Fin (k + 1), ∀ i1 i2 : Fin (k + 1), i1 ≠ j → i2 ≠ j →
    inner (D i1 j) (D i2 j) = if i1 = i2 then 1 else 0)

/-! ### Basic Inner-Product and Projective Ray Lemmas -/

theorem inner_smul_left {n : Nat} (c : K) (u v : Vec K n) :
    inner (smulVec c u) v = StarRing.star c * inner u v := by
  simp only [inner, smulVec]
  rw [← finSum_mul_left]
  apply finSum_congr
  intro k
  rw [StarRing.star_mul, StarRing.mul_assoc]

theorem inner_smul_right {n : Nat} (c : K) (u v : Vec K n) :
    inner u (smulVec c v) = c * inner u v := by
  simp only [inner, smulVec]
  rw [← finSum_mul_left]
  apply finSum_congr
  intro k
  rw [← StarRing.mul_assoc, StarRing.mul_comm (StarRing.star (u k)) c, StarRing.mul_assoc]

theorem rayEq_refl {n : Nat} (u : Vec K n) : RayEq u u :=
  ⟨1, StarField.one_ne_zero, fun k => (StarRing.one_mul (u k)).symm⟩

theorem rayEq_symm {n : Nat} {u v : Vec K n} (h : RayEq u v) : RayEq v u := by
  rcases h with ⟨c, hc, heq⟩
  refine ⟨StarField.inv c, inv_ne_zero_k hc, fun k => ?_⟩
  have hk := congrArg (StarField.inv c * ·) (heq k)
  rw [← StarRing.mul_assoc, inv_mul_k hc, StarRing.one_mul] at hk
  exact hk.symm

theorem rayEq_trans {n : Nat} {u v w : Vec K n} (h1 : RayEq u v) (h2 : RayEq v w) : RayEq u w := by
  rcases h1 with ⟨c1, hc1, e1⟩
  rcases h2 with ⟨c2, hc2, e2⟩
  refine ⟨c1 * c2, mul_ne_zero_k hc1 hc2, fun k => ?_⟩
  rw [e1 k, e2 k, StarRing.mul_assoc]

/-- For unit vectors, projective equivalence forces unit modulus `star c * c = 1` (global phase). -/
theorem rayEq_unit_phase {n : Nat} {u v : Vec K n}
    (hu : inner u u = 1) (hv : inner v v = 1) (h : RayEq u v) :
    ∃ c : K, StarRing.star c * c = 1 ∧ ∀ k : Fin n, u k = c * v k := by
  rcases h with ⟨c, _, heq⟩
  refine ⟨c, ?_, heq⟩
  have h1 : inner u u = inner (smulVec c v) (smulVec c v) := by
    simp only [inner, smulVec]
    apply finSum_congr; intro k; rw [heq k]
  rw [hu, inner_smul_left, inner_smul_right, hv, mul_one_k] at h1
  exact h1.symm

/-- Unitary matrices preserve the Hermitian inner product. -/
theorem inner_matVec_unitary {n : Nat} {U : Fin n → Fin n → K} (hU : IsUnitary U)
    (u v : Vec K n) : inner (matVec U u) (matVec U v) = inner u v := by
  simp only [inner, matVec]
  calc finSum n (fun a => StarRing.star (finSum n (fun b => U a b * u b)) * finSum n (fun c => U a c * v c))
      = finSum n (fun a => finSum n (fun b => StarRing.star (U a b * u b) * finSum n (fun c => U a c * v c))) := by
          apply finSum_congr; intro a
          rw [star_finSum, ← finSum_mul_right]
    _ = finSum n (fun a => finSum n (fun b => finSum n (fun c =>
          (StarRing.star (U a b) * U a c) * (StarRing.star (u b) * v c)))) := by
          apply finSum_congr; intro a
          apply finSum_congr; intro b
          rw [← finSum_mul_left]
          apply finSum_congr; intro c
          rw [StarRing.star_mul, mul_four_swap]
    _ = finSum n (fun b => finSum n (fun c =>
          (finSum n (fun a => StarRing.star (U a b) * U a c)) * (StarRing.star (u b) * v c))) := by
          rw [finSum_comm]
          apply finSum_congr; intro b
          rw [finSum_comm]
          apply finSum_congr; intro c
          rw [← finSum_mul_right]
    _ = finSum n (fun b => finSum n (fun c =>
          if b = c then StarRing.star (u b) * v c else 0)) := by
          apply finSum_congr; intro b
          apply finSum_congr; intro c
          rw [hU.1 b c]
          by_cases hbc : b = c
          · simp [hbc, StarRing.one_mul]
          · simp [hbc, zero_mul_k]
    _ = finSum n (fun b => StarRing.star (u b) * v b) := by
          apply finSum_congr; intro b
          rw [finSum_congr (g := fun c => if c = b then StarRing.star (u b) * v b else 0)]
          · exact finSum_single b _
          · intro c
            by_cases hcb : c = b
            · subst hcb; simp
            · have hbc : b ≠ c := fun h => hcb h.symm
              simp [hcb, hbc]

theorem rayEq_matVec_iff {n : Nat} {U : Fin n → Fin n → K} (hU : IsUnitary U)
    (u v : Vec K n) : RayEq (matVec U u) (matVec U v) ↔ RayEq u v := by
  constructor
  · intro ⟨c, hc, heq⟩
    refine ⟨c, hc, fun k => ?_⟩
    have hrecover : ∀ w : Vec K n, finSum n (fun a => StarRing.star (U a k) * matVec U w a) = w k := by
      intro w
      simp only [matVec]
      calc finSum n (fun a => StarRing.star (U a k) * finSum n (fun b => U a b * w b))
          = finSum n (fun a => finSum n (fun b => (StarRing.star (U a k) * U a b) * w b)) := by
              apply finSum_congr; intro a
              rw [← finSum_mul_left]
              apply finSum_congr; intro b; exact (StarRing.mul_assoc _ _ _).symm
        _ = finSum n (fun b => (finSum n (fun a => StarRing.star (U a k) * U a b)) * w b) := by
              rw [finSum_comm]
              apply finSum_congr; intro b; rw [← finSum_mul_right]
        _ = finSum n (fun b => if b = k then w k else 0) := by
              apply finSum_congr; intro b
              rw [hU.1 k b]
              by_cases hbk : b = k
              · subst hbk; simp [StarRing.one_mul]
              · have hkb : k ≠ b := fun h => hbk h.symm
                simp [hbk, hkb, zero_mul_k]
        _ = w k := finSum_single k (w k)
    rw [← hrecover u, ← hrecover v, ← finSum_mul_left]
    apply finSum_congr; intro a
    rw [heq a, ← StarRing.mul_assoc, StarRing.mul_comm (StarRing.star (U a k)) c, StarRing.mul_assoc]
  · intro ⟨c, hc, heq⟩
    refine ⟨c, hc, fun a => ?_⟩
    simp only [matVec]
    rw [← finSum_mul_left]
    apply finSum_congr; intro b
    rw [heq b, ← StarRing.mul_assoc, StarRing.mul_comm (U a b) c, StarRing.mul_assoc]

/-! ### General Theorem 1: Schur-Product Hadamard Construction `Φ(H, M)` -/

/-- A complex Hadamard matrix of order `n` (constant unit-modulus entries, orthogonal rows/cols summing to `n`). -/
def IsScaledHadamard {n : Nat} (H : Fin n → Fin n → K) : Prop :=
  (∀ i j : Fin n, StarRing.star (H i j) * H i j = 1) ∧
  (∀ i1 i2 : Fin n, finSum n (fun r => StarRing.star (H i1 r) * H i2 r) = if i1 = i2 then ofNatK n else 0) ∧
  (∀ j1 j2 : Fin n, finSum n (fun r => StarRing.star (H r j1) * H r j2) = if j1 = j2 then ofNatK n else 0)

/-- The Schur-product array `Φ(H, M)[i, j]_r = s⁻¹ * H_{i,r} * M_{r,j}`. -/
def phiHadamard {n : Nat} (s : K) (H M : Fin n → Fin n → K) : Fin n → Fin n → Vec K n :=
  fun i j r => StarField.inv s * (H i r * M r j)

/-- Soundness of the Schur-product construction `Φ(H, M)` for any two Hadamard matrices. -/
theorem phiHadamard_isQLS {n : Nat} {s : K} (hs : StarRing.star s * s = ofNatK n)
    (hs_ne : s ≠ 0) {H M : Fin n → Fin n → K}
    (hH : IsScaledHadamard H) (hM : IsScaledHadamard M) :
    IsQLS (phiHadamard s H M) := by
  have hne_n : ofNatK (K := K) n ≠ 0 := by
    rw [← hs]; exact mul_ne_zero_k (star_ne_zero_k hs_ne) hs_ne
  have hinv_norm : StarRing.star (StarField.inv s) * StarField.inv s = StarField.inv (ofNatK n) := by
    rw [StarField.star_inv]
    apply mul_left_cancel_k hne_n
    rw [StarField.mul_inv _ hne_n, ← hs, mul_four_swap,
        StarField.mul_inv _ (star_ne_zero_k hs_ne), StarField.mul_inv _ hs_ne, StarRing.one_mul]
  constructor
  · intro i j1 j2
    simp only [inner, phiHadamard]
    calc finSum n (fun r => StarRing.star (StarField.inv s * (H i r * M r j1)) * (StarField.inv s * (H i r * M r j2)))
        = finSum n (fun r => (StarRing.star (StarField.inv s) * StarField.inv s) * (StarRing.star (M r j1) * M r j2)) := by
            apply finSum_congr; intro r
            rw [StarRing.star_mul, StarRing.star_mul, mul_four_swap]
            congr 1
            rw [mul_four_swap, hH.1 i r, StarRing.one_mul]
      _ = StarField.inv (ofNatK n) * finSum n (fun r => StarRing.star (M r j1) * M r j2) := by
            rw [finSum_mul_left, hinv_norm]
      _ = if j1 = j2 then 1 else 0 := by
            rw [hM.2.2 j1 j2]
            by_cases hj : j1 = j2
            · simp [hj, inv_mul_k hne_n]
            · simp [hj, mul_zero_k]
  · intro j i1 i2
    simp only [inner, phiHadamard]
    calc finSum n (fun r => StarRing.star (StarField.inv s * (H i1 r * M r j)) * (StarField.inv s * (H i2 r * M r j)))
        = finSum n (fun r => (StarRing.star (StarField.inv s) * StarField.inv s) * (StarRing.star (H i1 r) * H i2 r)) := by
            apply finSum_congr; intro r
            rw [StarRing.star_mul, StarRing.star_mul, mul_four_swap]
            congr 1
            rw [mul_four_swap, hM.1 r j, mul_one_k]
      _ = StarField.inv (ofNatK n) * finSum n (fun r => StarRing.star (H i1 r) * H i2 r) := by
            rw [finSum_mul_left, hinv_norm]
      _ = if i1 = i2 then 1 else 0 := by
            rw [hH.2.1 i1 i2]
            by_cases hi : i1 = i2
            · simp [hi, inv_mul_k hne_n]
            · simp [hi, mul_zero_k]

/-! ### General Theorem 2: Diagonal Extension of Punctured Orthonormal Arrays -/

/-- Diagonal extension of a punctured `(k + 1) × (k + 1)` array `D` in `K^k` into a `QLS(k + 1)`
    with constant diagonal `|k⟩` (Proposition 2.3 of `arXiv:2607.19969v2`). -/
def diagExt {k : Nat} (D : Fin (k + 1) → Fin (k + 1) → Vec K k) :
    Fin (k + 1) → Fin (k + 1) → Vec K (k + 1) :=
  fun i j =>
    if i = j then
      fun r => if r.val = k then 1 else 0
    else
      fun r => if hr : r.val < k then D i j ⟨r.val, hr⟩ else 0

theorem diagExt_isQLS {k : Nat} {D : Fin (k + 1) → Fin (k + 1) → Vec K k}
    (hD : IsPuncturedArray D) : IsQLS (diagExt D) := by
  have hinner_off : ∀ (u v : Vec K k),
      inner (fun r : Fin (k + 1) => if hr : r.val < k then u ⟨r.val, hr⟩ else 0)
            (fun r : Fin (k + 1) => if hr : r.val < k then v ⟨r.val, hr⟩ else 0) = inner u v := by
    intro u v
    simp only [inner, finSum]
    have hlt_false : ¬ (k < k) := Nat.lt_irrefl k
    simp only [hlt_false, ↓reduceDIte, StarRing.star_zero, zero_mul_k, add_zero_k]
    apply finSum_congr; intro r; simp [r.isLt]
  have hinner_diag_off : ∀ (u : Vec K k),
      inner (fun r : Fin (k + 1) => if r.val = k then (1 : K) else 0)
            (fun r : Fin (k + 1) => if hr : r.val < k then u ⟨r.val, hr⟩ else 0) = 0 := by
    intro u
    simp only [inner, finSum]
    have hlt_false : ¬ (k < k) := Nat.lt_irrefl k
    simp only [hlt_false, ↓reduceDIte, mul_zero_k, add_zero_k]
    rw [finSum_congr (g := fun _ => (0 : K))]
    · exact finSum_zero k
    · intro r
      have hne : r.val ≠ k := Nat.ne_of_lt r.isLt
      simp [hne, StarRing.star_zero, zero_mul_k]
  have hinner_off_diag : ∀ (u : Vec K k),
      inner (fun r : Fin (k + 1) => if hr : r.val < k then u ⟨r.val, hr⟩ else 0)
            (fun r : Fin (k + 1) => if r.val = k then (1 : K) else 0) = 0 := by
    intro u
    simp only [inner, finSum]
    have hlt_false : ¬ (k < k) := Nat.lt_irrefl k
    simp only [hlt_false, ↓reduceDIte, StarRing.star_zero, zero_mul_k, add_zero_k]
    rw [finSum_congr (g := fun _ => (0 : K))]
    · exact finSum_zero k
    · intro r
      have hne : r.val ≠ k := Nat.ne_of_lt r.isLt
      simp [hne, mul_zero_k]
  have hinner_diag :
      inner (fun r : Fin (k + 1) => if r.val = k then (1 : K) else 0)
            (fun r : Fin (k + 1) => if r.val = k then (1 : K) else 0) = 1 := by
    simp only [inner, finSum]
    have hprev : finSum k (fun r : Fin k => StarRing.star (if r.val = k then (1 : K) else 0) *
        (if r.val = k then 1 else 0)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : K))]
      · exact finSum_zero k
      · intro r; have hne : r.val ≠ k := Nat.ne_of_lt r.isLt; simp [hne, StarRing.star_zero, zero_mul_k]
    rw [hprev]
    simp [StarRing.star_one, StarRing.one_mul, StarRing.zero_add]
  constructor
  · intro i j1 j2
    simp only [diagExt]
    by_cases h1 : i = j1 <;> by_cases h2 : i = j2
    · subst h1; subst h2; simp [hinner_diag]
    · subst h1; simp [h2, hinner_diag_off]
    · subst h2; have hne : j1 ≠ i := fun h => h1 h.symm; simp [h1, hne, hinner_off_diag]
    · simp only [h1, h2, ↓reduceIte]
      rw [hinner_off]
      exact hD.1 i j1 j2 (fun h => h1 h.symm) (fun h => h2 h.symm)
  · intro j i1 i2
    simp only [diagExt]
    by_cases h1 : i1 = j <;> by_cases h2 : i2 = j
    · subst h1; subst h2; simp [hinner_diag]
    · subst h1; have hne : i1 ≠ i2 := fun h => h2 h.symm; simp [h2, hne, hinner_diag_off]
    · subst h2; simp [h1, hinner_off_diag]
    · simp only [h1, h2, ↓reduceIte]
      rw [hinner_off]
      exact hD.2 j i1 i2 h1 h2

/-! ### General Theorem 3: The `(k + 1, k)` QLS Bridge Theorem -/

/-- Embed `u ∈ K^{k+1}` into the first `k + 1` coordinates of `K^{2k+1}`. -/
def embedV1 {k : Nat} (u : Vec K (k + 1)) : Vec K ((k + 1) + k) :=
  fun idx =>
    if h : idx.val < k + 1 then u ⟨idx.val, h⟩ else 0

/-- Embed `v ∈ K^k` into the last `k` coordinates of `K^{2k+1}`. -/
def embedV2 {k : Nat} (v : Vec K k) : Vec K ((k + 1) + k) :=
  fun idx =>
    if h : idx.val < k + 1 then 0 else v ⟨idx.val - (k + 1), by omega⟩

theorem inner_embedV1 {k : Nat} (u v : Vec K (k + 1)) :
    inner (embedV1 u) (embedV1 v) = inner u v := by
  simp only [inner]
  rw [finSum_split]
  have h1 : finSum (k + 1) (fun i => StarRing.star (embedV1 u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) *
      embedV1 v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
      finSum (k + 1) (fun i => StarRing.star (u i) * v i) := by
    apply finSum_congr; intro i; simp [embedV1, i.isLt]
  have h2 : finSum k (fun j => StarRing.star (embedV1 u ⟨(k + 1) + j.val, Nat.add_lt_add_left j.isLt (k + 1)⟩) *
      embedV1 v ⟨(k + 1) + j.val, Nat.add_lt_add_left j.isLt (k + 1)⟩) = 0 := by
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero k
    · intro j
      have hge : ¬ ((k + 1) + j.val < k + 1) := by omega
      simp [embedV1, hge, StarRing.star_zero, zero_mul_k]
  rw [h1, h2, add_zero_k]

theorem inner_embedV2 {k : Nat} (u v : Vec K k) :
    inner (embedV2 u) (embedV2 v) = inner u v := by
  simp only [inner]
  rw [finSum_split]
  have h1 : finSum (k + 1) (fun i => StarRing.star (embedV2 u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) *
      embedV2 v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = 0 := by
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero (k + 1)
    · intro i; simp [embedV2, i.isLt, StarRing.star_zero, zero_mul_k]
  have h2 : finSum k (fun j => StarRing.star (embedV2 u ⟨(k + 1) + j.val, Nat.add_lt_add_left j.isLt (k + 1)⟩) *
      embedV2 v ⟨(k + 1) + j.val, Nat.add_lt_add_left j.isLt (k + 1)⟩) =
      finSum k (fun j => StarRing.star (u j) * v j) := by
    apply finSum_congr; intro j
    have hge : ¬ ((k + 1) + j.val < k + 1) := by omega
    have hsub : ((k + 1) + j.val) - (k + 1) = j.val := by omega
    simp [embedV2, hge, hsub]
  rw [h1, h2, StarRing.zero_add]

theorem inner_embedV1_V2 {k : Nat} (u : Vec K (k + 1)) (v : Vec K k) :
    inner (embedV1 u) (embedV2 v) = 0 := by
  simp only [inner]
  rw [finSum_split]
  have h1 : finSum (k + 1) (fun i => StarRing.star (embedV1 u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) *
      embedV2 v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = 0 := by
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero (k + 1)
    · intro i; simp [embedV2, i.isLt, mul_zero_k]
  have h2 : finSum k (fun j => StarRing.star (embedV1 u ⟨(k + 1) + j.val, Nat.add_lt_add_left j.isLt (k + 1)⟩) *
      embedV2 v ⟨(k + 1) + j.val, Nat.add_lt_add_left j.isLt (k + 1)⟩) = 0 := by
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero k
    · intro j
      have hge : ¬ ((k + 1) + j.val < k + 1) := by omega
      simp [embedV1, hge, StarRing.star_zero, zero_mul_k]
  rw [h1, h2, StarRing.zero_add]

theorem inner_embedV2_V1 {k : Nat} (u : Vec K k) (v : Vec K (k + 1)) :
    inner (embedV2 u) (embedV1 v) = 0 := by
  have h := congrArg StarRing.star (inner_embedV1_V2 v u)
  rw [StarRing.star_zero] at h
  rw [← h]
  simp only [inner]
  rw [star_finSum]
  apply finSum_congr; intro idx
  rw [StarRing.star_mul, StarRing.star_star, StarRing.mul_comm]

/-- Rays in `embedV1` and `embedV2` can NEVER be projectively equivalent for unit vectors! -/
theorem not_rayEq_embedV1_V2 {k : Nat} {u : Vec K (k + 1)} {v : Vec K k}
    (hu : inner u u = 1) : ¬ RayEq (embedV1 u) (embedV2 v) := by
  intro ⟨c, _, heq⟩
  have h0 : inner (embedV1 u) (embedV1 u) = 0 := by
    have hsm : inner (embedV1 u) (embedV1 u) = inner (embedV1 u) (smulVec c (embedV2 v)) := by
      simp only [inner, smulVec]
      apply finSum_congr; intro idx; rw [heq idx]
    rw [hsm, inner_smul_right, inner_embedV1_V2, mul_zero_k]
  rw [inner_embedV1, hu] at h0
  exact StarField.one_ne_zero h0

/-- The `(k + 1, k)` QLS Bridge array of order `2k + 1`. -/
def bridgeQLS {k : Nat}
    (A B : Fin (k + 1) → Fin (k + 1) → Vec K (k + 1))
    (C : Fin k → Fin k → Vec K k)
    (D : Fin (k + 1) → Fin (k + 1) → Vec K k) :
    Fin ((k + 1) + k) → Fin ((k + 1) + k) → Vec K ((k + 1) + k) :=
  fun r c =>
    if hr : r.val < k then
      if hc : c.val < k then
        embedV2 (C ⟨r.val, hr⟩ ⟨c.val, hc⟩)
      else
        embedV1 (A ⟨r.val, Nat.lt_succ_of_lt hr⟩ ⟨c.val - k, by omega⟩)
    else
      if hc : c.val < k then
        embedV1 (B ⟨r.val - k, by omega⟩ ⟨c.val, Nat.lt_succ_of_lt hc⟩)
      else
        if r.val = c.val then
          embedV1 (A ⟨k, Nat.lt_succ_self k⟩ ⟨c.val - k, by omega⟩)
        else
          embedV2 (D ⟨r.val - k, by omega⟩ ⟨c.val - k, by omega⟩)

/-- **THEOREM (General `(k + 1, k)` QLS Bridge Theorem):**
    Given ANY two `QLS(k + 1)`s `A, B` whose row `k` of `A` matches column `k` of `B`
    up to phases `ph i` (`star (ph i) * ph i = 1`), ANY `QLS(k)` `C`, and ANY punctured
    orthonormal array `D` of order `k + 1` in `K^k`, `bridgeQLS A B C D` is a valid
    `QLS(2k + 1)`. -/
theorem bridgeQLS_isQLS {k : Nat}
    {A B : Fin (k + 1) → Fin (k + 1) → Vec K (k + 1)}
    {C : Fin k → Fin k → Vec K k}
    {D : Fin (k + 1) → Fin (k + 1) → Vec K k}
    (hA : IsQLS A) (hB : IsQLS B) (hC : IsQLS C) (hD : IsPuncturedArray D)
    (ph : Fin (k + 1) → K) (hph : ∀ i, StarRing.star (ph i) * ph i = 1)
    (halign : ∀ i : Fin (k + 1), B i ⟨k, Nat.lt_succ_self k⟩ = smulVec (ph i) (A ⟨k, Nat.lt_succ_self k⟩ i)) :
    IsQLS (bridgeQLS A B C D) := by
  constructor
  · intro r c1 c2
    simp only [bridgeQLS]
    by_cases hr : r.val < k
    · simp only [hr, ↓reduceDIte]
      by_cases hc1 : c1.val < k <;> by_cases hc2 : c2.val < k
      · simp only [hc1, hc2, ↓reduceDIte, inner_embedV2]
        rw [hC.1 ⟨r.val, hr⟩ ⟨c1.val, hc1⟩ ⟨c2.val, hc2⟩]
        by_cases heq : c1 = c2
        · subst heq; simp
        · have hne : (⟨c1.val, hc1⟩ : Fin k) ≠ ⟨c2.val, hc2⟩ := by simp [Fin.ext_iff]; intro h; exact heq (Fin.ext h)
          simp [heq, hne]
      · simp only [hc1, hc2, ↓reduceDIte, inner_embedV2_V1]
        have hne : c1 ≠ c2 := fun h => hc2 (h ▸ hc1)
        simp [hne]
      · simp only [hc1, hc2, ↓reduceDIte, inner_embedV1_V2]
        have hne : c1 ≠ c2 := fun h => hc1 (h ▸ hc2)
        simp [hne]
      · simp only [hc1, hc2, ↓reduceDIte, inner_embedV1]
        rw [hA.1 ⟨r.val, Nat.lt_succ_of_lt hr⟩ ⟨c1.val - k, by omega⟩ ⟨c2.val - k, by omega⟩]
        by_cases heq : c1 = c2
        · subst heq; simp
        · have hne : (⟨c1.val - k, by omega⟩ : Fin (k + 1)) ≠ ⟨c2.val - k, by omega⟩ := by
            simp only [ne_eq, Fin.mk.injEq]; intro h; apply heq; apply Fin.ext; omega
          simp [heq, hne]
    · simp only [hr, ↓reduceDIte]
      by_cases hc1 : c1.val < k <;> by_cases hc2 : c2.val < k
      · simp only [hc1, hc2, ↓reduceDIte, inner_embedV1]
        rw [hB.1 ⟨r.val - k, by omega⟩ ⟨c1.val, Nat.lt_succ_of_lt hc1⟩ ⟨c2.val, Nat.lt_succ_of_lt hc2⟩]
        by_cases heq : c1 = c2
        · subst heq; simp
        · have hne : (⟨c1.val, Nat.lt_succ_of_lt hc1⟩ : Fin (k + 1)) ≠ ⟨c2.val, Nat.lt_succ_of_lt hc2⟩ := by
            simp only [ne_eq, Fin.mk.injEq]; intro h; exact heq (Fin.ext h)
          simp [heq, hne]
      · simp only [hc1, hc2, ↓reduceDIte]
        have hne : c1 ≠ c2 := fun h => hc2 (h ▸ hc1)
        simp only [hne, ↓reduceIte]
        by_cases hrc2 : r.val = c2.val
        · simp only [hrc2, ↓reduceIte, inner_embedV1]
          have hsub : (⟨c2.val - k, by omega⟩ : Fin (k + 1)) = ⟨r.val - k, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hsub]
          have hBalign := halign ⟨r.val - k, by omega⟩
          have hip := hB.1 ⟨r.val - k, by omega⟩ ⟨c1.val, Nat.lt_succ_of_lt hc1⟩ ⟨k, Nat.lt_succ_self k⟩
          have hne_k : (⟨c1.val, Nat.lt_succ_of_lt hc1⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            simp only [ne_eq, Fin.mk.injEq]; omega
          simp only [hne_k, ↓reduceIte, hBalign, inner_smul_right] at hip
          have hph_ne : ph ⟨r.val - k, by omega⟩ ≠ 0 := by
            intro hz; have h1 := hph ⟨r.val - k, by omega⟩; rw [hz, mul_zero_k] at h1
            exact StarField.one_ne_zero h1.symm
          exact mul_left_cancel_k hph_ne (hip.trans (mul_zero_k _).symm)
        · simp only [hrc2, ↓reduceIte, inner_embedV1_V2]
      · simp only [hc1, hc2, ↓reduceDIte]
        have hne : c1 ≠ c2 := fun h => hc1 (h ▸ hc2)
        simp only [hne, ↓reduceIte]
        by_cases hrc1 : r.val = c1.val
        · simp only [hrc1, ↓reduceIte, inner_embedV1]
          have hsub : (⟨c1.val - k, by omega⟩ : Fin (k + 1)) = ⟨r.val - k, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hsub]
          have hBalign := halign ⟨r.val - k, by omega⟩
          have hip := hB.1 ⟨r.val - k, by omega⟩ ⟨k, Nat.lt_succ_self k⟩ ⟨c2.val, Nat.lt_succ_of_lt hc2⟩
          have hne_k : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ ⟨c2.val, Nat.lt_succ_of_lt hc2⟩ := by
            simp only [ne_eq, Fin.mk.injEq]; omega
          simp only [hne_k, ↓reduceIte, hBalign, inner_smul_left] at hip
          have hph_ne : StarRing.star (ph ⟨r.val - k, by omega⟩) ≠ 0 := by
            intro hz; have h1 := hph ⟨r.val - k, by omega⟩; rw [hz, zero_mul_k] at h1
            exact StarField.one_ne_zero h1.symm
          exact mul_left_cancel_k hph_ne (hip.trans (mul_zero_k _).symm)
        · simp only [hrc1, ↓reduceIte, inner_embedV2_V1]
      · simp only [hc1, hc2, ↓reduceDIte]
        split <;> split
        · rename_i hrc1 hrc2
          have heq : c1 = c2 := Fin.ext (by omega)
          subst heq
          rw [inner_embedV1]
          simpa using hA.1 ⟨k, Nat.lt_succ_self k⟩ ⟨c1.val - k, by omega⟩ ⟨c1.val - k, by omega⟩
        · rename_i hrc1 hrc2
          have hne : c1 ≠ c2 := fun h => hrc2 (h ▸ hrc1)
          simp only [hne, ↓reduceIte]
          exact inner_embedV1_V2 _ _
        · rename_i hrc1 hrc2
          have hne : c1 ≠ c2 := fun h => hrc1 (h ▸ hrc2)
          simp only [hne, ↓reduceIte]
          exact inner_embedV2_V1 _ _
        · rename_i hrc1 hrc2
          rw [inner_embedV2]
          have h1 : (⟨c1.val - k, by omega⟩ : Fin (k + 1)) ≠ ⟨r.val - k, by omega⟩ := by
            simp only [ne_eq, Fin.mk.injEq]; omega
          have h2 : (⟨c2.val - k, by omega⟩ : Fin (k + 1)) ≠ ⟨r.val - k, by omega⟩ := by
            simp only [ne_eq, Fin.mk.injEq]; omega
          rw [hD.1 ⟨r.val - k, by omega⟩ _ _ h1 h2]
          by_cases heq : c1 = c2
          · subst heq; simp
          · have hne : (⟨c1.val - k, by omega⟩ : Fin (k + 1)) ≠ ⟨c2.val - k, by omega⟩ := by
              simp only [ne_eq, Fin.mk.injEq]; intro h; apply heq; apply Fin.ext; omega
            simp [heq, hne]
  · intro c r1 r2
    simp only [bridgeQLS]
    by_cases hc : c.val < k
    · simp only [hc, ↓reduceDIte]
      by_cases hr1 : r1.val < k <;> by_cases hr2 : r2.val < k
      · simp only [hr1, hr2, ↓reduceDIte, inner_embedV2]
        rw [hC.2 ⟨c.val, hc⟩ ⟨r1.val, hr1⟩ ⟨r2.val, hr2⟩]
        by_cases heq : r1 = r2
        · subst heq; simp
        · have hne : (⟨r1.val, hr1⟩ : Fin k) ≠ ⟨r2.val, hr2⟩ := by simp [Fin.ext_iff]; intro h; exact heq (Fin.ext h)
          simp [heq, hne]
      · simp only [hr1, hr2, ↓reduceDIte, inner_embedV2_V1]
        have hne : r1 ≠ r2 := fun h => hr2 (h ▸ hr1)
        simp [hne]
      · simp only [hr1, hr2, ↓reduceDIte, inner_embedV1_V2]
        have hne : r1 ≠ r2 := fun h => hr1 (h ▸ hr2)
        simp [hne]
      · simp only [hr1, hr2, ↓reduceDIte, inner_embedV1]
        rw [hB.2 ⟨c.val, Nat.lt_succ_of_lt hc⟩ ⟨r1.val - k, by omega⟩ ⟨r2.val - k, by omega⟩]
        by_cases heq : r1 = r2
        · subst heq; simp
        · have hne : (⟨r1.val - k, by omega⟩ : Fin (k + 1)) ≠ ⟨r2.val - k, by omega⟩ := by
            simp only [ne_eq, Fin.mk.injEq]; intro h; apply heq; apply Fin.ext; omega
          simp [heq, hne]
    · simp only [hc, ↓reduceDIte]
      by_cases hr1 : r1.val < k <;> by_cases hr2 : r2.val < k
      · simp only [hr1, hr2, ↓reduceDIte, inner_embedV1]
        rw [hA.2 ⟨c.val - k, by omega⟩ ⟨r1.val, Nat.lt_succ_of_lt hr1⟩ ⟨r2.val, Nat.lt_succ_of_lt hr2⟩]
        by_cases heq : r1 = r2
        · subst heq; simp
        · have hne : (⟨r1.val, Nat.lt_succ_of_lt hr1⟩ : Fin (k + 1)) ≠ ⟨r2.val, Nat.lt_succ_of_lt hr2⟩ := by
            simp only [ne_eq, Fin.mk.injEq]; intro h; exact heq (Fin.ext h)
          simp [heq, hne]
      · simp only [hr1, hr2, ↓reduceDIte]
        have hne : r1 ≠ r2 := fun h => hr2 (h ▸ hr1)
        simp only [hne, ↓reduceIte]
        by_cases hr2c : r2.val = c.val
        · simp only [hr2c, ↓reduceIte, inner_embedV1]
          have hip := hA.2 ⟨c.val - k, by omega⟩ ⟨r1.val, Nat.lt_succ_of_lt hr1⟩ ⟨k, Nat.lt_succ_self k⟩
          have hne_k : (⟨r1.val, Nat.lt_succ_of_lt hr1⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            simp only [ne_eq, Fin.mk.injEq]; omega
          simp only [hne_k, ↓reduceIte] at hip
          exact hip
        · simp only [hr2c, ↓reduceIte, inner_embedV1_V2]
      · simp only [hr1, hr2, ↓reduceDIte]
        have hne : r1 ≠ r2 := fun h => hr1 (h ▸ hr2)
        simp only [hne, ↓reduceIte]
        by_cases hr1c : r1.val = c.val
        · simp only [hr1c, ↓reduceIte, inner_embedV1]
          have hip := hA.2 ⟨c.val - k, by omega⟩ ⟨k, Nat.lt_succ_self k⟩ ⟨r2.val, Nat.lt_succ_of_lt hr2⟩
          have hne_k : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ ⟨r2.val, Nat.lt_succ_of_lt hr2⟩ := by
            simp only [ne_eq, Fin.mk.injEq]; omega
          simp only [hne_k, ↓reduceIte] at hip
          exact hip
        · simp only [hr1c, ↓reduceIte, inner_embedV2_V1]
      · simp only [hr1, hr2, ↓reduceDIte]
        split <;> split
        · rename_i hr1c hr2c
          have heq : r1 = r2 := Fin.ext (by omega)
          subst heq
          rw [inner_embedV1]
          simpa using hA.1 ⟨k, Nat.lt_succ_self k⟩ ⟨c.val - k, by omega⟩ ⟨c.val - k, by omega⟩
        · rename_i hr1c hr2c
          have hne : r1 ≠ r2 := fun h => hr2c (h ▸ hr1c)
          simp only [hne, ↓reduceIte]
          exact inner_embedV1_V2 _ _
        · rename_i hr1c hr2c
          have hne : r1 ≠ r2 := fun h => hr1c (h ▸ hr2c)
          simp only [hne, ↓reduceIte]
          exact inner_embedV2_V1 _ _
        · rename_i hr1c hr2c
          rw [inner_embedV2]
          have h1 : (⟨r1.val - k, by omega⟩ : Fin (k + 1)) ≠ ⟨c.val - k, by omega⟩ := by
            simp only [ne_eq, Fin.mk.injEq]; omega
          have h2 : (⟨r2.val - k, by omega⟩ : Fin (k + 1)) ≠ ⟨c.val - k, by omega⟩ := by
            simp only [ne_eq, Fin.mk.injEq]; omega
          rw [hD.2 ⟨c.val - k, by omega⟩ _ _ h1 h2]
          by_cases heq : r1 = r2
          · subst heq; simp
          · have hne : (⟨r1.val - k, by omega⟩ : Fin (k + 1)) ≠ ⟨r2.val - k, by omega⟩ := by
              simp only [ne_eq, Fin.mk.injEq]; intro h; apply heq; apply Fin.ext; omega
            simp [heq, hne]

/-! ### General Theorem 4: Cyclic Schur-Unitary Punctured-Array Theorem -/

theorem cyclicDiff_bounds {k : Nat} (i j : Fin (k + 1)) (hne : i ≠ j) :
    0 < (j.val + (k + 1) - i.val) % (k + 1) ∧ (j.val + (k + 1) - i.val) % (k + 1) < k + 1 := by
  have hi := i.isLt; have hj := j.isLt
  have hne_v : i.val ≠ j.val := fun h => hne (Fin.ext h)
  constructor
  · by_cases hlt : i.val < j.val
    · have h1 : j.val + (k + 1) - i.val = (j.val - i.val) + (k + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · exact Nat.mod_lt _ (by omega)

/-- Build a punctured `(k + 1) × (k + 1)` array in `K^k` from a unitary `V` and diagonal
    order-`(k + 1)` eigenvalues `P : Fin k → K`. -/
def cyclicSchurPunctured {k : Nat} (P : Fin k → K) (V : Fin k → Vec K k) :
    Fin (k + 1) → Fin (k + 1) → Vec K k :=
  fun i j r =>
    if h : i = j then 0
    else
      let d := (j.val + (k + 1) - i.val) % (k + 1)
      have hb := cyclicDiff_bounds i j h
      npowK (P r) i.val * V ⟨d - 1, by omega⟩ r

/-- **THEOREM (Cyclic Schur-Unitary Punctured-Array Theorem):**
    If `P r` are `(k + 1)`-th roots of unity, `V` is an ONB of `K^k`, and `W[d]_r = star((P r)^(d+1)) * V[d]_r`
    is also an ONB of `K^k`, then `cyclicSchurPunctured P V` is a valid punctured orthonormal array. -/
theorem cyclicSchurPunctured_isPunctured {k : Nat}
    (P : Fin k → K) (V : Fin k → Vec K k)
    (hP_unit : ∀ r : Fin k, StarRing.star (P r) * P r = 1)
    (hP_ord : ∀ r : Fin k, npowK (P r) (k + 1) = 1)
    (hV : IsONB V)
    (hMV : IsONB (fun d : Fin k => fun r : Fin k => StarRing.star (npowK (P r) (d.val + 1)) * V d r)) :
    IsPuncturedArray (cyclicSchurPunctured P V) := by
  have hpow_unit : ∀ (r : Fin k) (m : Nat), StarRing.star (npowK (P r) m) * npowK (P r) m = 1 := by
    intro r m
    induction m with
    | zero => simp [npowK, StarRing.star_one, StarRing.one_mul]
    | succ t ih =>
      simp only [npowK, StarRing.star_mul]
      rw [mul_four_swap, hP_unit r, ih, StarRing.one_mul]
  have hpow_add : ∀ (r : Fin k) (a b : Nat), npowK (P r) (a + b) = npowK (P r) a * npowK (P r) b := by
    intro r a b
    induction a with
    | zero => simp [npowK, StarRing.one_mul]
    | succ t ih => rw [Nat.succ_add]; simp only [npowK, ih, StarRing.mul_assoc]
  have hpow_shift : ∀ (r : Fin k) (i j : Fin (k + 1)), i ≠ j →
      let d := (j.val + (k + 1) - i.val) % (k + 1)
      npowK (P r) i.val = npowK (P r) j.val * StarRing.star (npowK (P r) d) := by
    intro r i j hij
    dsimp only
    let d := (j.val + (k + 1) - i.val) % (k + 1)
    have hmod : (i.val + d) = j.val ∨ (i.val + d) = j.val + (k + 1) := by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hi_lt : i.val < k + 1 := i.isLt
      have hj_lt : j.val < k + 1 := j.isLt
      by_cases hlt : i.val < j.val
      · left; have hd : d = j.val - i.val := by
          change (j.val + (k + 1) - i.val) % (k + 1) = j.val - i.val
          have : j.val + (k + 1) - i.val = (j.val - i.val) + (k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · right; have hd : d = j.val + (k + 1) - i.val := by
          change (j.val + (k + 1) - i.val) % (k + 1) = j.val + (k + 1) - i.val
          exact Nat.mod_eq_of_lt (by omega)
        omega
    have heq_pow : npowK (P r) i.val * npowK (P r) d = npowK (P r) j.val := by
      rw [← hpow_add]
      rcases hmod with h1 | h2
      · rw [h1]
      · rw [h2, hpow_add, hP_ord r, mul_one_k]
    calc npowK (P r) i.val
        = npowK (P r) i.val * (npowK (P r) d * StarRing.star (npowK (P r) d)) := by
            rw [StarRing.mul_comm (npowK (P r) d), hpow_unit r d, mul_one_k]
      _ = (npowK (P r) i.val * npowK (P r) d) * StarRing.star (npowK (P r) d) :=
            (StarRing.mul_assoc _ _ _).symm
      _ = npowK (P r) j.val * StarRing.star (npowK (P r) d) := by rw [heq_pow]
  constructor
  · intro i j1 j2 hj1 hj2
    have hne1 : i ≠ j1 := fun h => hj1 h.symm
    have hne2 : i ≠ j2 := fun h => hj2 h.symm
    have hb1 := cyclicDiff_bounds i j1 hne1
    have hb2 := cyclicDiff_bounds i j2 hne2
    simp only [inner, cyclicSchurPunctured, hne1, hne2, ↓reduceDIte]
    let d1 : Fin k := ⟨(j1.val + (k + 1) - i.val) % (k + 1) - 1, by omega⟩
    let d2 : Fin k := ⟨(j2.val + (k + 1) - i.val) % (k + 1) - 1, by omega⟩
    calc finSum k (fun r => StarRing.star (npowK (P r) i.val * V d1 r) * (npowK (P r) i.val * V d2 r))
        = finSum k (fun r => StarRing.star (V d1 r) * V d2 r) := by
            apply finSum_congr; intro r
            rw [StarRing.star_mul, mul_four_swap, hpow_unit r i.val, StarRing.one_mul]
      _ = if d1 = d2 then 1 else 0 := hV d1 d2
      _ = if j1 = j2 then 1 else 0 := by
            have hiff : d1 = d2 ↔ j1 = j2 := by
              constructor
              · intro hd
                have hval : (j1.val + (k + 1) - i.val) % (k + 1) - 1 = (j2.val + (k + 1) - i.val) % (k + 1) - 1 :=
                  congrArg Fin.val hd
                have hmod_eq : (j1.val + (k + 1) - i.val) % (k + 1) = (j2.val + (k + 1) - i.val) % (k + 1) := by omega
                have hlti := i.isLt; have hlt1 := j1.isLt; have hlt2 := j2.isLt
                have hmod_eval : ∀ (x : Fin (k + 1)),
                    (x.val + (k + 1) - i.val) % (k + 1) =
                    if i.val ≤ x.val then x.val - i.val else x.val + (k + 1) - i.val := by
                  intro x; have hx := x.isLt
                  by_cases hix : i.val ≤ x.val
                  · simp only [hix, ↓reduceIte]
                    rw [show x.val + (k + 1) - i.val = (x.val - i.val) + (k + 1) by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  · simp only [hix, ↓reduceIte]
                    exact Nat.mod_eq_of_lt (by omega)
                rw [hmod_eval j1, hmod_eval j2] at hmod_eq
                apply Fin.ext
                by_cases c1 : i.val ≤ j1.val <;> by_cases c2 : i.val ≤ j2.val <;>
                  simp only [c1, c2, ↓reduceIte] at hmod_eq <;> omega
              · intro hj; subst hj; rfl
            by_cases h : j1 = j2
            · simp [h, hiff.mpr h]
            · simp [h, mt hiff.mp h]
  · intro j i1 i2 hi1 hi2
    have hb1 := cyclicDiff_bounds i1 j hi1
    have hb2 := cyclicDiff_bounds i2 j hi2
    simp only [inner, cyclicSchurPunctured, hi1, hi2, ↓reduceDIte]
    let m1 := (j.val + (k + 1) - i1.val) % (k + 1)
    let m2 := (j.val + (k + 1) - i2.val) % (k + 1)
    let d1 : Fin k := ⟨m1 - 1, by omega⟩
    let d2 : Fin k := ⟨m2 - 1, by omega⟩
    have hdm1 : d1.val + 1 = m1 := by dsimp only [d1]; omega
    have hdm2 : d2.val + 1 = m2 := by dsimp only [d2]; omega
    calc finSum k (fun r => StarRing.star (npowK (P r) i1.val * V d1 r) * (npowK (P r) i2.val * V d2 r))
        = finSum k (fun r =>
            StarRing.star (StarRing.star (npowK (P r) (d1.val + 1)) * V d1 r) *
            (StarRing.star (npowK (P r) (d2.val + 1)) * V d2 r)) := by
            apply finSum_congr; intro r
            rw [hpow_shift r i1 j hi1, hpow_shift r i2 j hi2, hdm1, hdm2,
                StarRing.mul_assoc (npowK (P r) j.val), StarRing.mul_assoc (npowK (P r) j.val),
                StarRing.star_mul, mul_four_swap, hpow_unit r j.val, StarRing.one_mul]
      _ = if d1 = d2 then 1 else 0 := hMV d1 d2
      _ = if i1 = i2 then 1 else 0 := by
            have hiff : d1 = d2 ↔ i1 = i2 := by
              constructor
              · intro hd
                have hval : m1 - 1 = m2 - 1 := congrArg Fin.val hd
                have hmod_eq : (j.val + (k + 1) - i1.val) % (k + 1) = (j.val + (k + 1) - i2.val) % (k + 1) := by omega
                have hltj := j.isLt; have hlt1 := i1.isLt; have hlt2 := i2.isLt
                have hmod_eval : ∀ (x : Fin (k + 1)),
                    (j.val + (k + 1) - x.val) % (k + 1) =
                    if x.val ≤ j.val then j.val - x.val else j.val + (k + 1) - x.val := by
                  intro x; have hx := x.isLt
                  by_cases hxj : x.val ≤ j.val
                  · simp only [hxj, ↓reduceIte]
                    rw [show j.val + (k + 1) - x.val = (j.val - x.val) + (k + 1) by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  · simp only [hxj, ↓reduceIte]
                    exact Nat.mod_eq_of_lt (by omega)
                rw [hmod_eval i1, hmod_eval i2] at hmod_eq
                apply Fin.ext
                by_cases c1 : i1.val ≤ j.val <;> by_cases c2 : i2.val ≤ j.val <;>
                  simp only [c1, c2, ↓reduceIte] at hmod_eq <;> omega
              · intro hi; subst hi; rfl
            by_cases h : i1 = i2
            · simp [h, hiff.mpr h]
            · simp [h, mt hiff.mp h]

/-! ### General Theorem 5: Universal Multiplicative Closure for `MCISQLS` -/

theorem div_lt_of_fin_mul {n m : Nat} (idx : Fin (n * m)) : idx.val / m < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ idx.isLt)

theorem pair_lt_mul {n m : Nat} (i : Fin n) (j : Fin m) : i.val * m + j.val < n * m := by
  have hi : i.val + 1 ≤ n := i.isLt
  have hle : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m hi
  have hmul : i.val * m + m = (i.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Kronecker tensor product of `u ∈ K^n` and `v ∈ K^m` in `K^{n * m}`. -/
def kronVec {n m : Nat} (hm : 0 < m) (u : Vec K n) (v : Vec K m) : Vec K (n * m) :=
  fun idx => u ⟨idx.val / m, div_lt_of_fin_mul idx⟩ * v ⟨idx.val % m, Nat.mod_lt idx.val hm⟩

theorem inner_kronVec {n m : Nat} (hm : 0 < m) (u1 u2 : Vec K n) (v1 v2 : Vec K m) :
    inner (kronVec hm u1 v1) (kronVec hm u2 v2) = inner u1 u2 * inner v1 v2 := by
  simp only [inner, kronVec]
  rw [finSum_prod]
  calc finSum n (fun i => finSum m (fun j =>
        StarRing.star (u1 ⟨(i.val * m + j.val) / m, _⟩ * v1 ⟨(i.val * m + j.val) % m, _⟩) *
        (u2 ⟨(i.val * m + j.val) / m, _⟩ * v2 ⟨(i.val * m + j.val) % m, _⟩)))
      = finSum n (fun i => (StarRing.star (u1 i) * u2 i) * finSum m (fun j => StarRing.star (v1 j) * v2 j)) := by
          apply finSum_congr; intro i
          rw [← finSum_mul_left]
          apply finSum_congr; intro j
          have hdiv : (i.val * m + j.val) / m = i.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
          have hmod : (i.val * m + j.val) % m = j.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          have h1 : (⟨(i.val * m + j.val) / m, div_lt_of_fin_mul ⟨i.val * m + j.val, pair_lt_mul i j⟩⟩ : Fin n) = i :=
            Fin.ext hdiv
          have h2 : (⟨(i.val * m + j.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
          simp only [h1, h2, StarRing.star_mul, mul_four_swap]
    _ = finSum n (fun i => StarRing.star (u1 i) * u2 i) * finSum m (fun j => StarRing.star (v1 j) * v2 j) :=
          finSum_mul_right _ _

/-- Projective ray equivalence on Kronecker products of unit vectors factorizes cleanly. -/
theorem rayEq_kronVec_iff {n m : Nat} (hm : 0 < m)
    {u1 u2 : Vec K n} {v1 v2 : Vec K m}
    (hu1 : inner u1 u1 = 1) (hv1 : inner v1 v1 = 1) :
    RayEq (kronVec hm u1 v1) (kronVec hm u2 v2) ↔ RayEq u1 u2 ∧ RayEq v1 v2 := by
  constructor
  · intro ⟨c, hc, heq⟩
    have hex_u : ∃ i0 : Fin n, u1 i0 ≠ 0 := by
      apply Classical.byContradiction; intro hall
      have hz : ∀ i : Fin n, u1 i = 0 := fun i =>
        Classical.byContradiction fun hne => hall ⟨i, hne⟩
      have h0 : inner u1 u1 = 0 := by
        simp only [inner]; rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero n
        · intro i; rw [hz i, StarRing.star_zero, zero_mul_k]
      rw [hu1] at h0; exact StarField.one_ne_zero h0
    have hex_v : ∃ j0 : Fin m, v1 j0 ≠ 0 := by
      apply Classical.byContradiction; intro hall
      have hz : ∀ j : Fin m, v1 j = 0 := fun j =>
        Classical.byContradiction fun hne => hall ⟨j, hne⟩
      have h0 : inner v1 v1 = 0 := by
        simp only [inner]; rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero m
        · intro j; rw [hz j, StarRing.star_zero, zero_mul_k]
      rw [hv1] at h0; exact StarField.one_ne_zero h0
    rcases hex_u with ⟨i0, hi0⟩
    rcases hex_v with ⟨j0, hj0⟩
    have hcell : ∀ (i : Fin n) (j : Fin m), u1 i * v1 j = c * (u2 i * v2 j) := by
      intro i j
      have h := heq ⟨i.val * m + j.val, pair_lt_mul i j⟩
      have hdiv : (i.val * m + j.val) / m = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (i.val * m + j.val) % m = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have h1 : (⟨(i.val * m + j.val) / m, div_lt_of_fin_mul ⟨i.val * m + j.val, pair_lt_mul i j⟩⟩ : Fin n) = i :=
        Fin.ext hdiv
      have h2 : (⟨(i.val * m + j.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
      simpa only [kronVec, h1, h2] using h
    have h00 := hcell i0 j0
    have hu2_ne : u2 i0 ≠ 0 := by
      intro hz; rw [hz, zero_mul_k, mul_zero_k] at h00
      exact mul_ne_zero_k hi0 hj0 h00
    have hv2_ne : v2 j0 ≠ 0 := by
      intro hz; rw [hz, mul_zero_k, mul_zero_k] at h00
      exact mul_ne_zero_k hi0 hj0 h00
    constructor
    · refine ⟨c * v2 j0 * StarField.inv (v1 j0),
        mul_ne_zero_k (mul_ne_zero_k hc hv2_ne) (inv_ne_zero_k hj0), fun i => ?_⟩
      have hi := hcell i j0
      calc u1 i = (u1 i * v1 j0) * StarField.inv (v1 j0) := by
              rw [StarRing.mul_assoc, StarField.mul_inv _ hj0, mul_one_k]
        _ = (c * (u2 i * v2 j0)) * StarField.inv (v1 j0) := by rw [hi]
        _ = (c * v2 j0 * StarField.inv (v1 j0)) * u2 i := by
              rw [StarRing.mul_comm (u2 i) (v2 j0), ← StarRing.mul_assoc c (v2 j0) (u2 i),
                  StarRing.mul_assoc (c * v2 j0) (u2 i) (StarField.inv (v1 j0)),
                  StarRing.mul_comm (u2 i) (StarField.inv (v1 j0)),
                  ← StarRing.mul_assoc (c * v2 j0)]
    · refine ⟨c * u2 i0 * StarField.inv (u1 i0),
        mul_ne_zero_k (mul_ne_zero_k hc hu2_ne) (inv_ne_zero_k hi0), fun j => ?_⟩
      have hj := hcell i0 j
      calc v1 j = StarField.inv (u1 i0) * (u1 i0 * v1 j) := by
              rw [← StarRing.mul_assoc, inv_mul_k hi0, StarRing.one_mul]
        _ = StarField.inv (u1 i0) * (c * (u2 i0 * v2 j)) := by rw [hj]
        _ = (c * u2 i0 * StarField.inv (u1 i0)) * v2 j := by
              rw [← StarRing.mul_assoc c (u2 i0) (v2 j),
                  ← StarRing.mul_assoc (StarField.inv (u1 i0)) (c * u2 i0) (v2 j),
                  StarRing.mul_comm (StarField.inv (u1 i0)) (c * u2 i0)]
  · intro ⟨⟨cu, hcu, hu⟩, ⟨cv, hcv, hv⟩⟩
    refine ⟨cu * cv, mul_ne_zero_k hcu hcv, fun idx => ?_⟩
    simp only [kronVec]
    rw [hu, hv, mul_four_swap]

/-- The Universal Block-Tensor `MCISQLS(n * m)` construction from `MCISQLS(n)` `A`,
    `MCISQLS(m)` `B`, and any `MCQLS(m)` `C` (NO parity restriction on `n` or `m`!). -/
def blockTensorMCISQLS {n m : Nat} (hm : 0 < m)
    (A : Fin n → Fin n → Vec K n)
    (B : Fin m → Fin m → Vec K m)
    (C : Fin m → Fin m → Vec K m) :
    Fin (n * m) → Fin (n * m) → Vec K (n * m) :=
  fun r c =>
    let bi : Fin n := ⟨r.val / m, div_lt_of_fin_mul r⟩
    let bj : Fin n := ⟨c.val / m, div_lt_of_fin_mul c⟩
    let si : Fin m := ⟨r.val % m, Nat.mod_lt r.val hm⟩
    let sj : Fin m := ⟨c.val % m, Nat.mod_lt c.val hm⟩
    kronVec hm (A bi bj)
      (if bi.val = bj.val then B si sj else if bi.val < bj.val then C si sj else C sj si)

/-- **THEOREM (Universal Multiplicative Closure of `MCISQLS` — QLS, Symmetry, Idempotence):**
    For ANY `n, m ≥ 1`, if `A` is an `MCISQLS(n)`, `B` is an `MCISQLS(m)`, and `C` is any `MCQLS(m)`,
    then `blockTensorMCISQLS hm A B C` is a valid symmetric idempotent `QLS(n * m)`. -/
theorem blockTensorMCISQLS_core {n m : Nat} (hm : 0 < m)
    {A : Fin n → Fin n → Vec K n} {B C : Fin m → Fin m → Vec K m}
    (hA : IsMCISQLS A) (hB : IsMCISQLS B) (hC : IsMCQLS C) :
    IsQLS (blockTensorMCISQLS hm A B C) ∧
    (∀ r c : Fin (n * m), RayEq (blockTensorMCISQLS hm A B C r c) (blockTensorMCISQLS hm A B C c r)) ∧
    (∀ r : Fin (n * m), RayEq (blockTensorMCISQLS hm A B C r r) (stdBasis r)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro r c1 c2
    simp only [blockTensorMCISQLS, inner_kronVec]
    let bi : Fin n := ⟨r.val / m, div_lt_of_fin_mul r⟩
    let bj1 : Fin n := ⟨c1.val / m, div_lt_of_fin_mul c1⟩
    let bj2 : Fin n := ⟨c2.val / m, div_lt_of_fin_mul c2⟩
    let si : Fin m := ⟨r.val % m, Nat.mod_lt r.val hm⟩
    let sj1 : Fin m := ⟨c1.val % m, Nat.mod_lt c1.val hm⟩
    let sj2 : Fin m := ⟨c2.val % m, Nat.mod_lt c2.val hm⟩
    rw [hA.1.1 bi bj1 bj2]
    by_cases hb : bj1 = bj2
    · have hveq : c1.val / m = c2.val / m := congrArg Fin.val hb
      have hcs : c1 = c2 ↔ sj1 = sj2 := by
        constructor
        · intro h; subst h; rfl
        · intro hs
          apply Fin.ext
          have h1 := Nat.div_add_mod c1.val m
          have h2 := Nat.div_add_mod c2.val m
          have hsv : c1.val % m = c2.val % m := congrArg Fin.val hs
          rw [hveq, hsv] at h1
          omega
      simp only [hb, ↓reduceIte, StarRing.one_mul, hveq]
      by_cases h1 : r.val / m = c2.val / m
      · simp only [h1, ↓reduceIte]
        rw [hB.1.1 si sj1 sj2]
        by_cases hs : sj1 = sj2
        · simp [hs, hcs.mpr hs]
        · simp [hs, mt hcs.mp hs]
      · by_cases hlt : r.val / m < c2.val / m
        · simp only [h1, hlt, ↓reduceIte]
          rw [hC.1.1 si sj1 sj2]
          by_cases hs : sj1 = sj2
          · simp [hs, hcs.mpr hs]
          · simp [hs, mt hcs.mp hs]
        · simp only [h1, hlt, ↓reduceIte]
          rw [hC.1.2 si sj1 sj2]
          by_cases hs : sj1 = sj2
          · simp [hs, hcs.mpr hs]
          · simp [hs, mt hcs.mp hs]
    · have hne : c1 ≠ c2 := fun h => hb (by subst h; rfl)
      simp only [hb, hne, ↓reduceIte, zero_mul_k]
  · intro c r1 r2
    simp only [blockTensorMCISQLS, inner_kronVec]
    let bj : Fin n := ⟨c.val / m, div_lt_of_fin_mul c⟩
    let bi1 : Fin n := ⟨r1.val / m, div_lt_of_fin_mul r1⟩
    let bi2 : Fin n := ⟨r2.val / m, div_lt_of_fin_mul r2⟩
    let sj : Fin m := ⟨c.val % m, Nat.mod_lt c.val hm⟩
    let si1 : Fin m := ⟨r1.val % m, Nat.mod_lt r1.val hm⟩
    let si2 : Fin m := ⟨r2.val % m, Nat.mod_lt r2.val hm⟩
    rw [hA.1.2 bj bi1 bi2]
    by_cases hb : bi1 = bi2
    · have hveq : r1.val / m = r2.val / m := congrArg Fin.val hb
      have hrs : r1 = r2 ↔ si1 = si2 := by
        constructor
        · intro h; subst h; rfl
        · intro hs
          apply Fin.ext
          have h1 := Nat.div_add_mod r1.val m
          have h2 := Nat.div_add_mod r2.val m
          have hsv : r1.val % m = r2.val % m := congrArg Fin.val hs
          rw [hveq, hsv] at h1
          omega
      simp only [hb, ↓reduceIte, StarRing.one_mul, hveq]
      by_cases h1 : r2.val / m = c.val / m
      · simp only [h1, ↓reduceIte]
        rw [hB.1.2 sj si1 si2]
        by_cases hs : si1 = si2
        · simp [hs, hrs.mpr hs]
        · simp [hs, mt hrs.mp hs]
      · by_cases hlt : r2.val / m < c.val / m
        · simp only [h1, hlt, ↓reduceIte]
          rw [hC.1.2 sj si1 si2]
          by_cases hs : si1 = si2
          · simp [hs, hrs.mpr hs]
          · simp [hs, mt hrs.mp hs]
        · simp only [h1, hlt, ↓reduceIte]
          rw [hC.1.1 sj si1 si2]
          by_cases hs : si1 = si2
          · simp [hs, hrs.mpr hs]
          · simp [hs, mt hrs.mp hs]
    · have hne : r1 ≠ r2 := fun h => hb (by subst h; rfl)
      simp only [hb, hne, ↓reduceIte, zero_mul_k]
  · intro r c
    simp only [blockTensorMCISQLS]
    let bi : Fin n := ⟨r.val / m, div_lt_of_fin_mul r⟩
    let bj : Fin n := ⟨c.val / m, div_lt_of_fin_mul c⟩
    let si : Fin m := ⟨r.val % m, Nat.mod_lt r.val hm⟩
    let sj : Fin m := ⟨c.val % m, Nat.mod_lt c.val hm⟩
    have huA : inner (A bi bj) (A bi bj) = 1 := by simpa using hA.1.1 bi bj bj
    have huB : inner (B si sj) (B si sj) = 1 := by simpa using hB.1.1 si sj sj
    have huC1 : inner (C si sj) (C si sj) = 1 := by simpa using hC.1.1 si sj sj
    have huC2 : inner (C sj si) (C sj si) = 1 := by simpa using hC.1.1 sj si si
    by_cases heq : r.val / m = c.val / m
    · have h1 : (if r.val / m = c.val / m then B si sj else if r.val / m < c.val / m then C si sj else C sj si) = B si sj := by
        simp [heq]
      have h2 : (if c.val / m = r.val / m then B sj si else if c.val / m < r.val / m then C sj si else C si sj) = B sj si := by
        simp [heq]
      change RayEq (kronVec hm (A bi bj) _) (kronVec hm (A bj bi) _)
      rw [h1, h2]
      exact (rayEq_kronVec_iff hm huA huB).mpr ⟨hA.2.1 bi bj, hB.2.1 si sj⟩
    · have heq' : c.val / m ≠ r.val / m := fun h => heq h.symm
      by_cases hlt : r.val / m < c.val / m
      · have hgt : ¬ c.val / m < r.val / m := by omega
        simp only [heq, heq', hlt, hgt, ↓reduceIte]
        exact (rayEq_kronVec_iff hm huA huC1).mpr ⟨hA.2.1 bi bj, rayEq_refl (C si sj)⟩
      · have hgt : c.val / m < r.val / m := by omega
        simp only [heq, heq', hlt, hgt, ↓reduceIte]
        exact (rayEq_kronVec_iff hm huA huC2).mpr ⟨hA.2.1 bi bj, rayEq_refl (C sj si)⟩
  · intro r
    simp only [blockTensorMCISQLS, ↓reduceIte]
    let bi : Fin n := ⟨r.val / m, div_lt_of_fin_mul r⟩
    let si : Fin m := ⟨r.val % m, Nat.mod_lt r.val hm⟩
    rcases hA.2.2.1 bi with ⟨ca, hca, ha⟩
    rcases hB.2.2.1 si with ⟨cb, hcb, hb⟩
    refine ⟨ca * cb, mul_ne_zero_k hca hcb, fun idx => ?_⟩
    simp only [kronVec, stdBasis]
    rw [ha, hb]
    simp only [stdBasis]
    by_cases hidx : idx = r
    · subst hidx
      simp only [bi, si, ↓reduceIte, mul_one_k]
    · have hne : (⟨idx.val / m, div_lt_of_fin_mul idx⟩ : Fin n) ≠ bi ∨
                 (⟨idx.val % m, Nat.mod_lt idx.val hm⟩ : Fin m) ≠ si := by
        apply Classical.byContradiction; intro hboth
        apply hidx
        apply Fin.ext
        have h1 : idx.val / m = r.val / m :=
          Classical.byContradiction fun hne1 => hboth (Or.inl (fun h => hne1 (congrArg Fin.val h)))
        have h2 : idx.val % m = r.val % m :=
          Classical.byContradiction fun hne2 => hboth (Or.inr (fun h => hne2 (congrArg Fin.val h)))
        have hd1 := Nat.div_add_mod idx.val m
        have hd2 := Nat.div_add_mod r.val m
        rw [h1, h2] at hd1
        omega
      simp only [hidx, ↓reduceIte, mul_zero_k]
      rcases hne with hne1 | hne2
      · simp [hne1, mul_zero_k, zero_mul_k]
      · simp [hne2, mul_zero_k]

end

end QLDF.QuantumLatin
