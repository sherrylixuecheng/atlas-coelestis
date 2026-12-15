module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import QLDF.Algebra
public import QLDF.QuantumLatin

/-!
# Breaking the `n ≡ 2 (mod 4)` Barrier for `MCISQLS(n)` (`QLDF.MCISQLSCrystals`)

Formalizes our exact solutions to the open problem of `arXiv:2609.24653v1` (Zhang & Cao,
September 21, 2026), which established `MCISQLS(n)` only for `n ≡ 2 (mod 4), n ≥ 6`:

1. **Pigeonhole & Symmetric Upper-Triangular Cardinality Engine:**
   `fin_no_surj_lt`, `fin_surj_inj`, `triIdx`/`triDecode`, `hasCardinality_symm_upper`,
   `hasCardinality_symm_upper_distinct`, `isMCQLS_all_distinct`.
2. **General Zero-Diagonal Abelian-Group-Invariant 3-Tensor Theorem (`groupTensor_isMCISQLS`):**
   For any finite abelian group `(Fin n, add, neg, zero)` with `n ≥ 4` and any zero-diagonal
   involution-symmetric orthonormal matrix `M` with full off-diagonal support, `groupTensor G M`
   is literally an `IsMCISQLS`.
3. **Complete Universal Multiplicative Closure (`blockTensorMCISQLS_isMCISQLS`):**
   For ANY `n ≥ 1, m ≥ 1` (all parities!), `MCISQLS(n) × MCISQLS(m) × MCQLS(m) → MCISQLS(n * m)`.
4. **Three Exact Primitive Crystals Breaking All Three Previously Open Residue Classes mod 4:**
   - **Crystal 1 (`n = 7 ≡ 3 mod 4`, `ℤ_7`):**
     - `mcisqls_7_family`: infinite 1-parameter continuous real algebraic manifold
       `3a² + b² + c² = 1, (a - b)c = a(a + b)` (`a, b, c ≠ 0`);
     - `mcisqls_7_rational` & `mcisqls_7_ratK`: pure rational specialization `(2/7, 1/7, 6/7)` over `ℚ`!
   - **Crystal 2 (`n = 8 ≡ 0 mod 4`, `ℤ_8`):**
     - `mcisqls_8_complex`: exact complex crystal in `(1/6)ℤ[i, √5, √6]` — first-ever `n ≡ 0 (mod 4)`!
   - **Crystal 3 (`n = 9 ≡ 1 mod 4`, `ℤ_3 × ℤ_3`):**
     - `mcisqls_9_golden`: exact real Golden-Ratio crystal in `(1/6)ℤ[√5]`!
-/

namespace QLDF.MCISQLSCrystals

open QLDF.Algebra
open QLDF.QuantumLatin

@[expose] public section

/-! ### Finite Pigeonhole & Upper-Triangular Enumeration -/

/-- No surjection exists from `Fin a` onto `Fin b` when `a < b` (pure Lean, zero Mathlib). -/
theorem fin_no_surj_lt : ∀ {a b : Nat}, a < b → ∀ f : Fin a → Fin b,
    ¬ (∀ y : Fin b, ∃ x : Fin a, f x = y)
  | 0, b, hab, _, hsurj => by
      rcases hsurj ⟨0, hab⟩ with ⟨x, _⟩
      exact Fin.elim0 x
  | a + 1, 0, hab, _, _ => by omega
  | a + 1, b + 1, hab, f, hsurj => by
      have hab' : a < b := by omega
      have hb_pos : 0 < b := by omega
      let lastA : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
      let lastB : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
      let z : Fin (b + 1) := f lastA
      let swap : Fin (b + 1) → Fin (b + 1) :=
        fun y => if y = z then lastB else if y = lastB then z else y
      have hswap_inv : ∀ y : Fin (b + 1), swap (swap y) = y := by
        intro y
        by_cases h1 : y = z
        · rw [h1]; dsimp only [swap]; simp only [↓reduceIte]
          by_cases hzl : lastB = z <;> simp [hzl]
        · by_cases h2 : y = lastB
          · have hnz : lastB ≠ z := by rwa [← h2]
            rw [h2]; dsimp only [swap]; simp only [hnz, ↓reduceIte]
          · dsimp only [swap]; simp only [h1, h2, ↓reduceIte]
      have hswap_z : swap z = lastB := by simp [swap]
      let g : Fin a → Fin b := fun x =>
        let w := swap (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
        if hw : w.val < b then ⟨w.val, hw⟩ else ⟨0, hb_pos⟩
      apply fin_no_surj_lt hab' g
      intro y
      let y' : Fin (b + 1) := ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
      have hy'_ne_last : y' ≠ lastB := by
        intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt y.isLt this
      have htarget_ne_z : swap y' ≠ z := by
        intro h
        have h1 := congrArg swap h
        rw [hswap_inv, hswap_z] at h1
        exact hy'_ne_last h1
      rcases hsurj (swap y') with ⟨x, hx⟩
      have hx_ne_last : x ≠ lastA := by
        intro h; subst h; exact htarget_ne_z hx.symm
      have hx_lt : x.val < a := by
        have := x.isLt
        have hne : x.val ≠ a := fun h => hx_ne_last (Fin.ext h)
        omega
      refine ⟨⟨x.val, hx_lt⟩, ?_⟩
      have hcast : (⟨x.val, Nat.lt_succ_of_lt hx_lt⟩ : Fin (a + 1)) = x := Fin.ext rfl
      have hsw : swap (f ⟨x.val, Nat.lt_succ_of_lt hx_lt⟩) = y' := by
        rw [hcast, hx, hswap_inv]
      dsimp only [g]
      rw [hsw]
      have hlt : y'.val < b := y.isLt
      simp only [hlt, ↓reduceDIte]
      exact Fin.ext rfl

/-- Any surjection `Fin N → Fin N` is injective (by finite pigeonhole). -/
theorem fin_surj_inj {N : Nat} (f : Fin N → Fin N) (hsurj : ∀ y : Fin N, ∃ x : Fin N, f x = y) :
    ∀ x1 x2 : Fin N, f x1 = f x2 → x1 = x2 := by
  intro x1 x2 heq
  apply Classical.byContradiction
  intro hne
  cases N with
  | zero => exact Fin.elim0 x1
  | succ k =>
    -- Delete x2 from domain to get a surjection Fin k → Fin (k + 1)!
    let skip : Fin k → Fin (k + 1) := fun i =>
      if i.val < x2.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    apply fin_no_surj_lt (Nat.lt_succ_self k) (fun i => f (skip i))
    intro y
    rcases hsurj y with ⟨x, hx⟩
    by_cases hxx2 : x = x2
    · subst hxx2
      -- Use x1 instead of x2!
      by_cases hlt : x1.val < x.val
      · refine ⟨⟨x1.val, by omega⟩, ?_⟩
        dsimp only [skip]; simp only [hlt, ↓reduceIte]
        have h1 : (⟨x1.val, Nat.lt_succ_of_lt (by omega)⟩ : Fin (k + 1)) = x1 := Fin.ext rfl
        rw [h1, heq, hx]
      · have hgt : x.val < x1.val := by
          have hv : x1.val ≠ x.val := fun h => hne (Fin.ext h)
          omega
        refine ⟨⟨x1.val - 1, by omega⟩, ?_⟩
        dsimp only [skip]
        have hnot : ¬ (x1.val - 1 < x.val) := by omega
        simp only [hnot, ↓reduceIte]
        have h1 : (⟨x1.val - 1 + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (k + 1)) = x1 := by
          apply Fin.ext; dsimp only; omega
        rw [h1, heq, hx]
    · by_cases hlt : x.val < x2.val
      · refine ⟨⟨x.val, by omega⟩, ?_⟩
        dsimp only [skip]; simp only [hlt, ↓reduceIte]
        have h1 : (⟨x.val, Nat.lt_succ_of_lt (by omega)⟩ : Fin (k + 1)) = x := Fin.ext rfl
        rw [h1, hx]
      · have hgt : x2.val < x.val := by
          have hv : x.val ≠ x2.val := fun h => hxx2 (Fin.ext h)
          omega
        refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
        dsimp only [skip]
        have hnot : ¬ (x.val - 1 < x2.val) := by omega
        simp only [hnot, ↓reduceIte]
        have h1 : (⟨x.val - 1 + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (k + 1)) = x := by
          apply Fin.ext; dsimp only; omega
        rw [h1, hx]

theorem tri_succ (k : Nat) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + k + 1 := by
  have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
    calc (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add _ _ _
      _ = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
  rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  omega

theorem tri_mono {a b : Nat} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- Encode an upper-triangular pair `(i, j)` (`i ≤ j`) in `Fin n` into `Fin (n * (n + 1) / 2)`. -/
def triIdx (n : Nat) (i j : Fin n) (hle : i.val ≤ j.val) : Fin (n * (n + 1) / 2) :=
  ⟨j.val * (j.val + 1) / 2 + i.val, by
    have h1 := tri_succ j.val
    have h2 : (j.val + 1) * (j.val + 2) / 2 ≤ n * (n + 1) / 2 := tri_mono j.isLt
    omega⟩

theorem triIdx_inj {n : Nat} {i1 j1 i2 j2 : Fin n} (h1 : i1.val ≤ j1.val) (h2 : i2.val ≤ j2.val)
    (heq : (triIdx n i1 j1 h1).val = (triIdx n i2 j2 h2).val) : i1 = i2 ∧ j1 = j2 := by
  simp only [triIdx] at heq
  by_cases hlt : j1.val < j2.val
  · have hm : (j1.val + 1) * (j1.val + 2) / 2 ≤ j2.val * (j2.val + 1) / 2 := tri_mono hlt
    have hs := tri_succ j1.val
    omega
  · by_cases hgt : j2.val < j1.val
    · have hm : (j2.val + 1) * (j2.val + 2) / 2 ≤ j1.val * (j1.val + 1) / 2 := tri_mono hgt
      have hs := tri_succ j2.val
      omega
    · have hj : j1.val = j2.val := by omega
      have hi : i1.val = i2.val := by rw [hj] at heq; omega
      exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- Recursive decoder of triangular index `t < n * (n + 1) / 2` to `(i, j)` with `i ≤ j < n`. -/
def triDecodeAux : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | k + 1, t =>
      if t < k * (k + 1) / 2 then triDecodeAux k t
      else (t - k * (k + 1) / 2, k)

theorem triDecodeAux_spec : ∀ (n t : Nat), t < n * (n + 1) / 2 →
    (triDecodeAux n t).1 ≤ (triDecodeAux n t).2 ∧
    (triDecodeAux n t).2 < n ∧
    (triDecodeAux n t).2 * ((triDecodeAux n t).2 + 1) / 2 + (triDecodeAux n t).1 = t
  | 0, _, ht => by omega
  | k + 1, t, ht => by
      simp only [triDecodeAux]
      by_cases h : t < k * (k + 1) / 2
      · simp only [h, ↓reduceIte]
        rcases triDecodeAux_spec k t h with ⟨h1, h2, h3⟩
        exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
      · simp only [h, ↓reduceIte]
        have ht' : t < k * (k + 1) / 2 + k + 1 := by
          rw [← tri_succ k]; exact ht
        refine ⟨by omega, Nat.lt_succ_self k, by omega⟩

/-- Decode `t : Fin (n * (n + 1) / 2)` into `(i, j) : Fin n × Fin n` with `i ≤ j`. -/
def triDecode (n : Nat) (t : Fin (n * (n + 1) / 2)) : Fin n × Fin n :=
  let p := triDecodeAux n t.val
  have h := triDecodeAux_spec n t.val t.isLt
  (⟨p.1, Nat.lt_of_le_of_lt h.1 h.2.1⟩, ⟨p.2, h.2.1⟩)

theorem triDecode_le (n : Nat) (t : Fin (n * (n + 1) / 2)) :
    (triDecode n t).1.val ≤ (triDecode n t).2.val :=
  (triDecodeAux_spec n t.val t.isLt).1

theorem triIdx_triDecode (n : Nat) (t : Fin (n * (n + 1) / 2)) :
    triIdx n (triDecode n t).1 (triDecode n t).2 (triDecode_le n t) = t := by
  apply Fin.ext
  exact (triDecodeAux_spec n t.val t.isLt).2.2

theorem triDecode_triIdx (n : Nat) (i j : Fin n) (hle : i.val ≤ j.val) :
    triDecode n (triIdx n i j hle) = (i, j) := by
  have hspec := triDecodeAux_spec n (triIdx n i j hle).val (triIdx n i j hle).isLt
  have h := triIdx_inj (triDecode_le n (triIdx n i j hle)) hle hspec.2.2
  exact Prod.ext h.1 h.2

section CardinalityHelpers

variable {K : Type} [StarField K]

/-- If `Q` is ray-symmetric and all upper-triangular cells `(i ≤ j)` are pairwise distinct rays,
    then `HasCardinality Q (n * (n + 1) / 2)`. -/
theorem hasCardinality_symm_upper {n : Nat} (Q : Fin n → Fin n → Vec K n)
    (hsym : ∀ i j : Fin n, RayEq (Q i j) (Q j i))
    (hdist : ∀ i1 j1 i2 j2 : Fin n, i1.val ≤ j1.val → i2.val ≤ j2.val →
      (i1 ≠ i2 ∨ j1 ≠ j2) → ¬ RayEq (Q i1 j1) (Q i2 j2)) :
    HasCardinality Q (n * (n + 1) / 2) := by
  refine ⟨fun t => Q (triDecode n t).1 (triDecode n t).2, ?_, ?_, ?_⟩
  · intro r s hrs
    have hne : (triDecode n r).1 ≠ (triDecode n s).1 ∨ (triDecode n r).2 ≠ (triDecode n s).2 := by
      apply Classical.byContradiction; intro h
      apply hrs
      have h1 : (triDecode n r).1 = (triDecode n s).1 :=
        Classical.byContradiction fun h1 => h (Or.inl h1)
      have h2 : (triDecode n r).2 = (triDecode n s).2 :=
        Classical.byContradiction fun h2 => h (Or.inr h2)
      rw [← triIdx_triDecode n r, ← triIdx_triDecode n s]
      apply Fin.ext
      simp only [triIdx, h1, h2]
    exact hdist _ _ _ _ (triDecode_le n r) (triDecode_le n s) hne
  · intro i j
    by_cases hle : i.val ≤ j.val
    · refine ⟨triIdx n i j hle, ?_⟩
      dsimp only
      rw [triDecode_triIdx n i j hle]
      exact rayEq_refl (Q i j)
    · have hge : j.val ≤ i.val := by omega
      refine ⟨triIdx n j i hge, ?_⟩
      dsimp only
      rw [triDecode_triIdx n j i hge]
      exact hsym i j
  · intro r
    exact ⟨(triDecode n r).1, (triDecode n r).2, rayEq_refl _⟩

/-- Converse for ANY `MCISQLS(n)`: all upper-triangular cells `(i ≤ j)` are pairwise distinct rays! -/
theorem isMCISQLS_upper_distinct {n : Nat} {Q : Fin n → Fin n → Vec K n} (hQ : IsMCISQLS Q) :
    ∀ i1 j1 i2 j2 : Fin n, i1.val ≤ j1.val → i2.val ≤ j2.val →
      (i1 ≠ i2 ∨ j1 ≠ j2) → ¬ RayEq (Q i1 j1) (Q i2 j2) := by
  rcases hQ.2.2.2 with ⟨reps, hrep_dist, hcover, hhit⟩
  let f : Fin (n * (n + 1) / 2) → Fin (n * (n + 1) / 2) :=
    fun t => Classical.choose (hcover (triDecode n t).1 (triDecode n t).2)
  have hf_spec : ∀ t, RayEq (Q (triDecode n t).1 (triDecode n t).2) (reps (f t)) :=
    fun t => Classical.choose_spec (hcover (triDecode n t).1 (triDecode n t).2)
  have hsurj : ∀ r : Fin (n * (n + 1) / 2), ∃ t, f t = r := by
    intro r
    rcases hhit r with ⟨i, j, hij⟩
    by_cases hle : i.val ≤ j.val
    · let t := triIdx n i j hle
      refine ⟨t, ?_⟩
      have ht := hf_spec t
      rw [triDecode_triIdx n i j hle] at ht
      have hrr : RayEq (reps (f t)) (reps r) := rayEq_trans (rayEq_symm ht) hij
      exact Classical.byContradiction fun hne => hrep_dist _ _ hne hrr
    · have hge : j.val ≤ i.val := by omega
      let t := triIdx n j i hge
      refine ⟨t, ?_⟩
      have ht := hf_spec t
      rw [triDecode_triIdx n j i hge] at ht
      have hij' : RayEq (Q j i) (reps r) := rayEq_trans (hQ.2.1 j i) hij
      have hrr : RayEq (reps (f t)) (reps r) := rayEq_trans (rayEq_symm ht) hij'
      exact Classical.byContradiction fun hne => hrep_dist _ _ hne hrr
  have hinj := fin_surj_inj f hsurj
  intro i1 j1 i2 j2 hle1 hle2 hdiff hray
  let t1 := triIdx n i1 j1 hle1
  let t2 := triIdx n i2 j2 hle2
  have h1 := hf_spec t1
  have h2 := hf_spec t2
  rw [triDecode_triIdx n i1 j1 hle1] at h1
  rw [triDecode_triIdx n i2 j2 hle2] at h2
  have hrr : RayEq (reps (f t1)) (reps (f t2)) := rayEq_trans (rayEq_symm h1) (rayEq_trans hray h2)
  have hfeq : f t1 = f t2 := Classical.byContradiction fun hne => hrep_dist _ _ hne hrr
  have hteq : t1 = t2 := hinj t1 t2 hfeq
  have hp := triIdx_inj hle1 hle2 (congrArg Fin.val hteq)
  rcases hdiff with h | h
  · exact h hp.1
  · exact h hp.2

/-- For ANY `MCQLS(m)`, ALL `m^2` cells are pairwise distinct rays! -/
theorem isMCQLS_all_distinct {m : Nat} (hm : 0 < m) {C : Fin m → Fin m → Vec K m} (hC : IsMCQLS C) :
    ∀ i1 j1 i2 j2 : Fin m, (i1 ≠ i2 ∨ j1 ≠ j2) → ¬ RayEq (C i1 j1) (C i2 j2) := by
  rcases hC.2 with ⟨reps, hrep_dist, hcover, hhit⟩
  let decode : Fin (m * m) → Fin m × Fin m := fun t =>
    (⟨t.val / m, div_lt_of_fin_mul t⟩, ⟨t.val % m, Nat.mod_lt t.val hm⟩)
  let encode : Fin m → Fin m → Fin (m * m) := fun i j => ⟨i.val * m + j.val, pair_lt_mul i j⟩
  have hdec_enc : ∀ i j : Fin m, decode (encode i j) = (i, j) := by
    intro i j
    apply Prod.ext <;> apply Fin.ext
    · dsimp only [decode, encode]
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · dsimp only [decode, encode]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  let f : Fin (m * m) → Fin (m * m) :=
    fun t => Classical.choose (hcover (decode t).1 (decode t).2)
  have hf_spec : ∀ t, RayEq (C (decode t).1 (decode t).2) (reps (f t)) :=
    fun t => Classical.choose_spec (hcover (decode t).1 (decode t).2)
  have hsurj : ∀ r : Fin (m * m), ∃ t, f t = r := by
    intro r
    rcases hhit r with ⟨i, j, hij⟩
    let t := encode i j
    refine ⟨t, ?_⟩
    have ht := hf_spec t
    rw [hdec_enc i j] at ht
    have hrr : RayEq (reps (f t)) (reps r) := rayEq_trans (rayEq_symm ht) hij
    exact Classical.byContradiction fun hne => hrep_dist _ _ hne hrr
  have hinj := fin_surj_inj f hsurj
  intro i1 j1 i2 j2 hdiff hray
  let t1 := encode i1 j1
  let t2 := encode i2 j2
  have h1 := hf_spec t1
  have h2 := hf_spec t2
  rw [hdec_enc i1 j1] at h1
  rw [hdec_enc i2 j2] at h2
  have hrr : RayEq (reps (f t1)) (reps (f t2)) := rayEq_trans (rayEq_symm h1) (rayEq_trans hray h2)
  have hfeq : f t1 = f t2 := Classical.byContradiction fun hne => hrep_dist _ _ hne hrr
  have hteq : t1 = t2 := hinj t1 t2 hfeq
  have hpair : (i1, j1) = (i2, j2) := by
    rw [← hdec_enc i1 j1, ← hdec_enc i2 j2]
    exact congrArg decode hteq
  rcases hdiff with h | h
  · exact h (congrArg Prod.fst hpair)
  · exact h (congrArg Prod.snd hpair)

/-- **COMPLETE UNIVERSAL MULTIPLICATIVE CLOSURE THEOREM FOR `MCISQLS`:**
    For ALL `n ≥ 1, m ≥ 1` (NO parity restriction!), if `A` is an `MCISQLS(n)`, `B` is an
    `MCISQLS(m)`, and `C` is any `MCQLS(m)`, then `blockTensorMCISQLS hm A B C` is literally
    an `IsMCISQLS` of order `n * m` (maximal cardinality `(n * m) * (n * m + 1) / 2`)! -/
theorem blockTensorMCISQLS_isMCISQLS {n m : Nat} (hm : 0 < m)
    {A : Fin n → Fin n → Vec K n} {B C : Fin m → Fin m → Vec K m}
    (hA : IsMCISQLS A) (hB : IsMCISQLS B) (hC : IsMCQLS C) :
    IsMCISQLS (blockTensorMCISQLS hm A B C) := by
  have hcore := blockTensorMCISQLS_core hm hA hB hC
  refine ⟨hcore.1, hcore.2.1, hcore.2.2, ?_⟩
  apply hasCardinality_symm_upper _ hcore.2.1
  intro r1 c1 r2 c2 hle1 hle2 hdiff hray
  simp only [blockTensorMCISQLS] at hray
  let bi1 : Fin n := ⟨r1.val / m, div_lt_of_fin_mul r1⟩
  let bj1 : Fin n := ⟨c1.val / m, div_lt_of_fin_mul c1⟩
  let si1 : Fin m := ⟨r1.val % m, Nat.mod_lt r1.val hm⟩
  let sj1 : Fin m := ⟨c1.val % m, Nat.mod_lt c1.val hm⟩
  let bi2 : Fin n := ⟨r2.val / m, div_lt_of_fin_mul r2⟩
  let bj2 : Fin n := ⟨c2.val / m, div_lt_of_fin_mul c2⟩
  let si2 : Fin m := ⟨r2.val % m, Nat.mod_lt r2.val hm⟩
  let sj2 : Fin m := ⟨c2.val % m, Nat.mod_lt c2.val hm⟩
  have huA : inner (A bi1 bj1) (A bi1 bj1) = 1 := by simpa using hA.1.1 bi1 bj1 bj1
  have huSub : inner (if bi1.val = bj1.val then B si1 sj1 else if bi1.val < bj1.val then C si1 sj1 else C sj1 si1)
                     (if bi1.val = bj1.val then B si1 sj1 else if bi1.val < bj1.val then C si1 sj1 else C sj1 si1) = 1 := by
    split
    · simpa using hB.1.1 si1 sj1 sj1
    · split
      · simpa using hC.1.1 si1 sj1 sj1
      · simpa using hC.1.1 sj1 si1 si1
  have ⟨hrayA, hraySub⟩ := (rayEq_kronVec_iff hm huA huSub).mp hray
  have hble1 : bi1.val ≤ bj1.val := Nat.div_le_div_right hle1
  have hble2 : bi2.val ≤ bj2.val := Nat.div_le_div_right hle2
  have hbi_eq : bi1 = bi2 := Classical.byContradiction fun hne =>
    isMCISQLS_upper_distinct hA bi1 bj1 bi2 bj2 hble1 hble2 (Or.inl hne) hrayA
  have hbj_eq : bj1 = bj2 := Classical.byContradiction fun hne =>
    isMCISQLS_upper_distinct hA bi1 bj1 bi2 bj2 hble1 hble2 (Or.inr hne) hrayA
  have hvbi : r1.val / m = r2.val / m := congrArg Fin.val hbi_eq
  have hvbj : c1.val / m = c2.val / m := congrArg Fin.val hbj_eq
  have hsdiff : si1 ≠ si2 ∨ sj1 ≠ sj2 := by
    apply Classical.byContradiction; intro h
    have hsi : r1.val % m = r2.val % m := congrArg Fin.val (Classical.byContradiction fun h1 => h (Or.inl h1))
    have hsj : c1.val % m = c2.val % m := congrArg Fin.val (Classical.byContradiction fun h2 => h (Or.inr h2))
    have hr : r1 = r2 := by
      apply Fin.ext
      have d1 := Nat.div_add_mod r1.val m; have d2 := Nat.div_add_mod r2.val m
      rw [hvbi, hsi] at d1; omega
    have hc : c1 = c2 := by
      apply Fin.ext
      have d1 := Nat.div_add_mod c1.val m; have d2 := Nat.div_add_mod c2.val m
      rw [hvbj, hsj] at d1; omega
    rcases hdiff with h1 | h2
    · exact h1 hr
    · exact h2 hc
  dsimp only [bi1, bj1, bi2, bj2] at hraySub
  by_cases hdiag : r1.val / m = c1.val / m
  · have hdiag2 : r2.val / m = c2.val / m := by omega
    simp only [hdiag, hdiag2, ↓reduceIte] at hraySub
    have hsle1 : si1.val ≤ sj1.val := by
      have d1 := Nat.div_add_mod r1.val m; have d2 := Nat.div_add_mod c1.val m
      rw [hdiag] at d1; dsimp only [si1, sj1]; omega
    have hsle2 : si2.val ≤ sj2.val := by
      have d1 := Nat.div_add_mod r2.val m; have d2 := Nat.div_add_mod c2.val m
      rw [hdiag2] at d1; dsimp only [si2, sj2]; omega
    exact isMCISQLS_upper_distinct hB si1 sj1 si2 sj2 hsle1 hsle2 hsdiff hraySub
  · have hlt1 : r1.val / m < c1.val / m := by
      have hdiv : r1.val / m ≤ c1.val / m := hble1
      omega
    have hdiag2 : r2.val / m ≠ c2.val / m := by omega
    have hlt2 : r2.val / m < c2.val / m := by omega
    simp only [hdiag, hdiag2, hlt1, hlt2, ↓reduceIte] at hraySub
    exact isMCQLS_all_distinct hm hC si1 sj1 si2 sj2 hsdiff hraySub

end CardinalityHelpers

/-! ### Finite Abelian Group Structure on `Fin n` -/

/-- A finite abelian group structure on `Fin n` with identity `zero`. -/
structure FinAbGroup (n : Nat) where
  add : Fin n → Fin n → Fin n
  neg : Fin n → Fin n
  zero : Fin n
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

namespace FinAbGroup

def sub {n : Nat} (G : FinAbGroup n) (a b : Fin n) : Fin n := G.add a (G.neg b)

theorem add_zero {n : Nat} (G : FinAbGroup n) (a : Fin n) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem neg_add {n : Nat} (G : FinAbGroup n) (a : Fin n) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem sub_self {n : Nat} (G : FinAbGroup n) (a : Fin n) : G.sub a a = G.zero :=
  G.add_neg a

theorem add_left_cancel {n : Nat} (G : FinAbGroup n) {a b c : Fin n} (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add, G.zero_add, G.zero_add] at h1
  exact h1

theorem sub_eq_zero_iff {n : Nat} (G : FinAbGroup n) (a b : Fin n) : G.sub a b = G.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => G.add x b) h
    rw [G.zero_add, FinAbGroup.sub, G.add_assoc, G.neg_add, G.add_zero] at h1
    exact h1
  · intro h; subst h; exact G.sub_self a

theorem sub_ne_zero_iff {n : Nat} (G : FinAbGroup n) (a b : Fin n) : G.sub a b ≠ G.zero ↔ a ≠ b :=
  not_congr (G.sub_eq_zero_iff a b)

theorem neg_sub {n : Nat} (G : FinAbGroup n) (a b : Fin n) : G.neg (G.sub a b) = G.sub b a := by
  apply G.add_left_cancel (a := G.sub a b)
  rw [G.add_neg]
  simp only [FinAbGroup.sub]
  symm
  calc G.add (G.add a (G.neg b)) (G.add b (G.neg a))
      = G.add (G.add a (G.neg a)) (G.add (G.neg b) b) := by
          rw [G.add_assoc, ← G.add_assoc (G.neg b) b (G.neg a), G.add_comm (G.add (G.neg b) b) (G.neg a),
              ← G.add_assoc]
    _ = G.zero := by rw [G.add_neg, G.neg_add, G.zero_add]

theorem sub_sub_eq {n : Nat} (G : FinAbGroup n) (k i j : Fin n) :
    G.sub (G.sub k i) (G.sub j i) = G.sub k j := by
  apply G.add_left_cancel (a := G.sub j i)
  calc G.add (G.sub j i) (G.sub (G.sub k i) (G.sub j i))
      = G.sub k i := by
          simp only [FinAbGroup.sub]
          rw [G.add_comm (G.add j (G.neg i)), G.add_assoc, G.neg_add, G.add_zero]
    _ = G.add (G.sub j i) (G.sub k j) := by
          simp only [FinAbGroup.sub]
          rw [G.add_comm (G.add j (G.neg i)), G.add_assoc, ← G.add_assoc (G.neg j) j (G.neg i),
              G.neg_add, G.zero_add]

theorem add_sub_cancel {n : Nat} (G : FinAbGroup n) (a b : Fin n) :
    G.add (G.sub a b) b = a := by
  rw [FinAbGroup.sub, G.add_assoc, G.neg_add, G.add_zero]

/-- Cyclic group `ℤ_n` on `Fin n`. -/
def cyclic (n : Nat) (hn : 0 < n) : FinAbGroup n where
  add a b := ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
  neg a := ⟨(n - a.val) % n, Nat.mod_lt _ hn⟩
  zero := ⟨0, hn⟩
  add_assoc a b c := by
    apply Fin.ext
    change ((a.val + b.val) % n + c.val) % n = (a.val + (b.val + c.val) % n) % n
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by apply Fin.ext; simp [Nat.add_comm]
  zero_add a := by apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
  add_neg a := by
    apply Fin.ext
    have hlt := a.isLt
    by_cases ha : a.val = 0
    · simp [ha]
    · have h1 : (n - a.val) % n = n - a.val := Nat.mod_eq_of_lt (by omega)
      simp [h1, show a.val + (n - a.val) = n by omega]

/-- Elementary abelian group `ℤ_3 × ℤ_3` on `Fin 9` via `x = 3*q + r`. -/
def z3xz3 : FinAbGroup 9 where
  add a b :=
    let q := (a.val / 3 + b.val / 3) % 3
    let r := (a.val % 3 + b.val % 3) % 3
    ⟨3 * q + r, by omega⟩
  neg a :=
    let q := (3 - a.val / 3) % 3
    let r := (3 - a.val % 3) % 3
    ⟨3 * q + r, by omega⟩
  zero := ⟨0, by decide⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide

end FinAbGroup

/-! ### Zero-Diagonal Abelian-Group-Invariant 3-Tensor Framework -/

section GroupTensor

variable {K : Type} [StarField K]

/-- Zero-diagonal abelian-group-invariant 3-tensor: `L(i, i) = |i⟩`, `L(i, j)_k = M(j - i, k - i)`. -/
def groupTensor {n : Nat} (G : FinAbGroup n) (M : Fin n → Fin n → K) :
    Fin n → Fin n → Vec K n :=
  fun i j k =>
    if i = j then (if k = i then 1 else 0)
    else M (G.sub j i) (G.sub k i)

/-- Reindex a `finSum` over `Fin n` by a bijection `f : Fin n → Fin n` with inverse `g`. -/
theorem finSum_bij {n : Nat} (f g : Fin n → Fin n)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (F : Fin n → K) :
    finSum n (fun x => F (f x)) = finSum n F := by
  have h1 : finSum n (fun x => F (f x)) =
      finSum n (fun x => finSum n (fun y => if y = f x then F y else 0)) := by
    apply finSum_congr; intro x
    rw [finSum_congr (g := fun y => if y = f x then F (f x) else 0)]
    · exact (finSum_single (f x) (F (f x))).symm
    · intro y
      by_cases hy : y = f x
      · subst hy; simp
      · simp [hy]
  rw [h1, finSum_comm]
  apply finSum_congr; intro y
  rw [finSum_congr (g := fun x => if x = g y then F y else 0)]
  · exact finSum_single (g y) (F y)
  · intro x
    have hiff : y = f x ↔ x = g y := by
      constructor
      · intro h; rw [h, hgf]
      · intro h; rw [h, hfg]
    by_cases hx : x = g y
    · have hy : y = f x := hiff.mpr hx
      have hL : (if y = f x then F y else 0) = F y := by rw [hy]; simp
      have hR : (if x = g y then F y else 0) = F y := by rw [hx]; simp
      rw [hL, hR]
    · have hy : y ≠ f x := mt hiff.mp hx
      simp only [hx, hy, ↓reduceIte]

/-- **THEOREM (Zero-Diagonal Abelian-Group-Invariant 3-Tensor Theorem):**
    Every zero-diagonal, involution-symmetric, row-orthonormal matrix `M` on `G \ {0}` with full
    off-diagonal support (`n ≥ 4`) generates a literal `MCISQLS(n)`! -/
theorem groupTensor_isMCISQLS {n : Nat} (hn : 4 ≤ n) (G : FinAbGroup n) (M : Fin n → Fin n → K)
    (hM_zero_c : ∀ a, M a G.zero = 0)
    (hM_diag : ∀ a, M a a = 0)
    (hM_orth : ∀ a1 a2 : Fin n, a1 ≠ G.zero → a2 ≠ G.zero →
      finSum n (fun b => StarRing.star (M a1 b) * M a2 b) = if a1 = a2 then 1 else 0)
    (hM_inv : ∀ a b : Fin n, a ≠ G.zero → M (G.neg a) (G.sub b a) = M a b)
    (hM_nz : ∀ a b : Fin n, a ≠ G.zero → b ≠ G.zero → a ≠ b → M a b ≠ 0) :
    IsMCISQLS (groupTensor G M) := by
  have hsym : ∀ i j : Fin n, groupTensor G M i j = groupTensor G M j i := by
    intro i j; funext k; simp only [groupTensor]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h => hij h.symm
      simp only [hij, hji, ↓reduceIte]
      have hne : G.sub j i ≠ G.zero := (G.sub_ne_zero_iff j i).mpr hji
      have h1 := hM_inv (G.sub j i) (G.sub k i) hne
      rw [G.neg_sub, G.sub_sub_eq] at h1
      exact h1.symm
  have hrow : ∀ i : Fin n, IsONB (groupTensor G M i) := by
    intro i j1 j2
    simp only [inner, groupTensor]
    by_cases h1 : i = j1 <;> by_cases h2 : i = j2
    · subst h1; subst h2
      simp only [↓reduceIte]
      rw [finSum_congr (g := fun k => if k = i then (1 : K) else 0)]
      · exact finSum_single i 1
      · intro k
        by_cases hk : k = i
        · simp [hk, StarRing.star_one, StarRing.one_mul]
        · simp [hk, StarRing.star_zero, zero_mul_k]
    · subst h1
      simp only [h2, ↓reduceIte]
      rw [finSum_congr (g := fun _ => (0 : K))]
      · exact finSum_zero n
      · intro k
        by_cases hk : k = i
        · subst hk; simp only [↓reduceIte, G.sub_self, hM_zero_c, mul_zero_k]
        · simp only [hk, ↓reduceIte, StarRing.star_zero, zero_mul_k]
    · subst h2
      have hne : j1 ≠ i := fun h => h1 h.symm
      simp only [h1, hne, ↓reduceIte]
      rw [finSum_congr (g := fun _ => (0 : K))]
      · exact finSum_zero n
      · intro k
        by_cases hk : k = i
        · subst hk; simp only [↓reduceIte, G.sub_self, hM_zero_c, StarRing.star_zero, zero_mul_k]
        · simp only [hk, ↓reduceIte, mul_zero_k]
    · simp only [h1, h2, ↓reduceIte]
      have hbij := finSum_bij (fun b => G.add b i) (fun k => G.sub k i)
        (fun k => G.add_sub_cancel k i)
        (fun b => by simp only [FinAbGroup.sub]; rw [G.add_assoc, G.add_neg, G.add_zero])
        (fun k => StarRing.star (M (G.sub j1 i) (G.sub k i)) * M (G.sub j2 i) (G.sub k i))
      rw [← hbij]
      have hsimp : finSum n (fun b => StarRing.star (M (G.sub j1 i) (G.sub (G.add b i) i)) *
          M (G.sub j2 i) (G.sub (G.add b i) i)) =
          finSum n (fun b => StarRing.star (M (G.sub j1 i) b) * M (G.sub j2 i) b) := by
        apply finSum_congr; intro b
        have hba : G.sub (G.add b i) i = b := by
          simp only [FinAbGroup.sub]; rw [G.add_assoc, G.add_neg, G.add_zero]
        rw [hba]
      rw [hsimp]
      have hne1 : G.sub j1 i ≠ G.zero := (G.sub_ne_zero_iff j1 i).mpr (fun h => h1 h.symm)
      have hne2 : G.sub j2 i ≠ G.zero := (G.sub_ne_zero_iff j2 i).mpr (fun h => h2 h.symm)
      rw [hM_orth _ _ hne1 hne2]
      have hiff : G.sub j1 i = G.sub j2 i ↔ j1 = j2 := by
        constructor
        · intro heq
          have := congrArg (fun x => G.add x i) heq
          rw [G.add_sub_cancel, G.add_sub_cancel] at this; exact this
        · intro heq; subst heq; rfl
      by_cases hj : j1 = j2
      · subst hj; simp
      · have hje : G.sub j1 i ≠ G.sub j2 i := mt hiff.mp hj
        simp only [hj, hje, ↓reduceIte]
  have hcol : ∀ j : Fin n, IsONB (fun i => groupTensor G M i j) := by
    intro j i1 i2; dsimp only; rw [hsym i1 j, hsym i2 j]; exact hrow j i1 i2
  have hsym_ray : ∀ i j : Fin n, RayEq (groupTensor G M i j) (groupTensor G M j i) :=
    fun i j => by rw [hsym i j]; exact rayEq_refl _
  refine ⟨⟨hrow, hcol⟩, hsym_ray,
    fun i => by
      have : groupTensor G M i i = stdBasis i := by funext k; simp [groupTensor, stdBasis]
      rw [this]; exact rayEq_refl _, ?_⟩
  apply hasCardinality_symm_upper _ hsym_ray
  -- Pairwise distinctness of upper-triangular cells via zero-support sets:
  intro i1 j1 i2 j2 hle1 hle2 hdiff ⟨c, hc, heq⟩
  have hzero_diag : ∀ (i k : Fin n), groupTensor G M i i k = 0 ↔ k ≠ i := by
    intro i k; simp only [groupTensor, ↓reduceIte]
    by_cases hk : k = i
    · simp [hk, StarField.one_ne_zero]
    · simp [hk]
  have hzero_off : ∀ (i j k : Fin n), i ≠ j → (groupTensor G M i j k = 0 ↔ k = i ∨ k = j) := by
    intro i j k hij; simp only [groupTensor, hij, ↓reduceIte]
    constructor
    · intro hz
      apply Classical.byContradiction; intro hneither
      have hki : k ≠ i := fun h => hneither (Or.inl h)
      have hkj : k ≠ j := fun h => hneither (Or.inr h)
      have ha : G.sub j i ≠ G.zero := (G.sub_ne_zero_iff j i).mpr (fun h => hij h.symm)
      have hb : G.sub k i ≠ G.zero := (G.sub_ne_zero_iff k i).mpr hki
      have hab : G.sub j i ≠ G.sub k i := by
        intro h; apply hkj
        have := congrArg (fun x => G.add x i) h
        rw [G.add_sub_cancel, G.add_sub_cancel] at this; exact this.symm
      exact hM_nz _ _ ha hb hab hz
    · intro hor
      rcases hor with rfl | rfl
      · rw [G.sub_self]; exact hM_zero_c _
      · exact hM_diag _
  have hsame_zero : ∀ k : Fin n, groupTensor G M i1 j1 k = 0 ↔ groupTensor G M i2 j2 k = 0 := by
    intro k; rw [heq k, mul_eq_zero_iff]
    constructor
    · intro h; rcases h with h1 | h2; exact absurd h1 hc; exact h2
    · intro h; exact Or.inr h
  have avoid3 : ∀ (x y z : Fin n), ∃ k : Fin n, k ≠ x ∧ k ≠ y ∧ k ≠ z := by
    intro x y z
    let p0 : Fin n := ⟨0, by omega⟩
    let p1 : Fin n := ⟨1, by omega⟩
    let p2 : Fin n := ⟨2, by omega⟩
    let p3 : Fin n := ⟨3, by omega⟩
    by_cases c0 : p0 ≠ x ∧ p0 ≠ y ∧ p0 ≠ z
    · exact ⟨p0, c0⟩
    · by_cases c1 : p1 ≠ x ∧ p1 ≠ y ∧ p1 ≠ z
      · exact ⟨p1, c1⟩
      · by_cases c2 : p2 ≠ x ∧ p2 ≠ y ∧ p2 ≠ z
        · exact ⟨p2, c2⟩
        · refine ⟨p3, ?_⟩
          have v0 : x.val = 0 ∨ y.val = 0 ∨ z.val = 0 := by
            by_cases a : p0 = x; · exact Or.inl (congrArg Fin.val a).symm
            by_cases b : p0 = y; · exact Or.inr (Or.inl (congrArg Fin.val b).symm)
            by_cases d : p0 = z; · exact Or.inr (Or.inr (congrArg Fin.val d).symm)
            exact absurd ⟨a, b, d⟩ c0
          have v1 : x.val = 1 ∨ y.val = 1 ∨ z.val = 1 := by
            by_cases a : p1 = x; · exact Or.inl (congrArg Fin.val a).symm
            by_cases b : p1 = y; · exact Or.inr (Or.inl (congrArg Fin.val b).symm)
            by_cases d : p1 = z; · exact Or.inr (Or.inr (congrArg Fin.val d).symm)
            exact absurd ⟨a, b, d⟩ c1
          have v2 : x.val = 2 ∨ y.val = 2 ∨ z.val = 2 := by
            by_cases a : p2 = x; · exact Or.inl (congrArg Fin.val a).symm
            by_cases b : p2 = y; · exact Or.inr (Or.inl (congrArg Fin.val b).symm)
            by_cases d : p2 = z; · exact Or.inr (Or.inr (congrArg Fin.val d).symm)
            exact absurd ⟨a, b, d⟩ c2
          refine ⟨?_, ?_, ?_⟩ <;> intro heq <;>
            (have hv : _ = 3 := (congrArg Fin.val heq).symm; omega)
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2
  · subst h1; subst h2
    have hne : i1 ≠ i2 := by rcases hdiff with h | h <;> exact h
    have h1nz : groupTensor G M i1 i1 i1 ≠ 0 := fun hz => absurd ((hzero_diag i1 i1).mp hz) (fun h => h rfl)
    have h2z : groupTensor G M i2 i2 i1 = 0 := (hzero_diag i2 i1).mpr hne
    exact h1nz ((hsame_zero i1).mpr h2z)
  · subst h1
    rcases avoid3 i1 i2 j2 with ⟨k, hk1, hk2, hk3⟩
    have hz1 : groupTensor G M i1 i1 k = 0 := (hzero_diag i1 k).mpr hk1
    have hnz2 : groupTensor G M i2 j2 k ≠ 0 := fun hz => by
      rcases (hzero_off i2 j2 k h2).mp hz with h | h; exact hk2 h; exact hk3 h
    exact hnz2 ((hsame_zero k).mp hz1)
  · subst h2
    rcases avoid3 i2 i1 j1 with ⟨k, hk2, hk1, hk3⟩
    have hz2 : groupTensor G M i2 i2 k = 0 := (hzero_diag i2 k).mpr hk2
    have hnz1 : groupTensor G M i1 j1 k ≠ 0 := fun hz => by
      rcases (hzero_off i1 j1 k h1).mp hz with h | h; exact hk1 h; exact hk3 h
    exact hnz1 ((hsame_zero k).mpr hz2)
  · have hi1 : i1 = i2 ∨ i1 = j2 :=
      (hzero_off i2 j2 i1 h2).mp ((hsame_zero i1).mp ((hzero_off i1 j1 i1 h1).mpr (Or.inl rfl)))
    have hj1 : j1 = i2 ∨ j1 = j2 :=
      (hzero_off i2 j2 j1 h2).mp ((hsame_zero j1).mp ((hzero_off i1 j1 j1 h1).mpr (Or.inr rfl)))
    have hlt1 : i1.val < j1.val := Nat.lt_of_le_of_ne hle1 (fun h => h1 (Fin.ext h))
    have hlt2 : i2.val < j2.val := Nat.lt_of_le_of_ne hle2 (fun h => h2 (Fin.ext h))
    rcases hi1 with rfl | rfl <;> rcases hj1 with heq | heq
    · omega
    · subst heq; rcases hdiff with h | h <;> exact h rfl
    · subst heq; omega
    · omega

end GroupTensor

/-! ### Exact Integer-Coefficient Ring Evaluators for 6-Kernel Fast Verification -/

/-! Exact integer-ring homomorphic lemmas for `ofNatK` and `ofIntK`. -/
section IntEvalLemmas

variable {K : Type} [StarRing K]

theorem ofNatK_add (a b : Nat) : ofNatK (K := K) (a + b) = ofNatK a + ofNatK b := by
  induction b with
  | zero => simp only [Nat.add_zero, ofNatK, add_zero_k]
  | succ k ih =>
    change ofNatK (a + k) + 1 = ofNatK a + (ofNatK k + 1)
    rw [ih, StarRing.add_assoc]

theorem ofNatK_mul (a b : Nat) : ofNatK (K := K) (a * b) = ofNatK a * ofNatK b := by
  induction b with
  | zero => simp only [Nat.mul_zero, ofNatK, mul_zero_k]
  | succ k ih =>
    simp only [Nat.mul_succ, ofNatK_add, ofNatK]
    rw [ih, StarRing.left_distrib, mul_one_k]

theorem ofIntK_neg (x : Int) : ofIntK (K := K) (-x) = -(ofIntK x) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero_k.symm
    | succ k => rfl
  | negSucc k =>
    change ofNatK (k + 1) = -(-(ofNatK (k + 1)))
    exact (neg_neg_k _).symm

theorem ofIntK_add (x y : Int) : ofIntK (K := K) (x + y) = ofIntK x + ofIntK y := by
  have sub_nat : ∀ a b : Nat, ofIntK (K := K) ((a : Int) - (b : Int)) = ofNatK a + -(ofNatK b) := by
    intro a b
    by_cases h : b ≤ a
    · have h1 : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
      rw [h1]
      change ofNatK (a - b) = ofNatK a + -(ofNatK b)
      apply add_left_cancel_k (a := ofNatK b)
      rw [StarRing.add_comm (ofNatK b) (ofNatK a + -(ofNatK b)), StarRing.add_assoc, neg_add_k, add_zero_k,
          ← ofNatK_add, show b + (a - b) = a by omega]
    · have hlt : a < b := by omega
      have h1 : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by omega
      rw [h1]
      change -(ofNatK (b - a - 1 + 1)) = ofNatK a + -(ofNatK b)
      have hba : b - a - 1 + 1 = b - a := by omega
      rw [hba]
      apply add_left_cancel_k (a := ofNatK b)
      rw [StarRing.add_comm (ofNatK b) (ofNatK a + -(ofNatK b)), StarRing.add_assoc, neg_add_k, add_zero_k]
      have hsum : ofNatK (K := K) b = ofNatK a + ofNatK (b - a) := by
        rw [← ofNatK_add, show a + (b - a) = b by omega]
      rw [hsum, StarRing.add_assoc, StarRing.add_neg, add_zero_k]
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact ofNatK_add a b
    | negSucc b =>
      have h : Int.ofNat a + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := by grind
      rw [h]; exact sub_nat a (b + 1)
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : Int.negSucc a + Int.ofNat b = (b : Int) - ((a + 1 : Nat) : Int) := by grind
      rw [h, sub_nat b (a + 1), StarRing.add_comm]; rfl
    | negSucc b =>
      have h : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by grind
      rw [h]
      change -(ofNatK (a + b + 1 + 1)) = -(ofNatK (a + 1)) + -(ofNatK (b + 1))
      rw [show a + b + 1 + 1 = (a + 1) + (b + 1) by omega, ofNatK_add, neg_add_distrib_k]

theorem ofIntK_mul (x y : Int) : ofIntK (K := K) (x * y) = ofIntK x * ofIntK y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact ofNatK_mul a b
    | negSucc b =>
      have h : Int.ofNat a * Int.negSucc b = -(((a * (b + 1) : Nat) : Int)) := by grind
      rw [h, ofIntK_neg]
      change -(ofNatK (a * (b + 1))) = ofNatK a * -(ofNatK (b + 1))
      rw [ofNatK_mul, mul_neg_k]
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : Int.negSucc a * Int.ofNat b = -((((a + 1) * b : Nat) : Int)) := by grind
      rw [h, ofIntK_neg]
      change -(ofNatK ((a + 1) * b)) = -(ofNatK (a + 1)) * ofNatK b
      rw [ofNatK_mul, neg_mul_k]
    | negSucc b =>
      have h : Int.negSucc a * Int.negSucc b = (((a + 1) * (b + 1) : Nat) : Int) := by grind
      rw [h]
      change ofNatK ((a + 1) * (b + 1)) = -(ofNatK (a + 1)) * -(ofNatK (b + 1))
      rw [ofNatK_mul, neg_mul_k, mul_neg_k, neg_neg_k]

end IntEvalLemmas

/-! ### Crystal 1: `MCISQLS(7)` Infinite 1-Parameter Continuous Real Family & Pure Rational Point -/

section Crystal7

variable {K : Type} [StarField K]

/-- 7-symbol alphabet for `M7(a, b, c)`: `0, ±a, ±b, ±c` (zero `Int` reduction overhead). -/
inductive M7Sym where
  | z | pa | na | pb | nb | pc | nc
deriving DecidableEq

/-- Entry table for the 1-parameter continuous real `MCISQLS(7)` matrix `M7(a, b, c)`. -/
def m7Code : Fin 7 → Fin 7 → M7Sym
  | ⟨1, _⟩, ⟨2, _⟩ => .pa | ⟨1, _⟩, ⟨3, _⟩ => .nb | ⟨1, _⟩, ⟨4, _⟩ => .na | ⟨1, _⟩, ⟨5, _⟩ => .pc | ⟨1, _⟩, ⟨6, _⟩ => .pa
  | ⟨2, _⟩, ⟨1, _⟩ => .pa | ⟨2, _⟩, ⟨3, _⟩ => .nc | ⟨2, _⟩, ⟨4, _⟩ => .na | ⟨2, _⟩, ⟨5, _⟩ => .na | ⟨2, _⟩, ⟨6, _⟩ => .pb
  | ⟨3, _⟩, ⟨1, _⟩ => .nb | ⟨3, _⟩, ⟨2, _⟩ => .pc | ⟨3, _⟩, ⟨4, _⟩ => .pa | ⟨3, _⟩, ⟨5, _⟩ => .na | ⟨3, _⟩, ⟨6, _⟩ => .pa
  | ⟨4, _⟩, ⟨1, _⟩ => .pa | ⟨4, _⟩, ⟨2, _⟩ => .na | ⟨4, _⟩, ⟨3, _⟩ => .pa | ⟨4, _⟩, ⟨5, _⟩ => .nb | ⟨4, _⟩, ⟨6, _⟩ => .pc
  | ⟨5, _⟩, ⟨1, _⟩ => .nc | ⟨5, _⟩, ⟨2, _⟩ => .na | ⟨5, _⟩, ⟨3, _⟩ => .na | ⟨5, _⟩, ⟨4, _⟩ => .pb | ⟨5, _⟩, ⟨6, _⟩ => .pa
  | ⟨6, _⟩, ⟨1, _⟩ => .pa | ⟨6, _⟩, ⟨2, _⟩ => .nb | ⟨6, _⟩, ⟨3, _⟩ => .na | ⟨6, _⟩, ⟨4, _⟩ => .pc | ⟨6, _⟩, ⟨5, _⟩ => .pa
  | _, _ => .z

def evalM7Code (a b c : K) : M7Sym → K
  | .z  => 0
  | .pa => a
  | .na => -a
  | .pb => b
  | .nb => -b
  | .pc => c
  | .nc => -c

/-- The 1-parameter `6 × 6` zero-diagonal generator matrix `M7(a, b, c)` on `ℤ_7`. -/
def matM7 (a b c : K) : Fin 7 → Fin 7 → K :=
  fun i j => evalM7Code a b c (m7Code i j)

/-- Exact quadratic-polynomial tuple `(c_aa, c_bb, c_cc, c_ab, c_ac, c_bc)` for evaluating
    row inner products of `M7(a, b, c)` cleanly via integer arithmetic. -/
structure QuadABC where
  aa : Int
  bb : Int
  cc : Int
  ab : Int
  ac : Int
  bc : Int
deriving DecidableEq

def qZero : QuadABC := ⟨0, 0, 0, 0, 0, 0⟩
def qAdd (x y : QuadABC) : QuadABC :=
  ⟨x.aa + y.aa, x.bb + y.bb, x.cc + y.cc, x.ab + y.ab, x.ac + y.ac, x.bc + y.bc⟩

def qFinSum : (n : Nat) → (Fin n → QuadABC) → QuadABC
  | 0, _ => qZero
  | n + 1, f => qAdd (qFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

def qProdCode : M7Sym → M7Sym → QuadABC
  | .pa, .pa | .na, .na => ⟨1, 0, 0, 0, 0, 0⟩
  | .pa, .na | .na, .pa => ⟨-1, 0, 0, 0, 0, 0⟩
  | .pb, .pb | .nb, .nb => ⟨0, 1, 0, 0, 0, 0⟩
  | .pb, .nb | .nb, .pb => ⟨0, -1, 0, 0, 0, 0⟩
  | .pc, .pc | .nc, .nc => ⟨0, 0, 1, 0, 0, 0⟩
  | .pc, .nc | .nc, .pc => ⟨0, 0, -1, 0, 0, 0⟩
  | .pa, .pb | .pb, .pa | .na, .nb | .nb, .na => ⟨0, 0, 0, 1, 0, 0⟩
  | .pa, .nb | .nb, .pa | .na, .pb | .pb, .na => ⟨0, 0, 0, -1, 0, 0⟩
  | .pa, .pc | .pc, .pa | .na, .nc | .nc, .na => ⟨0, 0, 0, 0, 1, 0⟩
  | .pa, .nc | .nc, .pa | .na, .pc | .pc, .na => ⟨0, 0, 0, 0, -1, 0⟩
  | .pb, .pc | .pc, .pb | .nb, .nc | .nc, .nb => ⟨0, 0, 0, 0, 0, 1⟩
  | .pb, .nc | .nc, .pb | .nb, .pc | .pc, .nb => ⟨0, 0, 0, 0, 0, -1⟩
  | _, _ => qZero

def evalQ (a b c : K) (q : QuadABC) : K :=
  ofIntK q.aa * (a * a) + ofIntK q.bb * (b * b) + ofIntK q.cc * (c * c) +
  ofIntK q.ab * (a * b) + ofIntK q.ac * (a * c) + ofIntK q.bc * (b * c)

theorem evalQ_zero (a b c : K) : evalQ a b c qZero = 0 := by
  simp only [evalQ, qZero, ofIntK, ofNatK, zero_mul_k, StarRing.zero_add]

theorem evalQ_add (a b c : K) (x y : QuadABC) :
    evalQ a b c (qAdd x y) = evalQ a b c x + evalQ a b c y := by
  simp only [evalQ, qAdd, ofIntK_add, right_distrib_k]
  have ac6 : ∀ p1 p2 p3 p4 p5 p6 r1 r2 r3 r4 r5 r6 : K,
      (((((p1 + r1) + (p2 + r2)) + (p3 + r3)) + (p4 + r4)) + (p5 + r5)) + (p6 + r6) =
      (((((p1 + p2) + p3) + p4) + p5) + p6) + (((((r1 + r2) + r3) + r4) + r5) + r6) := by
    intro p1 p2 p3 p4 p5 p6 r1 r2 r3 r4 r5 r6
    calc (((((p1 + r1) + (p2 + r2)) + (p3 + r3)) + (p4 + r4)) + (p5 + r5)) + (p6 + r6)
        = ((((p1 + p2) + (r1 + r2)) + (p3 + r3)) + (p4 + r4)) + (p5 + r5) + (p6 + r6) := by rw [add_four_swap p1 r1 p2 r2]
      _ = (((((p1 + p2) + p3) + ((r1 + r2) + r3)) + (p4 + r4)) + (p5 + r5)) + (p6 + r6) := by rw [add_four_swap (p1+p2) (r1+r2) p3 r3]
      _ = (((((p1 + p2) + p3) + p4) + (((r1 + r2) + r3) + r4)) + (p5 + r5)) + (p6 + r6) := by rw [add_four_swap ((p1+p2)+p3) ((r1+r2)+r3) p4 r4]
      _ = ((((((p1 + p2) + p3) + p4) + p5) + ((((r1 + r2) + r3) + r4) + r5))) + (p6 + r6) := by rw [add_four_swap (((p1+p2)+p3)+p4) (((r1+r2)+r3)+r4) p5 r5]
      _ = (((((p1 + p2) + p3) + p4) + p5) + p6) + (((((r1 + r2) + r3) + r4) + r5) + r6) := add_four_swap _ _ p6 r6
  exact ac6 _ _ _ _ _ _ _ _ _ _ _ _

theorem evalQ_finSum (a b c : K) : ∀ (n : Nat) (f : Fin n → QuadABC),
    evalQ a b c (qFinSum n f) = finSum n (fun i => evalQ a b c (f i))
  | 0, _ => evalQ_zero a b c
  | n + 1, f => by
      simp only [qFinSum, finSum, evalQ_add]
      rw [evalQ_finSum a b c n]

theorem evalM7_prod_eq_evalQ (a b c : K) (ha : StarRing.star a = a) (hb : StarRing.star b = b)
    (hc : StarRing.star c = c) (s1 s2 : M7Sym) :
    StarRing.star (evalM7Code a b c s1) * evalM7Code a b c s2 = evalQ a b c (qProdCode s1 s2) := by
  have z0 : ofIntK (K := K) 0 = 0 := rfl
  have z1 : ofIntK (K := K) 1 = 1 := StarRing.zero_add 1
  have zm1 : ofIntK (K := K) (-1) = -(1 : K) := by
    change -(0 + 1 : K) = -1; rw [StarRing.zero_add]
  cases s1 <;> cases s2 <;>
    (simp only [evalM7Code, qProdCode, evalQ, qZero, z0, z1, zm1,
       star_neg_k, ha, hb, hc, StarRing.star_zero,
       zero_mul_k, mul_zero_k, StarRing.zero_add, add_zero_k,
       StarRing.one_mul, neg_mul_k, mul_neg_k, neg_neg_k, neg_zero_k]
     try rw [StarRing.mul_comm])

def m7InnerQuad (a1 a2 : Fin 7) : QuadABC :=
  qFinSum 7 (fun j => qProdCode (m7Code a1 j) (m7Code a2 j))

theorem m7_inner_eq_evalQ (a b c : K) (ha : StarRing.star a = a) (hb : StarRing.star b = b)
    (hc : StarRing.star c = c) (a1 a2 : Fin 7) :
    finSum 7 (fun j => StarRing.star (matM7 a b c a1 j) * matM7 a b c a2 j) =
      evalQ a b c (m7InnerQuad a1 a2) := by
  rw [m7InnerQuad, evalQ_finSum]
  apply finSum_congr; intro j
  exact evalM7_prod_eq_evalQ a b c ha hb hc (m7Code a1 j) (m7Code a2 j)

theorem m7_inner_quad_class :
    ∀ a1 a2 : Fin 7, a1.val ≠ 0 → a2.val ≠ 0 →
      if a1 = a2 then m7InnerQuad a1 a2 = ⟨3, 1, 1, 0, 0, 0⟩
      else m7InnerQuad a1 a2 = qZero ∨
           m7InnerQuad a1 a2 = ⟨-1, 0, 0, -1, 1, -1⟩ ∨
           m7InnerQuad a1 a2 = ⟨1, 0, 0, 1, -1, 1⟩ := by decide

/-- **CRYSTAL 1 (INFINITE 1-PARAMETER CONTINUOUS REAL FAMILY FOR `MCISQLS(7)`):**
    For EVERY star-field `K` and EVERY real triple `(a, b, c) ∈ K³` on the algebraic curve
    `3a² + b² + c² = 1`, `(a - b)c = a(a + b)` with `a, b, c ≠ 0`, `groupTensor (cyclic 7) (matM7 a b c)`
    is a literal `MCISQLS(7)` of maximal cardinality `28`! (Breaks the `n ≡ 2 mod 4` barrier at `n = 7 ≡ 3 mod 4`!) -/
theorem mcisqls_7_family (a b c : K)
    (ha_real : StarRing.star a = a) (hb_real : StarRing.star b = b) (hc_real : StarRing.star c = c)
    (ha_ne : a ≠ 0) (hb_ne : b ≠ 0) (hc_ne : c ≠ 0)
    (hnorm : ofNatK 3 * (a * a) + b * b + c * c = 1)
    (horth : (a - b) * c = a * (a + b)) :
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 7 (by decide)) (matM7 a b c)) := by
  apply groupTensor_isMCISQLS (by decide)
  · intro i
    have h0 : m7Code i (FinAbGroup.cyclic 7 (by decide)).zero = .z := by revert i; decide
    simp only [matM7, h0]; rfl
  · intro i
    have h0 : m7Code i i = .z := by revert i; decide
    simp only [matM7, h0]; rfl
  · intro a1 a2 h1 h2
    rw [m7_inner_eq_evalQ a b c ha_real hb_real hc_real a1 a2]
    have hv1 : a1.val ≠ 0 := fun h => h1 (Fin.ext h)
    have hv2 : a2.val ≠ 0 := fun h => h2 (Fin.ext h)
    have hcls := m7_inner_quad_class a1 a2 hv1 hv2
    have hrel : -(a * a) + -(a * b) + a * c + -(b * c) = 0 := by
      have hsub : (a - b) * c - a * (a + b) = 0 := by rw [horth, sub_self_k]
      rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib_k, neg_mul_k, StarRing.left_distrib,
          neg_add_distrib_k] at hsub
      calc -(a * a) + -(a * b) + a * c + -(b * c)
          = (a * c + -(b * c)) + (-(a * a) + -(a * b)) := by
              rw [StarRing.add_assoc, StarRing.add_comm (-(a * a) + -(a * b))]
        _ = 0 := hsub
    have z0 : ofIntK (K := K) 0 = 0 := rfl
    have z1 : ofIntK (K := K) 1 = 1 := StarRing.zero_add 1
    have zm1 : ofIntK (K := K) (-1) = -(1 : K) := by
      change -(0 + 1 : K) = -1; rw [StarRing.zero_add]
    have z3 : ofIntK (K := K) 3 = ofNatK 3 := rfl
    by_cases heq : a1 = a2
    · simp only [heq, ↓reduceIte] at hcls ⊢
      rw [hcls]
      simp only [evalQ, z0, z1, z3, zero_mul_k, StarRing.one_mul, add_zero_k]
      exact hnorm
    · simp only [heq, ↓reduceIte] at hcls ⊢
      rcases hcls with hq | hq | hq
      · rw [hq]; exact evalQ_zero a b c
      · rw [hq]
        simp only [evalQ, z0, z1, zm1, zero_mul_k, StarRing.one_mul, neg_mul_k, add_zero_k]
        exact hrel
      · rw [hq]
        simp only [evalQ, z0, z1, zm1, zero_mul_k, StarRing.one_mul, neg_mul_k, add_zero_k]
        have hneg : -(-(a * a) + -(a * b) + a * c + -(b * c)) = 0 := by rw [hrel, neg_zero_k]
        simp only [neg_add_distrib_k, neg_neg_k] at hneg
        exact hneg
  · intro i j hi
    have hvi : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hcode : m7Code ((FinAbGroup.cyclic 7 (by decide)).neg i)
        ((FinAbGroup.cyclic 7 (by decide)).sub j i) = m7Code i j := by
      revert i j hvi; decide
    simp only [matM7, hcode]
  · intro i j hi hj hij
    have hvi : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hvj : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hnz_code : m7Code i j ≠ .z := by revert i j hvi hvj hij; decide
    simp only [matM7]
    cases h : m7Code i j with
    | z  => exact absurd h hnz_code
    | pa => exact ha_ne
    | na => intro hz; dsimp only [evalM7Code] at hz; exact ha_ne (by rw [← neg_neg_k a, hz, neg_zero_k])
    | pb => exact hb_ne
    | nb => intro hz; dsimp only [evalM7Code] at hz; exact hb_ne (by rw [← neg_neg_k b, hz, neg_zero_k])
    | pc => exact hc_ne
    | nc => intro hz; dsimp only [evalM7Code] at hz; exact hc_ne (by rw [← neg_neg_k c, hz, neg_zero_k])

/-- **CRYSTAL 1 SPECIALIZATION (PURE RATIONAL `MCISQLS(7)` OVER ANY `StarField` WITH `7 ≠ 0`):**
    At `(a, b, c) = (2/7, 1/7, 6/7)`, `3*2² + 1² + 6² = 12 + 1 + 36 = 49 = 7²` and `(2 - 1)*6 = 2*(2 + 1) = 6`! -/
theorem mcisqls_7_rational (h7 : ofNatK (K := K) 7 ≠ 0)
    (h2 : ofNatK (K := K) 2 ≠ 0) (h6 : ofNatK (K := K) 6 ≠ 0) :
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 7 (by decide))
      (matM7 (ofNatK (K := K) 2 * StarField.inv (ofNatK 7))
             (1 * StarField.inv (ofNatK 7))
             (ofNatK (K := K) 6 * StarField.inv (ofNatK 7)))) := by
  have hinv7 : StarField.inv (ofNatK (K := K) 7) ≠ 0 := inv_ne_zero_k h7
  have hstar7 : StarRing.star (StarField.inv (ofNatK (K := K) 7)) = StarField.inv (ofNatK 7) := by
    rw [StarField.star_inv, star_ofNatK]
  apply mcisqls_7_family
  · rw [StarRing.star_mul, star_ofNatK, hstar7]
  · rw [StarRing.star_mul, StarRing.star_one, hstar7]
  · rw [StarRing.star_mul, star_ofNatK, hstar7]
  · exact mul_ne_zero_k h2 hinv7
  · exact mul_ne_zero_k StarField.one_ne_zero hinv7
  · exact mul_ne_zero_k h6 hinv7
  · have h49 : ofNatK (K := K) 49 = ofNatK 7 * ofNatK 7 := ofNatK_mul 7 7
    have h12 : ofNatK (K := K) 3 * (ofNatK 2 * ofNatK 2) = ofNatK 12 := by
      rw [← ofNatK_mul, ← ofNatK_mul]
    have h36 : ofNatK (K := K) 6 * ofNatK 6 = ofNatK 36 := (ofNatK_mul 6 6).symm
    have hsum : ofNatK (K := K) 12 + 1 + ofNatK 36 = ofNatK 49 := by
      have h1 : (1 : K) = ofNatK 1 := (StarRing.zero_add 1).symm
      rw [h1, ← ofNatK_add, ← ofNatK_add]
    let inv7 := StarField.inv (ofNatK (K := K) 7)
    have s1 : (ofNatK (K := K) 2 * inv7) * (ofNatK 2 * inv7) = (ofNatK 2 * ofNatK 2) * (inv7 * inv7) :=
      mul_four_swap _ _ _ _
    have s2 : (1 * inv7) * (1 * inv7) = 1 * (inv7 * inv7) := by
      rw [StarRing.one_mul, StarRing.one_mul]
    have s3 : (ofNatK (K := K) 6 * inv7) * (ofNatK 6 * inv7) = (ofNatK 6 * ofNatK 6) * (inv7 * inv7) :=
      mul_four_swap _ _ _ _
    change ofNatK 3 * ((ofNatK 2 * inv7) * (ofNatK 2 * inv7)) + (1 * inv7) * (1 * inv7) +
           (ofNatK 6 * inv7) * (ofNatK 6 * inv7) = 1
    rw [s1, ← StarRing.mul_assoc, h12, s2, s3, h36, ← right_distrib_k, ← right_distrib_k, hsum, h49,
        mul_four_swap, StarField.mul_inv _ h7, StarRing.one_mul]
  · let inv7 := StarField.inv (ofNatK (K := K) 7)
    change (ofNatK 2 * inv7 + -(1 * inv7)) * (ofNatK 6 * inv7) =
           (ofNatK 2 * inv7) * (ofNatK 2 * inv7 + 1 * inv7)
    have h2sub1 : ofNatK (K := K) 2 + -(1 : K) = 1 := by
      change (0 + 1 + 1) + -1 = 1
      rw [StarRing.zero_add, StarRing.add_assoc, StarRing.add_neg, add_zero_k]
    have h2add1 : ofNatK (K := K) 2 + (1 : K) = ofNatK 3 := rfl
    have h2mul3 : ofNatK (K := K) 2 * ofNatK 3 = ofNatK 6 := (ofNatK_mul 2 3).symm
    rw [← neg_mul_k, ← right_distrib_k, h2sub1, ← right_distrib_k, h2add1, StarRing.one_mul,
        mul_four_swap (ofNatK 2) inv7 (ofNatK 3) inv7, h2mul3,
        StarRing.mul_comm inv7 (ofNatK 6 * inv7), StarRing.mul_assoc]

/-- Concrete instantiation of `MCISQLS(7)` over `ℚ = RatK` (ZERO hypotheses, 100% concrete)! -/
theorem mcisqls_7_ratK :
    IsMCISQLS (K := RatK) (groupTensor (FinAbGroup.cyclic 7 (by decide))
      (matM7 (ofNatK (K := RatK) 2 * StarField.inv (ofNatK 7))
             (1 * StarField.inv (ofNatK 7))
             (ofNatK (K := RatK) 6 * StarField.inv (ofNatK 7)))) :=
  mcisqls_7_rational (RatK.ofNatK_ne_zero (by decide))
    (RatK.ofNatK_ne_zero (by decide)) (RatK.ofNatK_ne_zero (by decide))

/-- **CRYSTAL 1 GENUS-0 RATIONAL PARAMETERIZATION (DISCOVERED VIA ESHKOL AD & QGTL):**
    The algebraic curve `3a² + b² + c² = 1, (a - b)c = a(a + b)` has genus 0 and exact
    rational parameterization `(a, b, c) = (t(t - 1), t - 1, t(t + 1)) / (2t² - t + 1)`
    over ANY `StarField K` for every real `t ∈ K` with `t, t - 1, t + 1, 2t² - t + 1 ≠ 0`! -/
theorem mcisqls_7_genus0_curve (t : K)
    (ht_real : StarRing.star t = t)
    (ht0 : t ≠ 0) (ht1 : t - 1 ≠ 0) (htp1 : t + 1 ≠ 0)
    (hden : ofNatK 2 * (t * t) - t + 1 ≠ 0) :
    let invD := StarField.inv (ofNatK 2 * (t * t) - t + 1)
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 7 (by decide))
      (matM7 (t * (t - 1) * invD) ((t - 1) * invD) (t * (t + 1) * invD))) := by
  intro invD
  let D : K := ofNatK 2 * (t * t) - t + 1
  have hD_star : StarRing.star D = D := by
    simp only [D, sub_eq_add_neg, StarRing.star_add, star_neg_k, StarRing.star_mul,
               star_ofNatK, StarRing.star_one, ht_real]
  have hinvD_star : StarRing.star invD = invD := by
    change StarRing.star (StarField.inv D) = StarField.inv D
    rw [StarField.star_inv, hD_star]
  have hinvD_ne : invD ≠ 0 := inv_ne_zero_k hden
  apply mcisqls_7_family
  · simp only [sub_eq_add_neg, StarRing.star_mul, StarRing.star_add, star_neg_k, StarRing.star_one, ht_real, hinvD_star]
  · simp only [sub_eq_add_neg, StarRing.star_mul, StarRing.star_add, star_neg_k, StarRing.star_one, ht_real, hinvD_star]
  · simp only [StarRing.star_mul, StarRing.star_add, StarRing.star_one, ht_real, hinvD_star]
  · exact mul_ne_zero_k (mul_ne_zero_k ht0 ht1) hinvD_ne
  · exact mul_ne_zero_k ht1 hinvD_ne
  · exact mul_ne_zero_k (mul_ne_zero_k ht0 htp1) hinvD_ne
  · let u : K := t - 1
    let v : K := t * t
    let r : K := v + 1
    let s : K := t + t
    have h2x : ∀ x : K, ofNatK 2 * x = x + x := fun x => by
      change (0 + 1 + 1) * x = x + x; rw [StarRing.zero_add, right_distrib_k, StarRing.one_mul]
    have h3x : ∀ x : K, ofNatK 3 * x = x + x + x := fun x => by
      change (0 + 1 + 1 + 1) * x = x + x + x
      rw [StarRing.zero_add, right_distrib_k, right_distrib_k, StarRing.one_mul]
    have h4x : ∀ x : K, ofNatK 4 * x = (x + x) + (x + x) := fun x => by
      change (0 + 1 + 1 + 1 + 1) * x = (x + x) + (x + x)
      rw [StarRing.zero_add, right_distrib_k, right_distrib_k, right_distrib_k, StarRing.one_mul,
          StarRing.add_assoc (x + x) x x]
    have hDu : D = ofNatK 2 * v + -u := by
      simp only [D, u, v, sub_eq_add_neg, neg_add_distrib_k, neg_neg_k, StarRing.add_assoc]
    have hu2 : u * u = r + -s := by
      simp only [u, r, s, v, sub_eq_add_neg]
      rw [right_distrib_k, StarRing.left_distrib, StarRing.left_distrib,
          mul_neg_k, neg_mul_k, mul_neg_k, neg_mul_k, neg_neg_k, mul_one_k, StarRing.one_mul,
          StarRing.one_mul, neg_add_distrib_k, StarRing.add_assoc,
          ← StarRing.add_assoc (-t) (-t) 1, StarRing.add_comm (-t + -t) 1, ← StarRing.add_assoc]
    have hp2 : (t + 1) * (t + 1) = r + s := by
      simp only [r, s, v]
      rw [right_distrib_k, StarRing.left_distrib, StarRing.left_distrib,
          mul_one_k, StarRing.one_mul, StarRing.one_mul, StarRing.add_assoc,
          ← StarRing.add_assoc t t 1, StarRing.add_comm (t + t) 1, ← StarRing.add_assoc]
    have h31 : ofNatK 3 * (u * u) + (t + 1) * (t + 1) = ofNatK 4 * (v + -u) := by
      rw [hu2, hp2, h3x, h4x]
      have hvu : v + -u = r + -t := by
        simp only [u, r, sub_eq_add_neg, neg_add_distrib_k, neg_neg_k]
        rw [StarRing.add_assoc, StarRing.add_comm (-t) 1, ← StarRing.add_assoc]
      rw [hvu]
      have hpair1 : (r + -s) + (r + s) = r + r := by
        rw [add_four_swap, neg_add_k, add_zero_k]
      have hpair2 : (r + -s) + (r + -s) = (r + r) + -(s + s) := by
        rw [add_four_swap, ← neg_add_distrib_k]
      have h4r : ((r + -t) + (r + -t)) + ((r + -t) + (r + -t)) = ((r + r) + (r + r)) + -(s + s) := by
        rw [add_four_swap r (-t) r (-t), add_four_swap (r + r) (-t + -t) (r + r) (-t + -t),
            ← neg_add_distrib_k t t, ← neg_add_distrib_k (t + t) (t + t)]
      rw [StarRing.add_assoc ((r + -s) + (r + -s)), hpair1, hpair2,
          StarRing.add_comm ((r + r) + -(s + s)) (r + r), ← StarRing.add_assoc (r + r),
          StarRing.add_comm (r + r + (r + r)) (-(s + s)),
          StarRing.add_comm (-(s + s)) ((r + r) + (r + r)), h4r]
    have hnum : ofNatK 3 * ((t * u) * (t * u)) + u * u + (t * (t + 1)) * (t * (t + 1)) = D * D := by
      have ht1 : (t * u) * (t * u) = v * (u * u) := mul_four_swap t u t u
      have ht2 : (t * (t + 1)) * (t * (t + 1)) = v * ((t + 1) * (t + 1)) := mul_four_swap t (t + 1) t (t + 1)
      have h2v : (ofNatK 2 * v) * (ofNatK 2 * v) = ofNatK 4 * (v * v) := by
        rw [mul_four_swap (ofNatK 2) v (ofNatK 2) v, ← ofNatK_mul]
      have h4vu : -((ofNatK 2 * v) * u) + -(u * (ofNatK 2 * v)) = -(ofNatK 4 * (v * u)) := by
        rw [StarRing.mul_comm u (ofNatK 2 * v), ← neg_add_distrib_k,
            StarRing.mul_assoc (ofNatK 2) v u, ← h2x (ofNatK 2 * (v * u)),
            ← StarRing.mul_assoc (ofNatK 2) (ofNatK 2), ← ofNatK_mul]
      have hD2 : D * D = v * (ofNatK 4 * (v + -u)) + u * u := by
        rw [hDu, right_distrib_k, StarRing.left_distrib, StarRing.left_distrib,
            mul_neg_k, neg_mul_k, mul_neg_k, neg_mul_k, neg_neg_k, h2v,
            StarRing.add_assoc (ofNatK 4 * (v * v)),
            ← StarRing.add_assoc (-((ofNatK 2 * v) * u)) (-(u * (ofNatK 2 * v))) (u * u),
            h4vu, ← StarRing.add_assoc (ofNatK 4 * (v * v)),
            StarRing.left_distrib (ofNatK 4) v (-u), mul_neg_k,
            StarRing.left_distrib v (ofNatK 4 * v) (-(ofNatK 4 * u)), mul_neg_k,
            ← StarRing.mul_assoc v (ofNatK 4) v, StarRing.mul_comm v (ofNatK 4), StarRing.mul_assoc (ofNatK 4),
            ← StarRing.mul_assoc v (ofNatK 4) u, StarRing.mul_comm v (ofNatK 4), StarRing.mul_assoc (ofNatK 4)]
      rw [ht1, ht2, ← StarRing.mul_assoc (ofNatK 3) v (u * u), StarRing.mul_comm (ofNatK 3) v,
          StarRing.mul_assoc v (ofNatK 3) (u * u),
          StarRing.add_comm (v * (ofNatK 3 * (u * u))) (u * u),
          StarRing.add_assoc (u * u), ← StarRing.left_distrib v, h31,
          StarRing.add_comm (u * u), hD2]
    have s1 : (t * u * invD) * (t * u * invD) = ((t * u) * (t * u)) * (invD * invD) := mul_four_swap _ _ _ _
    have s2 : (u * invD) * (u * invD) = (u * u) * (invD * invD) := mul_four_swap _ _ _ _
    have s3 : (t * (t + 1) * invD) * (t * (t + 1) * invD) = ((t * (t + 1)) * (t * (t + 1))) * (invD * invD) := mul_four_swap _ _ _ _
    change ofNatK 3 * ((t * u * invD) * (t * u * invD)) + (u * invD) * (u * invD) +
           (t * (t + 1) * invD) * (t * (t + 1) * invD) = 1
    rw [s1, ← StarRing.mul_assoc, s2, s3, ← right_distrib_k, ← right_distrib_k, hnum,
        mul_four_swap D D invD invD, StarField.mul_inv D hden, StarRing.one_mul]
  · -- Prove `(a - b) * c = a * (a + b)`!
    let u : K := t - 1
    have hsub : t * u * invD - u * invD = (u * u) * invD := by
      rw [sub_eq_add_neg, ← neg_mul_k, ← right_distrib_k]
      have h1 : t * u + -u = u * u := by
        simp only [u, sub_eq_add_neg]
        rw [right_distrib_k, neg_mul_k, StarRing.one_mul]
      rw [h1]
    have hadd : t * u * invD + u * invD = ((t + 1) * u) * invD := by
      rw [← right_distrib_k (t * u) u invD, right_distrib_k t 1 u, StarRing.one_mul]
    change (t * u * invD - u * invD) * (t * (t + 1) * invD) =
           (t * u * invD) * (t * u * invD + u * invD)
    rw [hsub, hadd, mul_four_swap (u * u) invD (t * (t + 1)) invD,
        mul_four_swap (t * u) invD ((t + 1) * u) invD]
    congr 1
    calc (u * u) * (t * (t + 1))
        = (t * u) * ((t + 1) * u) := by
            rw [mul_four_swap t u (t + 1) u, StarRing.mul_comm (t * (t + 1)) (u * u)]

end Crystal7

/-! ### Crystal 2: `MCISQLS(8)` Exact Complex Crystal in `(1/6)ℤ[i, √5, √6]` (`n ≡ 0 mod 4`!) -/

section Crystal8

/-- Exact integer 8-basis ring `ℤ[i, √5, √6]` for 6-kernel verified evaluation of `M8`:
    basis `(1, i, √5, i√5, √6, i√6, √30, i√30)` so closure under `*` is exact! -/
structure Ring8 where
  c1   : Int
  ci   : Int
  c5   : Int
  ci5  : Int
  c6   : Int
  ci6  : Int
  c30  : Int
  ci30 : Int
deriving DecidableEq

def r8Zero : Ring8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def r8Add (x y : Ring8) : Ring8 :=
  ⟨x.c1 + y.c1, x.ci + y.ci, x.c5 + y.c5, x.ci5 + y.ci5,
   x.c6 + y.c6, x.ci6 + y.ci6, x.c30 + y.c30, x.ci30 + y.ci30⟩
def r8Star (x : Ring8) : Ring8 :=
  ⟨x.c1, -x.ci, x.c5, -x.ci5, x.c6, -x.ci6, x.c30, -x.ci30⟩

/-- Exact multiplication in `ℤ[i, √5, √6]` (`i²=-1, √5²=5, √6²=6, √5·√6=√30`). -/
def r8Mul (x y : Ring8) : Ring8 :=
  { c1   := x.c1*y.c1 - x.ci*y.ci + 5*(x.c5*y.c5 - x.ci5*y.ci5) + 6*(x.c6*y.c6 - x.ci6*y.ci6) + 30*(x.c30*y.c30 - x.ci30*y.ci30)
    ci   := x.c1*y.ci + x.ci*y.c1 + 5*(x.c5*y.ci5 + x.ci5*y.c5) + 6*(x.c6*y.ci6 + x.ci6*y.c6) + 30*(x.c30*y.ci30 + x.ci30*y.c30)
    c5   := x.c1*y.c5 - x.ci*y.ci5 + x.c5*y.c1 - x.ci5*y.ci + 6*(x.c6*y.c30 - x.ci6*y.ci30 + x.c30*y.c6 - x.ci30*y.ci6)
    ci5  := x.c1*y.ci5 + x.ci*y.c5 + x.c5*y.ci + x.ci5*y.c1 + 6*(x.c6*y.ci30 + x.ci6*y.c30 + x.c30*y.ci6 + x.ci30*y.c6)
    c6   := x.c1*y.c6 - x.ci*y.ci6 + x.c6*y.c1 - x.ci6*y.ci + 5*(x.c5*y.c30 - x.ci5*y.ci30 + x.c30*y.c5 - x.ci30*y.ci5)
    ci6  := x.c1*y.ci6 + x.ci*y.c6 + x.c6*y.ci + x.ci6*y.c1 + 5*(x.c5*y.ci30 + x.ci5*y.c30 + x.c30*y.ci5 + x.ci30*y.c5)
    c30  := x.c1*y.c30 - x.ci*y.ci30 + x.c30*y.c1 - x.ci30*y.ci + x.c5*y.c6 - x.ci5*y.ci6 + x.c6*y.c5 - x.ci6*y.ci5
    ci30 := x.c1*y.ci30 + x.ci*y.c30 + x.c30*y.ci + x.ci30*y.c1 + x.c5*y.ci6 + x.ci5*y.c6 + x.c6*y.ci5 + x.ci6*y.c5 }

def r8Const (n : Int) : Ring8 := ⟨n, 0, 0, 0, 0, 0, 0, 0⟩
def r8I : Ring8 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def r8NegI : Ring8 := ⟨0, -1, 0, 0, 0, 0, 0, 0⟩
def r8M1pI5 : Ring8 := ⟨-1, 0, 0, 1, 0, 0, 0, 0⟩
def r8P1pI5 : Ring8 := ⟨1, 0, 0, 1, 0, 0, 0, 0⟩
def r8M5pI : Ring8 := ⟨0, 1, -1, 0, 0, 0, 0, 0⟩
def r8P5mI : Ring8 := ⟨0, -1, 1, 0, 0, 0, 0, 0⟩
def r8S6 : Ring8 := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
def r8NegS6 : Ring8 := ⟨0, 0, 0, 0, -1, 0, 0, 0⟩
def r8NegIS6 : Ring8 := ⟨0, 0, 0, 0, 0, -1, 0, 0⟩

/-- Exact `8 × 8` table of `6 * M8` in `ℤ[i, √5, √6]` (zero border & zero diagonal). -/
def m8Table : Fin 8 → Fin 8 → Ring8
  | ⟨1, _⟩, ⟨2, _⟩ => r8NegI   | ⟨1, _⟩, ⟨3, _⟩ => r8M1pI5 | ⟨1, _⟩, ⟨4, _⟩ => r8M5pI
  | ⟨1, _⟩, ⟨5, _⟩ => r8P1pI5  | ⟨1, _⟩, ⟨6, _⟩ => r8NegI  | ⟨1, _⟩, ⟨7, _⟩ => r8Const 4
  | ⟨2, _⟩, ⟨1, _⟩ => r8Const 1| ⟨2, _⟩, ⟨3, _⟩ => r8Const 4| ⟨2, _⟩, ⟨4, _⟩ => r8M5pI
  | ⟨2, _⟩, ⟨5, _⟩ => r8Const 1| ⟨2, _⟩, ⟨6, _⟩ => r8P5mI  | ⟨2, _⟩, ⟨7, _⟩ => r8M1pI5
  | ⟨3, _⟩, ⟨1, _⟩ => r8M1pI5  | ⟨3, _⟩, ⟨2, _⟩ => r8I     | ⟨3, _⟩, ⟨4, _⟩ => r8P5mI
  | ⟨3, _⟩, ⟨5, _⟩ => r8Const 4| ⟨3, _⟩, ⟨6, _⟩ => r8I     | ⟨3, _⟩, ⟨7, _⟩ => r8P1pI5
  | ⟨4, _⟩, ⟨1, _⟩ => r8S6     | ⟨4, _⟩, ⟨2, _⟩ => r8NegIS6| ⟨4, _⟩, ⟨3, _⟩ => r8NegS6
  | ⟨4, _⟩, ⟨5, _⟩ => r8S6     | ⟨4, _⟩, ⟨6, _⟩ => r8NegIS6| ⟨4, _⟩, ⟨7, _⟩ => r8NegS6
  | ⟨5, _⟩, ⟨1, _⟩ => r8P5mI   | ⟨5, _⟩, ⟨2, _⟩ => r8Const 4| ⟨5, _⟩, ⟨3, _⟩ => r8I
  | ⟨5, _⟩, ⟨4, _⟩ => r8P1pI5  | ⟨5, _⟩, ⟨6, _⟩ => r8M1pI5 | ⟨5, _⟩, ⟨7, _⟩ => r8I
  | ⟨6, _⟩, ⟨1, _⟩ => r8Const 4| ⟨6, _⟩, ⟨2, _⟩ => r8M5pI  | ⟨6, _⟩, ⟨3, _⟩ => r8Const 1
  | ⟨6, _⟩, ⟨4, _⟩ => r8P5mI   | ⟨6, _⟩, ⟨5, _⟩ => r8M1pI5 | ⟨6, _⟩, ⟨7, _⟩ => r8Const 1
  | ⟨7, _⟩, ⟨1, _⟩ => r8NegI   | ⟨7, _⟩, ⟨2, _⟩ => r8M1pI5 | ⟨7, _⟩, ⟨3, _⟩ => r8M5pI
  | ⟨7, _⟩, ⟨4, _⟩ => r8P1pI5  | ⟨7, _⟩, ⟨5, _⟩ => r8NegI  | ⟨7, _⟩, ⟨6, _⟩ => r8Const 4
  | _, _ => r8Zero

def r8FinSum : (n : Nat) → (Fin n → Ring8) → Ring8
  | 0, _ => r8Zero
  | n + 1, f => r8Add (r8FinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

def m8Inner (a1 a2 : Fin 8) : Ring8 :=
  r8FinSum 8 (fun b => r8Mul (r8Star (m8Table a1 b)) (m8Table a2 b))

theorem m8_orth_int : ∀ a1 a2 : Fin 8, a1.val ≠ 0 → a2.val ≠ 0 →
    m8Inner a1 a2 = if a1 = a2 then r8Const 36 else r8Zero := by decide

theorem m8_inv_int : ∀ a b : Fin 8, a.val ≠ 0 →
    m8Table ((FinAbGroup.cyclic 8 (by decide)).neg a)
            ((FinAbGroup.cyclic 8 (by decide)).sub b a) = m8Table a b := by decide

theorem m8_norm_pos_int : ∀ a b : Fin 8, a.val ≠ 0 → b.val ≠ 0 → a ≠ b →
    let n := r8Mul (r8Star (m8Table a b)) (m8Table a b)
    n = r8Const 1 ∨ n = r8Const 6 ∨ n = r8Const 16 := by decide

/-- Homomorphic evaluation of `Ring8` into any `StarField K` containing `I, s5, s6`. -/
def evalR8 {K : Type} [StarRing K] (I s5 s6 : K) (x : Ring8) : K :=
  (ofIntK x.c1 + ofIntK x.ci * I) +
  (ofIntK x.c5 + ofIntK x.ci5 * I) * s5 +
  ((ofIntK x.c6 + ofIntK x.ci6 * I) + (ofIntK x.c30 + ofIntK x.ci30 * I) * s5) * s6

section EvalR8Proofs

variable {K : Type} [StarRing K]

theorem evalR8_zero (I s5 s6 : K) : evalR8 I s5 s6 r8Zero = 0 := by
  simp only [evalR8, r8Zero, ofIntK, ofNatK, zero_mul_k, StarRing.zero_add]

theorem evalR8_const (I s5 s6 : K) (n : Int) : evalR8 I s5 s6 (r8Const n) = ofIntK n := by
  simp only [evalR8, r8Const, ofIntK, ofNatK, zero_mul_k, add_zero_k]

theorem evalR8_add (I s5 s6 : K) (x y : Ring8) :
    evalR8 I s5 s6 (r8Add x y) = evalR8 I s5 s6 x + evalR8 I s5 s6 y := by
  have gpair : ∀ a1 a2 b1 b2 : K, (a1 + b1) + (a2 + b2) * I = (a1 + a2 * I) + (b1 + b2 * I) := by
    intro a1 a2 b1 b2; rw [right_distrib_k, add_four_swap]
  have gs : ∀ (u p1 p2 q1 q2 : K), (p1 + q1) + (p2 + q2) * u = (p1 + p2 * u) + (q1 + q2 * u) := by
    intro u p1 p2 q1 q2; rw [right_distrib_k, add_four_swap]
  let xA := ofIntK (K := K) x.c1 + ofIntK x.ci * I
  let xB := ofIntK (K := K) x.c5 + ofIntK x.ci5 * I
  let xC := ofIntK (K := K) x.c6 + ofIntK x.ci6 * I
  let xD := ofIntK (K := K) x.c30 + ofIntK x.ci30 * I
  let yA := ofIntK (K := K) y.c1 + ofIntK y.ci * I
  let yB := ofIntK (K := K) y.c5 + ofIntK y.ci5 * I
  let yC := ofIntK (K := K) y.c6 + ofIntK y.ci6 * I
  let yD := ofIntK (K := K) y.c30 + ofIntK y.ci30 * I
  simp only [evalR8, r8Add, ofIntK_add]
  rw [gpair (ofIntK x.c1) (ofIntK x.ci) (ofIntK y.c1) (ofIntK y.ci),
      gpair (ofIntK x.c5) (ofIntK x.ci5) (ofIntK y.c5) (ofIntK y.ci5),
      gpair (ofIntK x.c6) (ofIntK x.ci6) (ofIntK y.c6) (ofIntK y.ci6),
      gpair (ofIntK x.c30) (ofIntK x.ci30) (ofIntK y.c30) (ofIntK y.ci30)]
  change ((xA + yA) + (xB + yB) * s5) + ((xC + yC) + (xD + yD) * s5) * s6 =
         ((xA + xB * s5) + (xC + xD * s5) * s6) + ((yA + yB * s5) + (yC + yD * s5) * s6)
  rw [gs s5 xA xB yA yB, gs s5 xC xD yC yD, gs s6 (xA + xB * s5) (xC + xD * s5) (yA + yB * s5) (yC + yD * s5)]

theorem evalR8_finSum (I s5 s6 : K) : ∀ (n : Nat) (f : Fin n → Ring8),
    evalR8 I s5 s6 (r8FinSum n f) = finSum n (fun i => evalR8 I s5 s6 (f i))
  | 0, _ => evalR8_zero I s5 s6
  | n + 1, f => by
      simp only [r8FinSum, finSum, evalR8_add]
      rw [evalR8_finSum I s5 s6 n]

theorem evalR8_star (I s5 s6 : K)
    (hI_star : StarRing.star I = -I) (hs5_star : StarRing.star s5 = s5)
    (hs6_star : StarRing.star s6 = s6) (x : Ring8) :
    evalR8 I s5 s6 (r8Star x) = StarRing.star (evalR8 I s5 s6 x) := by
  simp only [evalR8, r8Star, ofIntK_neg, StarRing.star_add, StarRing.star_mul,
    star_ofIntK, hI_star, hs5_star, hs6_star, neg_mul_k, mul_neg_k]

/-- Generic multiplication in `A[√d]`: `(x0 + x1*u)*(y0 + y1*u) = (x0*y0 + d*x1*y1) + (x0*y1 + x1*y0)*u`. -/
theorem mul_sqrt_ext {u d : K} (hu : u * u = d) (x0 x1 y0 y1 : K) :
    (x0 + x1 * u) * (y0 + y1 * u) = (x0 * y0 + d * (x1 * y1)) + (x0 * y1 + x1 * y0) * u := by
  calc (x0 + x1 * u) * (y0 + y1 * u)
      = (x0 * y0 + x1 * y0 * u) + (x0 * y1 * u + d * (x1 * y1)) := by
          rw [StarRing.left_distrib, right_distrib_k, right_distrib_k]
          congr 1
          · congr 1
            rw [StarRing.mul_assoc, StarRing.mul_comm u y0, ← StarRing.mul_assoc]
          · congr 1
            · rw [← StarRing.mul_assoc]
            · rw [mul_four_swap, hu, StarRing.mul_comm (x1 * y1) d]
    _ = (x0 * y0 + d * (x1 * y1)) + (x1 * y0 * u + x0 * y1 * u) := by
          rw [StarRing.add_comm (x0 * y1 * u) (d * (x1 * y1)), add_four_swap]
    _ = (x0 * y0 + d * (x1 * y1)) + (x0 * y1 + x1 * y0) * u := by
          rw [StarRing.add_comm (x1 * y0 * u) (x0 * y1 * u), ← right_distrib_k]

theorem mul_gauss_exact (I : K) (hI2 : I * I = -(1 : K)) (a b c d : K) :
    (a + b * I) * (c + d * I) = (a * c + -(b * d)) + (a * d + b * c) * I := by
  rw [mul_sqrt_ext hI2, neg_mul_k, StarRing.one_mul]

/-- `evalR8` is a ring homomorphism! -/
theorem evalR8_mul (I s5 s6 : K) (hI2 : I * I = -(1 : K))
    (hs5 : s5 * s5 = ofNatK 5) (hs6 : s6 * s6 = ofNatK 6) (x y : Ring8) :
    evalR8 I s5 s6 (r8Mul x y) = evalR8 I s5 s6 x * evalR8 I s5 s6 y := by
  let xA := ofIntK (K := K) x.c1 + ofIntK x.ci * I
  let xB := ofIntK (K := K) x.c5 + ofIntK x.ci5 * I
  let xC := ofIntK (K := K) x.c6 + ofIntK x.ci6 * I
  let xD := ofIntK (K := K) x.c30 + ofIntK x.ci30 * I
  let yA := ofIntK (K := K) y.c1 + ofIntK y.ci * I
  let yB := ofIntK (K := K) y.c5 + ofIntK y.ci5 * I
  let yC := ofIntK (K := K) y.c6 + ofIntK y.ci6 * I
  let yD := ofIntK (K := K) y.c30 + ofIntK y.ci30 * I
  change evalR8 I s5 s6 (r8Mul x y) = ((xA + xB * s5) + (xC + xD * s5) * s6) * ((yA + yB * s5) + (yC + yD * s5) * s6)
  rw [mul_sqrt_ext hs6, mul_sqrt_ext hs5, mul_sqrt_ext hs5, mul_sqrt_ext hs5, mul_sqrt_ext hs5]
  have h5 : ofIntK (K := K) 5 = ofNatK 5 := rfl
  have h6 : ofIntK (K := K) 6 = ofNatK 6 := rfl
  have hsub : ∀ p q : Int, ofIntK (K := K) (p - q) = ofIntK p + -(ofIntK q) := by
    intro p q; rw [Int.sub_eq_add_neg, ofIntK_add, ofIntK_neg]
  have gmul : ∀ a b c d : Int,
      (ofIntK (K := K) a + ofIntK b * I) * (ofIntK c + ofIntK d * I) =
      ofIntK (a * c - b * d) + ofIntK (a * d + b * c) * I := by
    intro a b c d
    rw [mul_gauss_exact I hI2, hsub, ofIntK_add, ofIntK_mul, ofIntK_mul, ofIntK_mul, ofIntK_mul]
  have gadd : ∀ a b c d : Int,
      (ofIntK (K := K) a + ofIntK b * I) + (ofIntK c + ofIntK d * I) =
      ofIntK (a + c) + ofIntK (b + d) * I := by
    intro a b c d
    rw [add_four_swap, ← right_distrib_k, ← ofIntK_add, ← ofIntK_add]
  have gscale : ∀ (m : Int) (a b : Int),
      ofIntK (K := K) m * (ofIntK a + ofIntK b * I) = ofIntK (m * a) + ofIntK (m * b) * I := by
    intro m a b
    rw [StarRing.left_distrib, ← StarRing.mul_assoc, ← ofIntK_mul, ← ofIntK_mul]
  have s5mul : ∀ (p0 p1 q0 q1 : K), (p0 + p1 * s5) + (q0 + q1 * s5) = (p0 + q0) + (p1 + q1) * s5 := by
    intro p0 p1 q0 q1; rw [add_four_swap, ← right_distrib_k]
  have s5scale : ∀ (k p0 p1 : K), k * (p0 + p1 * s5) = k * p0 + (k * p1) * s5 := by
    intro k p0 p1; rw [StarRing.left_distrib, ← StarRing.mul_assoc]
  rw [s5scale, s5mul, s5mul]
  simp only [xA, xB, xC, xD, yA, yB, yC, yD, gmul, ← h5, ← h6,
             gscale, gadd]
  simp only [evalR8, r8Mul]
  congr 1
  · congr 1
    · congr 1
      · congr 1; grind
      · congr 1; grind
    · congr 1
      · congr 1
        · congr 1; grind
        · congr 1; grind
  · congr 1
    · congr 1
      · congr 1
        · congr 1; grind
        · congr 1; grind
      · congr 1
        · congr 1
          · congr 1; grind
          · congr 1; grind

end EvalR8Proofs

/-- The exact `8 × 8` generator matrix `M8` over any `StarField K` with `I, s5, s6, 6 ≠ 0`. -/
def matM8 {K : Type} [StarField K] (I s5 s6 : K) : Fin 8 → Fin 8 → K :=
  fun a b => StarField.inv (ofNatK 6) * evalR8 I s5 s6 (m8Table a b)

/-- **CRYSTAL 2 (FIRST-EVER `MCISQLS(n)` FOR `n ≡ 0 mod 4` — ORDER `n = 8` ON `ℤ_8`):**
    Over ANY star-field `K` containing `I` (`I² = -1, star I = -I`), `s5` (`s5² = 5, star s5 = s5`),
    `s6` (`s6² = 6, star s6 = s6`) with `6 ≠ 0`, `groupTensor (cyclic 8) (matM8 I s5 s6)` is a
    literal `MCISQLS(8)` of maximal cardinality `36`! -/
theorem mcisqls_8_complex {K : Type} [StarField K] (I s5 s6 : K)
    (hI2 : I * I = -(1 : K)) (hI_star : StarRing.star I = -I)
    (hs5 : s5 * s5 = ofNatK 5) (hs5_star : StarRing.star s5 = s5)
    (hs6 : s6 * s6 = ofNatK 6) (hs6_star : StarRing.star s6 = s6)
    (h6 : ofNatK (K := K) 6 ≠ 0) :
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 8 (by decide)) (matM8 I s5 s6)) := by
  have h2_ne : ofNatK (K := K) 2 ≠ 0 := by
    intro h2; apply h6
    have h6eq : ofNatK (K := K) 6 = ofNatK 2 * ofNatK 3 := ofNatK_mul 2 3
    rw [h6eq, h2, zero_mul_k]
  have h16_ne : ofNatK (K := K) 16 ≠ 0 := by
    have h4eq : ofNatK (K := K) 4 = ofNatK 2 * ofNatK 2 := ofNatK_mul 2 2
    have h16eq : ofNatK (K := K) 16 = ofNatK 4 * ofNatK 4 := ofNatK_mul 4 4
    rw [h16eq, h4eq]
    exact mul_ne_zero_k (mul_ne_zero_k h2_ne h2_ne) (mul_ne_zero_k h2_ne h2_ne)
  have h36 : ofNatK (K := K) 36 = ofNatK 6 * ofNatK 6 := ofNatK_mul 6 6
  have hinv6 : StarField.inv (ofNatK (K := K) 6) ≠ 0 := inv_ne_zero_k h6
  have hstar6 : StarRing.star (StarField.inv (ofNatK (K := K) 6)) = StarField.inv (ofNatK 6) := by
    rw [StarField.star_inv, star_ofNatK]
  apply groupTensor_isMCISQLS (by decide)
  · intro a
    have h : m8Table a (FinAbGroup.cyclic 8 (by decide)).zero = r8Zero := by revert a; decide
    simp only [matM8, h, evalR8_zero, mul_zero_k]
  · intro a
    have h : m8Table a a = r8Zero := by revert a; decide
    simp only [matM8, h, evalR8_zero, mul_zero_k]
  · intro a1 a2 h1 h2
    have hv1 : a1.val ≠ 0 := fun h => h1 (Fin.ext h)
    have hv2 : a2.val ≠ 0 := fun h => h2 (Fin.ext h)
    have hsum_eval : finSum 8 (fun b => StarRing.star (evalR8 I s5 s6 (m8Table a1 b)) *
        evalR8 I s5 s6 (m8Table a2 b)) = evalR8 I s5 s6 (m8Inner a1 a2) := by
      rw [m8Inner, evalR8_finSum]
      apply finSum_congr; intro b
      rw [evalR8_mul I s5 s6 hI2 hs5 hs6, evalR8_star I s5 s6 hI_star hs5_star hs6_star]
    calc finSum 8 (fun b => StarRing.star (matM8 I s5 s6 a1 b) * matM8 I s5 s6 a2 b)
        = (StarField.inv (ofNatK 6) * StarField.inv (ofNatK 6)) *
          finSum 8 (fun b => StarRing.star (evalR8 I s5 s6 (m8Table a1 b)) * evalR8 I s5 s6 (m8Table a2 b)) := by
            rw [← finSum_mul_left]
            apply finSum_congr; intro b
            simp only [matM8]
            rw [StarRing.star_mul, hstar6, mul_four_swap]
      _ = (StarField.inv (ofNatK 6) * StarField.inv (ofNatK 6)) * evalR8 I s5 s6 (m8Inner a1 a2) := by
            rw [hsum_eval]
      _ = if a1 = a2 then 1 else 0 := by
            rw [m8_orth_int a1 a2 hv1 hv2]
            by_cases heq : a1 = a2
            · simp only [heq, ↓reduceIte, evalR8_const]
              change (StarField.inv (ofNatK 6) * StarField.inv (ofNatK 6)) * ofNatK 36 = 1
              rw [h36, mul_four_swap, inv_mul_k h6, StarRing.one_mul]
            · simp only [heq, ↓reduceIte, evalR8_zero, mul_zero_k]
  · intro a b ha
    have hva : a.val ≠ 0 := fun h => ha (Fin.ext h)
    simp only [matM8, m8_inv_int a b hva]
  · intro a b ha hb hab
    have hva : a.val ≠ 0 := fun h => ha (Fin.ext h)
    have hvb : b.val ≠ 0 := fun h => hb (Fin.ext h)
    apply mul_ne_zero_k hinv6
    intro hz
    have hprod_zero : evalR8 I s5 s6 (r8Mul (r8Star (m8Table a b)) (m8Table a b)) = 0 := by
      rw [evalR8_mul I s5 s6 hI2 hs5 hs6, evalR8_star I s5 s6 hI_star hs5_star hs6_star, hz, mul_zero_k]
    rcases m8_norm_pos_int a b hva hvb hab with h1 | h6' | h16
    · rw [h1, evalR8_const] at hprod_zero
      have : ofIntK (K := K) 1 = 1 := StarRing.zero_add 1
      rw [this] at hprod_zero; exact StarField.one_ne_zero hprod_zero
    · rw [h6', evalR8_const] at hprod_zero
      exact h6 hprod_zero
    · rw [h16, evalR8_const] at hprod_zero
      exact h16_ne hprod_zero

end Crystal8

/-! ### Crystal 3: `MCISQLS(9)` Exact Real Golden-Ratio Crystal in `(1/6)ℤ[√5]` (`n ≡ 1 mod 4`!) -/

section Crystal9

/-- Exact real quadratic ring `ℤ[√5]`. -/
structure Ring5 where
  c1 : Int
  c5 : Int
deriving DecidableEq

def r5Zero : Ring5 := ⟨0, 0⟩
def r5Add (x y : Ring5) : Ring5 := ⟨x.c1 + y.c1, x.c5 + y.c5⟩
def r5Mul (x y : Ring5) : Ring5 := ⟨x.c1 * y.c1 + 5 * (x.c5 * y.c5), x.c1 * y.c5 + x.c5 * y.c1⟩
def r5A  : Ring5 := ⟨2, 0⟩
def r5nA : Ring5 := ⟨-2, 0⟩
def r5B  : Ring5 := ⟨1, 1⟩
def r5nB : Ring5 := ⟨-1, -1⟩
def r5C  : Ring5 := ⟨-1, 1⟩
def r5nC : Ring5 := ⟨1, -1⟩

/-- Exact `9 × 9` table of `6 * M9` on `ℤ_3 × ℤ_3` in `ℤ[√5]`. -/
def m9Table : Fin 9 → Fin 9 → Ring5
  | ⟨1, _⟩, ⟨2, _⟩ => r5A  | ⟨1, _⟩, ⟨3, _⟩ => r5nB | ⟨1, _⟩, ⟨4, _⟩ => r5nA | ⟨1, _⟩, ⟨5, _⟩ => r5C  | ⟨1, _⟩, ⟨6, _⟩ => r5nA | ⟨1, _⟩, ⟨7, _⟩ => r5nB | ⟨1, _⟩, ⟨8, _⟩ => r5C
  | ⟨2, _⟩, ⟨1, _⟩ => r5A  | ⟨2, _⟩, ⟨3, _⟩ => r5nA | ⟨2, _⟩, ⟨4, _⟩ => r5C  | ⟨2, _⟩, ⟨5, _⟩ => r5nB | ⟨2, _⟩, ⟨6, _⟩ => r5nB | ⟨2, _⟩, ⟨7, _⟩ => r5C  | ⟨2, _⟩, ⟨8, _⟩ => r5nA
  | ⟨3, _⟩, ⟨1, _⟩ => r5A  | ⟨3, _⟩, ⟨2, _⟩ => r5nC | ⟨3, _⟩, ⟨4, _⟩ => r5nC | ⟨3, _⟩, ⟨5, _⟩ => r5A  | ⟨3, _⟩, ⟨6, _⟩ => r5nA | ⟨3, _⟩, ⟨7, _⟩ => r5B  | ⟨3, _⟩, ⟨8, _⟩ => r5B
  | ⟨4, _⟩, ⟨1, _⟩ => r5B  | ⟨4, _⟩, ⟨2, _⟩ => r5A  | ⟨4, _⟩, ⟨3, _⟩ => r5B  | ⟨4, _⟩, ⟨5, _⟩ => r5A  | ⟨4, _⟩, ⟨6, _⟩ => r5nC | ⟨4, _⟩, ⟨7, _⟩ => r5nC | ⟨4, _⟩, ⟨8, _⟩ => r5nA
  | ⟨5, _⟩, ⟨1, _⟩ => r5B  | ⟨5, _⟩, ⟨2, _⟩ => r5nC | ⟨5, _⟩, ⟨3, _⟩ => r5nC | ⟨5, _⟩, ⟨4, _⟩ => r5B  | ⟨5, _⟩, ⟨6, _⟩ => r5A  | ⟨5, _⟩, ⟨7, _⟩ => r5nA | ⟨5, _⟩, ⟨8, _⟩ => r5A
  | ⟨6, _⟩, ⟨1, _⟩ => r5nC | ⟨6, _⟩, ⟨2, _⟩ => r5A  | ⟨6, _⟩, ⟨3, _⟩ => r5nA | ⟨6, _⟩, ⟨4, _⟩ => r5B  | ⟨6, _⟩, ⟨5, _⟩ => r5B  | ⟨6, _⟩, ⟨7, _⟩ => r5A  | ⟨6, _⟩, ⟨8, _⟩ => r5nC
  | ⟨7, _⟩, ⟨1, _⟩ => r5nC | ⟨7, _⟩, ⟨2, _⟩ => r5B  | ⟨7, _⟩, ⟨3, _⟩ => r5A  | ⟨7, _⟩, ⟨4, _⟩ => r5A  | ⟨7, _⟩, ⟨5, _⟩ => r5nA | ⟨7, _⟩, ⟨6, _⟩ => r5nC | ⟨7, _⟩, ⟨8, _⟩ => r5B
  | ⟨8, _⟩, ⟨1, _⟩ => r5A  | ⟨8, _⟩, ⟨2, _⟩ => r5B  | ⟨8, _⟩, ⟨3, _⟩ => r5nC | ⟨8, _⟩, ⟨4, _⟩ => r5nA | ⟨8, _⟩, ⟨5, _⟩ => r5nC | ⟨8, _⟩, ⟨6, _⟩ => r5B  | ⟨8, _⟩, ⟨7, _⟩ => r5A
  | _, _ => r5Zero

def r5FinSum : (n : Nat) → (Fin n → Ring5) → Ring5
  | 0, _ => r5Zero
  | n + 1, f => r5Add (r5FinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

def m9Inner (a1 a2 : Fin 9) : Ring5 :=
  r5FinSum 9 (fun b => r5Mul (m9Table a1 b) (m9Table a2 b))

theorem m9_orth_int : ∀ a1 a2 : Fin 9, a1.val ≠ 0 → a2.val ≠ 0 →
    m9Inner a1 a2 = if a1 = a2 then ⟨36, 0⟩ else r5Zero := by decide

theorem m9_inv_int : ∀ a b : Fin 9, a.val ≠ 0 →
    m9Table (FinAbGroup.z3xz3.neg a) (FinAbGroup.z3xz3.sub b a) = m9Table a b := by decide

/-- Algebraic norm `c1² - 5*c5²` in `ℤ[√5]` equals `±4` for EVERY off-diagonal entry of `6 * M9`! -/
theorem m9_norm_pm4_int : ∀ a b : Fin 9, a.val ≠ 0 → b.val ≠ 0 → a ≠ b →
    let x := m9Table a b
    let norm := x.c1 * x.c1 - 5 * (x.c5 * x.c5)
    norm = 4 ∨ norm = -4 := by decide

def evalR5 {K : Type} [StarRing K] (s5 : K) (x : Ring5) : K :=
  ofIntK x.c1 + ofIntK x.c5 * s5

theorem evalR5_zero {K : Type} [StarRing K] (s5 : K) : evalR5 s5 r5Zero = 0 := by
  simp only [evalR5, r5Zero, ofIntK, ofNatK, zero_mul_k, StarRing.zero_add]

theorem evalR5_add {K : Type} [StarRing K] (s5 : K) (x y : Ring5) :
    evalR5 s5 (r5Add x y) = evalR5 s5 x + evalR5 s5 y := by
  simp only [evalR5, r5Add, ofIntK_add, right_distrib_k]
  exact add_four_swap _ _ _ _

theorem evalR5_finSum {K : Type} [StarRing K] (s5 : K) : ∀ (n : Nat) (f : Fin n → Ring5),
    evalR5 s5 (r5FinSum n f) = finSum n (fun i => evalR5 s5 (f i))
  | 0, _ => evalR5_zero s5
  | n + 1, f => by
      simp only [r5FinSum, finSum, evalR5_add]
      rw [evalR5_finSum s5 n]

theorem evalR5_mul {K : Type} [StarRing K] (s5 : K) (hs5 : s5 * s5 = ofNatK 5) (x y : Ring5) :
    evalR5 s5 (r5Mul x y) = evalR5 s5 x * evalR5 s5 y := by
  simp only [evalR5, r5Mul]
  rw [mul_sqrt_ext hs5, ofIntK_add, ofIntK_add, ofIntK_mul, ofIntK_mul, ofIntK_mul, ofIntK_mul, ofIntK_mul]
  rfl

theorem evalR5_star {K : Type} [StarRing K] (s5 : K) (hs5_star : StarRing.star s5 = s5) (x : Ring5) :
    StarRing.star (evalR5 s5 x) = evalR5 s5 x := by
  simp only [evalR5, StarRing.star_add, StarRing.star_mul, star_ofIntK, hs5_star]

/-- The exact real Golden-Ratio `9 × 9` generator matrix `M9` on `ℤ_3 × ℤ_3`. -/
def matM9 {K : Type} [StarField K] (s5 : K) : Fin 9 → Fin 9 → K :=
  fun a b => StarField.inv (ofNatK 6) * evalR5 s5 (m9Table a b)

/-- **CRYSTAL 3 (EXACT REAL GOLDEN-RATIO `MCISQLS(9)` ON `ℤ_3 × ℤ_3`, `n ≡ 1 mod 4`!):**
    Over ANY star-field `K` containing `s5` (`s5² = 5, star s5 = s5`) with `6 ≠ 0`,
    `groupTensor FinAbGroup.z3xz3 (matM9 s5)` is a literal `MCISQLS(9)` of maximal cardinality `45`! -/
theorem mcisqls_9_golden {K : Type} [StarField K] (s5 : K)
    (hs5 : s5 * s5 = ofNatK 5) (hs5_star : StarRing.star s5 = s5)
    (h6 : ofNatK (K := K) 6 ≠ 0) :
    IsMCISQLS (groupTensor FinAbGroup.z3xz3 (matM9 s5)) := by
  have h2_ne : ofNatK (K := K) 2 ≠ 0 := by
    intro h2; apply h6
    have h6eq : ofNatK (K := K) 6 = ofNatK 2 * ofNatK 3 := ofNatK_mul 2 3
    rw [h6eq, h2, zero_mul_k]
  have h4_ne : ofNatK (K := K) 4 ≠ 0 := by
    have h4eq : ofNatK (K := K) 4 = ofNatK 2 * ofNatK 2 := ofNatK_mul 2 2
    rw [h4eq]; exact mul_ne_zero_k h2_ne h2_ne
  have h36 : ofNatK (K := K) 36 = ofNatK 6 * ofNatK 6 := ofNatK_mul 6 6
  have hinv6 : StarField.inv (ofNatK (K := K) 6) ≠ 0 := inv_ne_zero_k h6
  have hstar6 : StarRing.star (StarField.inv (ofNatK (K := K) 6)) = StarField.inv (ofNatK 6) := by
    rw [StarField.star_inv, star_ofNatK]
  apply groupTensor_isMCISQLS (by decide)
  · intro a
    have h : m9Table a FinAbGroup.z3xz3.zero = r5Zero := by revert a; decide
    simp only [matM9, h, evalR5_zero, mul_zero_k]
  · intro a
    have h : m9Table a a = r5Zero := by revert a; decide
    simp only [matM9, h, evalR5_zero, mul_zero_k]
  · intro a1 a2 h1 h2
    have hv1 : a1.val ≠ 0 := fun h => h1 (Fin.ext h)
    have hv2 : a2.val ≠ 0 := fun h => h2 (Fin.ext h)
    have hsum_eval : finSum 9 (fun b => StarRing.star (evalR5 s5 (m9Table a1 b)) *
        evalR5 s5 (m9Table a2 b)) = evalR5 s5 (m9Inner a1 a2) := by
      rw [m9Inner, evalR5_finSum]
      apply finSum_congr; intro b
      rw [evalR5_mul s5 hs5, evalR5_star s5 hs5_star]
    calc finSum 9 (fun b => StarRing.star (matM9 s5 a1 b) * matM9 s5 a2 b)
        = (StarField.inv (ofNatK 6) * StarField.inv (ofNatK 6)) *
          finSum 9 (fun b => StarRing.star (evalR5 s5 (m9Table a1 b)) * evalR5 s5 (m9Table a2 b)) := by
            rw [← finSum_mul_left]
            apply finSum_congr; intro b
            simp only [matM9]
            rw [StarRing.star_mul, hstar6, mul_four_swap]
      _ = (StarField.inv (ofNatK 6) * StarField.inv (ofNatK 6)) * evalR5 s5 (m9Inner a1 a2) := by
            rw [hsum_eval]
      _ = if a1 = a2 then 1 else 0 := by
            rw [m9_orth_int a1 a2 hv1 hv2]
            by_cases heq : a1 = a2
            · simp only [heq, ↓reduceIte, evalR5]
              have z0 : ofIntK (K := K) 0 = 0 := rfl
              rw [z0, zero_mul_k, add_zero_k]
              change (StarField.inv (ofNatK 6) * StarField.inv (ofNatK 6)) * ofNatK 36 = 1
              rw [h36, mul_four_swap, inv_mul_k h6, StarRing.one_mul]
            · simp only [heq, ↓reduceIte, evalR5_zero, mul_zero_k]
  · intro a b ha
    have hva : a.val ≠ 0 := fun h => ha (Fin.ext h)
    simp only [matM9, m9_inv_int a b hva]
  · intro a b ha hb hab
    have hva : a.val ≠ 0 := fun h => ha (Fin.ext h)
    have hvb : b.val ≠ 0 := fun h => hb (Fin.ext h)
    apply mul_ne_zero_k hinv6
    intro hz
    let x := m9Table a b
    let xbar : Ring5 := ⟨x.c1, -x.c5⟩
    have hprod_zero : evalR5 s5 (r5Mul x xbar) = 0 := by
      rw [evalR5_mul s5 hs5, hz, zero_mul_k]
    have hr5_norm : r5Mul x xbar = ⟨x.c1 * x.c1 - 5 * (x.c5 * x.c5), 0⟩ := by
      simp only [r5Mul, xbar]; congr 1 <;> grind
    rw [hr5_norm] at hprod_zero
    simp only [evalR5] at hprod_zero
    have z0 : ofIntK (K := K) 0 = 0 := rfl
    rw [z0, zero_mul_k, add_zero_k] at hprod_zero
    rcases m9_norm_pm4_int a b hva hvb hab with h4 | hm4
    · rw [h4] at hprod_zero; exact h4_ne hprod_zero
    · rw [hm4] at hprod_zero
      change -(ofNatK (K := K) 4) = 0 at hprod_zero
      exact h4_ne (by rw [← neg_neg_k (ofNatK 4), hprod_zero, neg_zero_k])

end Crystal9

/-! ### Crystal 4: `MCISQLS(11)` Flat Pure-Rational `±1/3` Crystal over `ℚ` (`n = 11 ≡ 3 mod 4`!) -/

section Crystal11

/-- 3-symbol flat alphabet `{0, +1, -1}` for `3 * M11`. -/
inductive M11Sym where
  | z | p | n
deriving DecidableEq

/-- Exact `11 × 11` flat `{-1, 0, +1}` table for `3 * M11` on `ℤ_11`
    (`QR_11`-covariant, `ℤ_11`-involution-symmetric, and matrix-symmetric). -/
def m11Code : Fin 11 → Fin 11 → M11Sym
  | ⟨1, _⟩, ⟨2, _⟩ => .p | ⟨1, _⟩, ⟨3, _⟩ => .p | ⟨1, _⟩, ⟨4, _⟩ => .p | ⟨1, _⟩, ⟨5, _⟩ => .n
  | ⟨1, _⟩, ⟨6, _⟩ => .p | ⟨1, _⟩, ⟨7, _⟩ => .p | ⟨1, _⟩, ⟨8, _⟩ => .n | ⟨1, _⟩, ⟨9, _⟩ => .n | ⟨1, _⟩, ⟨10, _⟩ => .p
  | ⟨2, _⟩, ⟨1, _⟩ => .p | ⟨2, _⟩, ⟨3, _⟩ => .n | ⟨2, _⟩, ⟨4, _⟩ => .p | ⟨2, _⟩, ⟨5, _⟩ => .p
  | ⟨2, _⟩, ⟨6, _⟩ => .n | ⟨2, _⟩, ⟨7, _⟩ => .p | ⟨2, _⟩, ⟨8, _⟩ => .n | ⟨2, _⟩, ⟨9, _⟩ => .p | ⟨2, _⟩, ⟨10, _⟩ => .p
  | ⟨3, _⟩, ⟨1, _⟩ => .p | ⟨3, _⟩, ⟨2, _⟩ => .n | ⟨3, _⟩, ⟨4, _⟩ => .n | ⟨3, _⟩, ⟨5, _⟩ => .n
  | ⟨3, _⟩, ⟨6, _⟩ => .p | ⟨3, _⟩, ⟨7, _⟩ => .p | ⟨3, _⟩, ⟨8, _⟩ => .p | ⟨3, _⟩, ⟨9, _⟩ => .p | ⟨3, _⟩, ⟨10, _⟩ => .p
  | ⟨4, _⟩, ⟨1, _⟩ => .p | ⟨4, _⟩, ⟨2, _⟩ => .p | ⟨4, _⟩, ⟨3, _⟩ => .n | ⟨4, _⟩, ⟨5, _⟩ => .p
  | ⟨4, _⟩, ⟨6, _⟩ => .p | ⟨4, _⟩, ⟨7, _⟩ => .p | ⟨4, _⟩, ⟨8, _⟩ => .p | ⟨4, _⟩, ⟨9, _⟩ => .n | ⟨4, _⟩, ⟨10, _⟩ => .n
  | ⟨5, _⟩, ⟨1, _⟩ => .n | ⟨5, _⟩, ⟨2, _⟩ => .p | ⟨5, _⟩, ⟨3, _⟩ => .n | ⟨5, _⟩, ⟨4, _⟩ => .p
  | ⟨5, _⟩, ⟨6, _⟩ => .p | ⟨5, _⟩, ⟨7, _⟩ => .n | ⟨5, _⟩, ⟨8, _⟩ => .p | ⟨5, _⟩, ⟨9, _⟩ => .p | ⟨5, _⟩, ⟨10, _⟩ => .p
  | ⟨6, _⟩, ⟨1, _⟩ => .p | ⟨6, _⟩, ⟨2, _⟩ => .n | ⟨6, _⟩, ⟨3, _⟩ => .p | ⟨6, _⟩, ⟨4, _⟩ => .p
  | ⟨6, _⟩, ⟨5, _⟩ => .p | ⟨6, _⟩, ⟨7, _⟩ => .n | ⟨6, _⟩, ⟨8, _⟩ => .p | ⟨6, _⟩, ⟨9, _⟩ => .n | ⟨6, _⟩, ⟨10, _⟩ => .p
  | ⟨7, _⟩, ⟨1, _⟩ => .p | ⟨7, _⟩, ⟨2, _⟩ => .p | ⟨7, _⟩, ⟨3, _⟩ => .p | ⟨7, _⟩, ⟨4, _⟩ => .p
  | ⟨7, _⟩, ⟨5, _⟩ => .n | ⟨7, _⟩, ⟨6, _⟩ => .n | ⟨7, _⟩, ⟨8, _⟩ => .p | ⟨7, _⟩, ⟨9, _⟩ => .p | ⟨7, _⟩, ⟨10, _⟩ => .n
  | ⟨8, _⟩, ⟨1, _⟩ => .n | ⟨8, _⟩, ⟨2, _⟩ => .n | ⟨8, _⟩, ⟨3, _⟩ => .p | ⟨8, _⟩, ⟨4, _⟩ => .p
  | ⟨8, _⟩, ⟨5, _⟩ => .p | ⟨8, _⟩, ⟨6, _⟩ => .p | ⟨8, _⟩, ⟨7, _⟩ => .p | ⟨8, _⟩, ⟨9, _⟩ => .p | ⟨8, _⟩, ⟨10, _⟩ => .n
  | ⟨9, _⟩, ⟨1, _⟩ => .n | ⟨9, _⟩, ⟨2, _⟩ => .p | ⟨9, _⟩, ⟨3, _⟩ => .p | ⟨9, _⟩, ⟨4, _⟩ => .n
  | ⟨9, _⟩, ⟨5, _⟩ => .p | ⟨9, _⟩, ⟨6, _⟩ => .n | ⟨9, _⟩, ⟨7, _⟩ => .p | ⟨9, _⟩, ⟨8, _⟩ => .p | ⟨9, _⟩, ⟨10, _⟩ => .p
  | ⟨10, _⟩, ⟨1, _⟩ => .p | ⟨10, _⟩, ⟨2, _⟩ => .p | ⟨10, _⟩, ⟨3, _⟩ => .p | ⟨10, _⟩, ⟨4, _⟩ => .n
  | ⟨10, _⟩, ⟨5, _⟩ => .p | ⟨10, _⟩, ⟨6, _⟩ => .p | ⟨10, _⟩, ⟨7, _⟩ => .n | ⟨10, _⟩, ⟨8, _⟩ => .n | ⟨10, _⟩, ⟨9, _⟩ => .p
  | _, _ => .z

def m11ToInt : M11Sym → Int
  | .z => 0
  | .p => 1
  | .n => -1

def intFinSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => intFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem ofIntK_finSum {K : Type} [StarRing K] : ∀ (n : Nat) (f : Fin n → Int),
    ofIntK (K := K) (intFinSum n f) = finSum n (fun i => ofIntK (f i))
  | 0, _ => rfl
  | n + 1, f => by
      simp only [intFinSum, finSum, ofIntK_add]
      rw [ofIntK_finSum n]

def m11Inner (a1 a2 : Fin 11) : Int :=
  intFinSum 11 (fun b => m11ToInt (m11Code a1 b) * m11ToInt (m11Code a2 b))

theorem m11_orth_int : ∀ a1 a2 : Fin 11, a1.val ≠ 0 → a2.val ≠ 0 →
    m11Inner a1 a2 = if a1 = a2 then 9 else 0 := by decide

theorem m11_inv_int : ∀ a b : Fin 11, a.val ≠ 0 →
    m11Code ((FinAbGroup.cyclic 11 (by decide)).neg a)
            ((FinAbGroup.cyclic 11 (by decide)).sub b a) = m11Code a b := by decide

theorem m11_nz_int : ∀ a b : Fin 11, a.val ≠ 0 → b.val ≠ 0 → a ≠ b →
    m11Code a b = .p ∨ m11Code a b = .n := by decide

/-- The exact flat pure-rational `±1/3` generator matrix `M11` on `ℤ_11`. -/
def matM11 {K : Type} [StarField K] : Fin 11 → Fin 11 → K :=
  fun a b => StarField.inv (ofNatK 3) * ofIntK (m11ToInt (m11Code a b))

/-- **CRYSTAL 4 (FLAT PURE-RATIONAL `±1/3` PRIMITIVE PRIME `MCISQLS(11)` ON `ℤ_11`, `n = 11 ≡ 3 mod 4`!):**
    Over ANY star-field `K` with `3 ≠ 0`, `groupTensor (cyclic 11) matM11` is a literal
    `MCISQLS(11)` of maximal cardinality `66` with ZERO irrational entries! -/
theorem mcisqls_11_flat {K : Type} [StarField K] (h3 : ofNatK (K := K) 3 ≠ 0) :
    IsMCISQLS (groupTensor (FinAbGroup.cyclic 11 (by decide)) (matM11 (K := K))) := by
  have h9 : ofNatK (K := K) 9 = ofNatK 3 * ofNatK 3 := ofNatK_mul 3 3
  have hinv3 : StarField.inv (ofNatK (K := K) 3) ≠ 0 := inv_ne_zero_k h3
  have hstar3 : StarRing.star (StarField.inv (ofNatK (K := K) 3)) = StarField.inv (ofNatK 3) := by
    rw [StarField.star_inv, star_ofNatK]
  apply groupTensor_isMCISQLS (by decide)
  · intro a
    have h : m11Code a (FinAbGroup.cyclic 11 (by decide)).zero = .z := by revert a; decide
    simp only [matM11, h, m11ToInt]; change StarField.inv (ofNatK 3) * 0 = 0; exact mul_zero_k _
  · intro a
    have h : m11Code a a = .z := by revert a; decide
    simp only [matM11, h, m11ToInt]; change StarField.inv (ofNatK 3) * 0 = 0; exact mul_zero_k _
  · intro a1 a2 h1 h2
    have hv1 : a1.val ≠ 0 := fun h => h1 (Fin.ext h)
    have hv2 : a2.val ≠ 0 := fun h => h2 (Fin.ext h)
    have hsum_eval : finSum 11 (fun b => StarRing.star (ofIntK (K := K) (m11ToInt (m11Code a1 b))) *
        ofIntK (m11ToInt (m11Code a2 b))) = ofIntK (m11Inner a1 a2) := by
      rw [m11Inner, ofIntK_finSum]
      apply finSum_congr; intro b
      rw [star_ofIntK, ofIntK_mul]
    calc finSum 11 (fun b => StarRing.star (matM11 (K := K) a1 b) * matM11 a2 b)
        = (StarField.inv (ofNatK 3) * StarField.inv (ofNatK 3)) *
          finSum 11 (fun b => StarRing.star (ofIntK (K := K) (m11ToInt (m11Code a1 b))) *
                              ofIntK (m11ToInt (m11Code a2 b))) := by
            rw [← finSum_mul_left]
            apply finSum_congr; intro b
            simp only [matM11]
            rw [StarRing.star_mul, hstar3, mul_four_swap]
      _ = (StarField.inv (ofNatK 3) * StarField.inv (ofNatK 3)) * ofIntK (m11Inner a1 a2) := by
            rw [hsum_eval]
      _ = if a1 = a2 then 1 else 0 := by
            rw [m11_orth_int a1 a2 hv1 hv2]
            by_cases heq : a1 = a2
            · simp only [heq, ↓reduceIte]
              change (StarField.inv (ofNatK 3) * StarField.inv (ofNatK 3)) * ofNatK 9 = 1
              rw [h9, mul_four_swap, inv_mul_k h3, StarRing.one_mul]
            · simp only [heq, ↓reduceIte]
              change (StarField.inv (ofNatK 3) * StarField.inv (ofNatK 3)) * 0 = 0
              exact mul_zero_k _
  · intro a b ha
    have hva : a.val ≠ 0 := fun h => ha (Fin.ext h)
    simp only [matM11, m11_inv_int a b hva]
  · intro a b ha hb hab
    have hva : a.val ≠ 0 := fun h => ha (Fin.ext h)
    have hvb : b.val ≠ 0 := fun h => hb (Fin.ext h)
    apply mul_ne_zero_k hinv3
    rcases m11_nz_int a b hva hvb hab with hp | hn
    · rw [hp]; change ofIntK (K := K) 1 ≠ 0
      have h1 : ofIntK (K := K) 1 = 1 := StarRing.zero_add 1
      rw [h1]; exact StarField.one_ne_zero
    · rw [hn]; change ofIntK (K := K) (-1) ≠ 0
      have hm1 : ofIntK (K := K) (-1) = -(1 : K) := by
        change -(0 + 1 : K) = -1; rw [StarRing.zero_add]
      rw [hm1]; intro hz
      exact StarField.one_ne_zero (by rw [← neg_neg_k (1 : K), hz, neg_zero_k])

/-- Zero-hypothesis pure-rational instantiation of the flat `±1/3` `MCISQLS(11)` crystal over `RatK = ℚ`! -/
theorem mcisqls_11_flat_ratK :
    IsMCISQLS (K := RatK) (groupTensor (FinAbGroup.cyclic 11 (by decide)) (matM11 (K := RatK))) :=
  mcisqls_11_flat (RatK.ofNatK_ne_zero (by decide))

end Crystal11

end

end QLDF.MCISQLSCrystals
