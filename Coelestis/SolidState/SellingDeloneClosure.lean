import Coelestis.SolidState.SellingDeloneMoves

/-!
# Every obtuse superbase arises by Delone moves (SS-11)

**Theory.** Let `v` be an obtuse superbase of a lattice `L ⊆ ℝ³` (SS-31). A *Delone move* is the
Selling move at a pair `(i, j)` with vanishing Selling parameter `⟪vᵢ, vⱼ⟫ = 0`; it gives another
obtuse superbase (SS-11.23). This file proves the converse: every obtuse superbase of `L` is
obtained from `v` by a finite sequence of Delone moves, permutations of the four vectors and the
global sign change (`DeloneReach`). So the obtuse superbases of a lattice are exactly the Delone
class of any one of them (`obtuse_superbase_iff_deloneReach`), and every linear isometry mapping
`L` onto itself carries `v` into this class (`lattice_isometry_deloneReach`).

**Setting.** `L = span ℤ (Set.range b)` for a real basis `b` of `EuclideanSpace ℝ (Fin 3)`, with the
superbase notions of `SellingReduction` and the Selling coordinates `sellingComb` of
`SellingObtuseUniqueness`. No assumption on the Selling parameters: all zero patterns are covered.

**Proof.**
* *Class minima (mod `2L`).* If `w` is a second obtuse superbase and `e` is a `0/1` coordinate vector,
  `sellingComb w e` is a shortest vector of its class modulo `2L`, by the parity comparison for `w`.
  Comparing with its parity reduction in `v`-coordinates, as in SS-11.18, shows that its
  `v`-coordinates `y` have differences `0` or `±1` across every pair with nonzero Selling parameter
  of `v` (`coordDiff_sq_le_of_sellingComb_eq`). For a nonconstant `0/1` vector `e`,
  `sellingComb w e` is not in `2L` (`sellingComb_not_mem_two_smul`), so `y` is not constant mod 2.
* *Finite data.* Write `w₀, w₁, w₂` in `v`-coordinates `a, b, c` with first coordinate `0`. All seven
  subset sums of `a, b, c` then satisfy both conditions for the Selling graph of `v`. After a
  relabelling of `v` (SS-11.7) this graph is one of the six representatives, and the coordinates
  are bounded by `4`.
* *Verified checker.* For each representative graph a Boolean checker over natural-number codes is
  evaluated by the kernel (`decide +kernel`, no `native_decide`). It enumerates every triple of
  admissible rows that satisfies the seven conditions. It then matches each survivor, via a
  recorded hint, to a signed permutation of one listed superbase. Each listed superbase is
  certified as a Delone move of an earlier one, starting from `v`. The soundness of each check is
  proved here, so the kernel computation proves `DeloneReach v w`.

Up to permutation and sign the six graphs (`K₄`, `K₄` minus an edge, four-cycle, triangle with
pendant edge, path, star) have `1, 2, 3, 6, 16, 16` listed superbases (`superbaseTable`, in Selling
coordinates of `v`). Every listed family is an obtuse superbase (`superbaseTable_isObtuse`) and
every obtuse superbase is a signed permutation of a listed one
(`obtuse_superbase_mem_superbaseTable`). That the listed families are pairwise inequivalent under
signed permutations is not proved here.

**Not covered.** Holohedries for the zero patterns, the 24 Delaunay sorts and the Bravais types.

Catalogue id: SS-11 (partial). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-- **Delone class.** The superbases reachable from `v` by permutations of the four vectors, the
global sign change, and Selling moves at pairs with vanishing inner product (Delone moves). -/
inductive DeloneReach (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (Fin 4 → EuclideanSpace ℝ (Fin 3)) → Prop
  | refl : DeloneReach v v
  | perm {u : Fin 4 → EuclideanSpace ℝ (Fin 3)} (σ : Equiv.Perm (Fin 4)) :
      DeloneReach v u → DeloneReach v (u ∘ σ)
  | neg {u : Fin 4 → EuclideanSpace ℝ (Fin 3)} : DeloneReach v u → DeloneReach v (-u)
  | move {u : Fin 4 → EuclideanSpace ℝ (Fin 3)} {i j : Fin 4} :
      DeloneReach v u → i ≠ j → ⟪u i, u j⟫ = 0 → DeloneReach v (sellingMove u i j)

/-- The Delone class is transitive. -/
theorem DeloneReach.trans {v u w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (h₁ : DeloneReach v u)
    (h₂ : DeloneReach u w) : DeloneReach v w := by
  induction h₂ with
  | refl => exact h₁
  | perm σ _ ih => exact ih.perm σ
  | neg _ ih => exact ih.neg
  | move _ hij hZero ih => exact ih.move hij hZero

/-- **Delone moves keep obtuse superbases.** Every member of the Delone class of an obtuse
superbase of `L` is an obtuse superbase of `L`. -/
theorem DeloneReach.isSuperbase_isObtuse {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hObt : IsObtuseSuperbase v)
    (h : DeloneReach v w) : IsSuperbase L w ∧ IsObtuseSuperbase w := by
  induction h with
  | refl => exact ⟨hv, hObt⟩
  | perm σ _ ih =>
    exact ⟨ih.1.comp_perm σ, fun p q hpq => ih.2 _ _ fun h => hpq (σ.injective h)⟩
  | @neg u _ ih =>
    refine ⟨⟨?_, ?_⟩, fun p q hpq => ?_⟩
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib, ih.1.1, neg_zero]
    · rw [← ih.1.2]
      apply le_antisymm
      · rw [span_le]
        rintro _ ⟨k, rfl⟩
        exact neg_mem (subset_span ⟨k, rfl⟩)
      · rw [span_le]
        rintro _ ⟨k, rfl⟩
        have hk : u k = -((-u) k) := by simp
        rw [hk]
        exact neg_mem (subset_span ⟨k, rfl⟩)
    · simp only [Pi.neg_apply, inner_neg_left, inner_neg_right, neg_neg]
      exact ih.2 p q hpq
  | move _ hij hZero ih =>
    exact ⟨ih.1.sellingMove hij,
      IsObtuseSuperbase.sellingMove_of_inner_eq_zero ih.1.1 ih.2 hij hZero⟩

/-! ### Linearity of Selling coordinates -/

private theorem sellingComb_add (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (x y : Fin 4 → ℤ) :
    sellingComb v (x + y) = sellingComb v x + sellingComb v y := by
  simp only [sellingComb, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

private theorem sellingComb_neg (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (x : Fin 4 → ℤ) :
    sellingComb v (-x) = -sellingComb v x := by
  simp only [sellingComb, Pi.neg_apply, Int.cast_neg, neg_smul, Finset.sum_neg_distrib]

private theorem sellingComb_two_mul (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (q : Fin 4 → ℤ) :
    sellingComb v (fun i => 2 * q i) = (2 : ℝ) • sellingComb v q := by
  simp only [sellingComb, Finset.smul_sum, Int.cast_mul, Int.cast_ofNat, mul_smul]

private theorem sellingComb_sub (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (x y : Fin 4 → ℤ) :
    sellingComb v (fun i => x i - y i) = sellingComb v x - sellingComb v y := by
  simp only [sellingComb, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]

/-! ### Class minima modulo `2L` -/

private theorem sq_le_sq_of_two_dvd' {d d' : ℤ} (hPar : 2 ∣ d - d') (hd' : d' ^ 2 ≤ 1) :
    d' ^ 2 ≤ d ^ 2 := by
  have hRange : -1 ≤ d' ∧ d' ≤ 1 := by constructor <;> nlinarith
  rcases hRange with ⟨hLo, hHi⟩
  have hCases : d' = -1 ∨ d' = 0 ∨ d' = 1 := by omega
  rcases hCases with rfl | rfl | rfl
  · have : d ≤ -1 ∨ 1 ≤ d := by omega
    rcases this with h | h <;> nlinarith
  · nlinarith
  · have : d ≤ -1 ∨ 1 ≤ d := by omega
    rcases this with h | h <;> nlinarith

/-- **Class minima.** Let `v` and `w` be obtuse superbases of the same lattice and let `e` be
`w`-coordinates with all differences in `{0, ±1}` (for example a `0/1` vector, i.e. a sum of some
`w k`). Then every `v`-coordinate vector `y` of the same lattice vector has differences `0` or `±1`
across every pair with nonzero Selling parameter of `v`. -/
theorem coordDiff_sq_le_of_sellingComb_eq {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase L w) (hwObt : IsObtuseSuperbase w) (y e : Fin 4 → ℤ)
    (he : ∀ m, coordDiff e m ^ 2 ≤ 1) (hEq : sellingComb v y = sellingComb w e) (m : Fin 6)
    (hm : sellingParam v m ≠ 0) : coordDiff y m ^ 2 ≤ 1 := by
  set z : Fin 4 → ℤ := fun i => y i % 2 with hz
  set q : Fin 4 → ℤ := fun i => y i / 2 with hq
  have hyzq : ∀ i, y i = z i + 2 * q i := fun i => by simp only [hz, hq]; omega
  have hzRange : ∀ i, z i = 0 ∨ z i = 1 := fun i => by
    have h0 := Int.emod_nonneg (y i) (by norm_num : (2 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (y i) (by norm_num : (0 : ℤ) < 2)
    simp only [hz]
    omega
  have hzSq : ∀ m, coordDiff z m ^ 2 ≤ 1 := fun m => by
    simp only [coordDiff]
    rcases hzRange (sbFst m) with h | h <;> rcases hzRange (sbSnd m) with h' | h' <;>
      rw [h, h'] <;> norm_num
  have hParV : ∀ m, 2 ∣ coordDiff y m - coordDiff z m := fun m => by
    simp only [coordDiff]
    rw [hyzq (sbFst m), hyzq (sbSnd m)]
    exact ⟨q (sbFst m) - q (sbSnd m), by ring⟩
  have hLe1 := sellingComb_parity_le hv.1 hObt y z hParV hzSq
  have hzq : sellingComb v z = sellingComb v y - (2 : ℝ) • sellingComb v q := by
    simp only [sellingComb, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hyzq i]
    push_cast
    rw [add_smul, mul_smul]
    abel
  obtain ⟨s, hs⟩ := sellingComb_eq_of_mem hw (sellingComb_mem hv q)
  have hzw : sellingComb v z = sellingComb w (fun t => e t - 2 * s t) := by
    rw [hzq, ← hs, hEq]
    simp only [sellingComb, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [sub_smul, mul_smul]
  have hParW : ∀ m, 2 ∣ coordDiff (fun t => e t - 2 * s t) m - coordDiff e m := fun m =>
    ⟨s (sbSnd m) - s (sbFst m), by simp only [coordDiff]; ring⟩
  have hLe2 := sellingComb_parity_le hw.1 hwObt _ e hParW he
  rw [← hzw, ← hEq] at hLe2
  have hNorm : ⟪sellingComb v y, sellingComb v y⟫ = ⟪sellingComb v z, sellingComb v z⟫ :=
    le_antisymm hLe2 hLe1
  rw [inner_sellingComb hv.1, inner_sellingComb hv.1, ← sub_eq_zero,
    ← Finset.sum_sub_distrib] at hNorm
  have hTerm : ∀ m, 0 ≤ sellingParam v m * ((coordDiff y m : ℝ) * coordDiff y m) -
      sellingParam v m * ((coordDiff z m : ℝ) * coordDiff z m) := fun m => by
    rw [← mul_sub]
    refine mul_nonneg (sellingParam_nonneg hObt m) ?_
    have h := sq_le_sq_of_two_dvd' (hParV m) (hzSq m)
    have : ((coordDiff z m ^ 2 : ℤ) : ℝ) ≤ ((coordDiff y m ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  have hZero := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hTerm m).1 hNorm
  have h0 := hZero m (Finset.mem_univ m)
  rw [← mul_sub] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hm
  · have hSq : ((coordDiff y m ^ 2 : ℤ) : ℝ) = ((coordDiff z m ^ 2 : ℤ) : ℝ) := by
      push_cast
      linarith
    have := hzSq m
    exact_mod_cast hSq ▸ (by exact_mod_cast this : ((coordDiff z m ^ 2 : ℤ) : ℝ) ≤ 1)

/-- **Seven distinct classes modulo `2L`.** For a superbase `w` of a full lattice `L` and a
nonconstant `0/1` coordinate vector `e`, the sum `sellingComb w e` of the selected vectors is not
twice a lattice vector. -/
theorem sellingComb_not_mem_two_smul (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hw : IsSuperbase (span ℤ (Set.range b)) w)
    (e : Fin 4 → ℤ) (hBool : ∀ i, e i = 0 ∨ e i = 1) (hNonconst : ∃ i j, e i ≠ e j) :
    ¬ ∃ x ∈ span ℤ (Set.range b), sellingComb w e = (2 : ℝ) • x := by
  rintro ⟨x, hx, hEq⟩
  obtain ⟨s, hs⟩ := sellingComb_eq_of_mem hw hx
  have hZero : sellingComb w (fun i => e i - 2 * s i) = 0 := by
    rw [sellingComb_sub, sellingComb_two_mul, hs, hEq, sub_self]
  have hConst := sellingComb_zero_coeff b hw _ hZero
  obtain ⟨i, j, hij⟩ := hNonconst
  have hi := hConst i
  have hj := hConst j
  rcases hBool i with h | h <;> rcases hBool j with h' | h' <;> omega

private theorem exists_odd_of_sellingComb_eq
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hw : IsSuperbase (span ℤ (Set.range b)) w)
    (y e : Fin 4 → ℤ) (hBool : ∀ i, e i = 0 ∨ e i = 1) (hNonconst : ∃ i j, e i ≠ e j)
    (hEq : sellingComb v y = sellingComb w e) : ∃ i, y i % 2 = 1 := by
  by_contra hNo
  have hEven : ∀ i, y i = 2 * (y i / 2) := fun i => by
    have : ¬ y i % 2 = 1 := fun h => hNo ⟨i, h⟩
    have h2 := Int.emod_two_eq_zero_or_one (y i)
    omega
  refine sellingComb_not_mem_two_smul b hw e hBool hNonconst
    ⟨sellingComb v (fun i => y i / 2), sellingComb_mem hv _, ?_⟩
  rw [← hEq, ← sellingComb_two_mul]
  congr 1
  funext i
  exact hEven i

private theorem coordDiff_sq_le_of_bool (e : Fin 4 → ℤ) (hBool : ∀ i, e i = 0 ∨ e i = 1)
    (m : Fin 6) : coordDiff e m ^ 2 ≤ 1 := by
  simp only [coordDiff]
  rcases hBool (sbFst m) with h | h <;> rcases hBool (sbSnd m) with h' | h' <;>
    rw [h, h'] <;> norm_num

private theorem sellingParam_ne_zero_iff (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (m : Fin 6) :
    sellingParam v m ≠ 0 ↔ sellingGraph v m = true := by
  simp [sellingParam, sellingGraph]

/-- The two facts used by the checker, for one subset sum. -/
private theorem subset_sum_facts (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w)
    (y e : Fin 4 → ℤ) (hBool : ∀ i, e i = 0 ∨ e i = 1) (hNonconst : ∃ i j, e i ≠ e j)
    (hEq : sellingComb v y = sellingComb w e) :
    (∀ m, sellingGraph v m = true → coordDiff y m ^ 2 ≤ 1) ∧ ∃ i, y i % 2 = 1 :=
  ⟨fun m hm => coordDiff_sq_le_of_sellingComb_eq hv hObt hw hwObt y e
      (coordDiff_sq_le_of_bool e hBool) hEq m ((sellingParam_ne_zero_iff v m).2 hm),
    exists_odd_of_sellingComb_eq b hv hw y e hBool hNonconst hEq⟩

/-! ### The checker over natural-number codes

A coordinate vector `y : Fin 4 → ℤ` with `y 0 = 0` and entries in `[-4, 4]` is coded by the four
natural numbers `y k + 4`. A sum of `n` coded rows carries the offset `4 n`, which cancels in all
differences and preserves parities. -/

private abbrev Q4 := ℕ × ℕ × ℕ × ℕ

private abbrev T4 := Q4 × Q4 × Q4 × Q4

private def qget (q : Q4) : ℕ → ℕ
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2.1
  | _ => q.2.2.2

private def tget (t : T4) : ℕ → Q4
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | _ => t.2.2.2

private def nearB (s t : ℕ) : Bool := Nat.ble s (t + 1) && Nat.ble t (s + 1)

private def edgeOK (es : List (ℕ × ℕ)) (q : Q4) : Bool :=
  es.all fun e => nearB (qget q e.1) (qget q e.2)

private def addQ (a b : Q4) : Q4 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def oddQ (q : Q4) : Bool := q.2.1 % 2 == 1 || q.2.2.1 % 2 == 1 || q.2.2.2 % 2 == 1

private def goodQ (es : List (ℕ × ℕ)) (q : Q4) : Bool := edgeOK es q && oddQ q

private def fourthQ (a b c : Q4) : Q4 :=
  (16 - (a.1 + b.1 + c.1), 16 - (a.2.1 + b.2.1 + c.2.1), 16 - (a.2.2.1 + b.2.2.1 + c.2.2.1),
    16 - (a.2.2.2 + b.2.2.2 + c.2.2.2))

private def cands : List Q4 :=
  (List.range 9).flatMap fun x => (List.range 9).flatMap fun y =>
    (List.range 9).map fun z => (4, x, y, z)

/-- All triples of admissible rows whose seven subset sums are admissible and odd. -/
private def survivors (es : List (ℕ × ℕ)) (R : List Q4) : List T4 :=
  R.flatMap fun a => bif oddQ a then
    (R.filter fun b => oddQ b && goodQ es (addQ a b)).flatMap fun b =>
      (R.filter fun c => oddQ c && goodQ es (addQ a c) && goodQ es (addQ b c) &&
        goodQ es (addQ (addQ a b) c)).map fun c => (a, b, c, fourthQ a b c)
  else []

private def qEq (a b : Q4) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 && a.2.2.2 == b.2.2.2

private def qNeg (a b : Q4) : Bool :=
  a.1 + b.1 == 8 && a.2.1 + b.2.1 == 8 && a.2.2.1 + b.2.2.1 == 8 && a.2.2.2 + b.2.2.2 == 8

private def qAdd (a b c : Q4) : Bool :=
  a.1 + 4 == b.1 + c.1 && a.2.1 + 4 == b.2.1 + c.2.1 && a.2.2.1 + 4 == b.2.2.1 + c.2.2.1 &&
    a.2.2.2 + 4 == b.2.2.2 + c.2.2.2

private def zeroOK (es : List (ℕ × ℕ)) (t : T4) (i j : ℕ) : Bool :=
  es.all fun e => qget (tget t i) e.1 == qget (tget t i) e.2 ||
    qget (tget t j) e.1 == qget (tget t j) e.2

private def moveOK (t x : T4) (i j : ℕ) : Bool :=
  (List.range 4).all fun k =>
    bif k == i then qNeg (tget x k) (tget t i)
    else bif k == j then qEq (tget x k) (tget t j)
    else qAdd (tget x k) (tget t k) (tget t i)

/-- Each listed superbase `x` is the Delone move at `(i, j)` of the earlier entry number `p`. -/
private def repChk (es : List (ℕ × ℕ)) : List T4 → List (T4 × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | done, (x, p, i, j) :: rest =>
    (match done[p]? with
      | some t => Nat.blt i 4 && Nat.blt j 4 && !(i == j) && zeroOK es t i j && moveOK t x i j
      | none => false) && repChk es (done ++ [x]) rest

private def psOK (t x : T4) (s : Bool) (σ : Q4) : Bool :=
  (List.range 4).all fun k =>
    bif s then qEq (tget x k) (tget t (qget σ k)) else qNeg (tget x k) (tget t (qget σ k))

private def perms24 : List Q4 :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
   (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
   (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
   (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

/-- Hint `h` says: the survivor is `±` (listed superbase `h / 48`) `∘` (permutation `h % 24`),
with sign `+` when `h / 24` is even. -/
private def matchOne (reps : List T4) (x : T4) (h : ℕ) : Bool :=
  match reps[h / 48]?, perms24[h % 24]? with
  | some t, some σ => psOK t x (h / 24 % 2 == 0) σ
  | _, _ => false

private def matchAll (reps : List T4) : List T4 → List ℕ → Bool
  | [], [] => true
  | x :: xs, h :: hs => matchOne reps x h && matchAll reps xs hs
  | _, _ => false

/-- The coordinates of `v` itself, normalized to first coordinate `0`. -/
private def baseT : T4 := ((4, 3, 3, 3), (4, 5, 4, 4), (4, 4, 5, 4), (4, 4, 4, 5))

/-! ### Meaning of the codes -/

private def decQ (q : Q4) : Fin 4 → ℤ := fun c => (qget q c.val : ℤ) - 4

private noncomputable def vecOf (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (t : T4) :
    Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  fun k => sellingComb v (decQ (tget t k.val))

/-- Decoded Selling coordinates of the four vectors of a coded superbase. -/
private def decT (t : T4) : Fin 4 → Fin 4 → ℤ := fun k => decQ (tget t k.val)

private theorem vecOf_eq_decT (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (t : T4) :
    vecOf v t = fun k => sellingComb v (decT t k) := rfl

private theorem vecOf_baseT {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ k, v k = 0) :
    vecOf v baseT = v := by
  simp only [Fin.sum_univ_four] at hSum
  have h0 : v 0 = -v 1 - v 2 - v 3 := by
    rw [← sub_eq_zero, ← hSum]
    abel
  funext k
  fin_cases k <;> simp [vecOf, baseT, decQ, tget, qget, sellingComb, Fin.sum_univ_four] <;>
    norm_num
  rw [h0]
  abel

private theorem qEq_spec {a b : Q4} (h : qEq a b = true) : decQ a = decQ b := by
  simp only [qEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  funext c
  fin_cases c <;> simp [decQ, qget, h1, h2, h3, h4]

private theorem qNeg_spec {a b : Q4} (h : qNeg a b = true) : decQ a = -decQ b := by
  simp only [qNeg, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  funext c
  fin_cases c <;> simp [decQ, qget] <;> omega

private theorem qAdd_spec {a b c : Q4} (h : qAdd a b c = true) : decQ a = decQ b + decQ c := by
  simp only [qAdd, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  funext k
  fin_cases k <;> simp [decQ, qget] <;> omega

private theorem tget_min (t : T4) (n : ℕ) : tget t (min n 3) = tget t n := by
  rcases n with _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · rw [Nat.min_eq_right (by omega)]
    rfl

private def permFun (σ : Q4) : Fin 4 → Fin 4 := fun k => ⟨min (qget σ k.val) 3, by omega⟩

private theorem perms24_injective : ∀ σ ∈ perms24, Function.Injective (permFun σ) := by
  decide

private theorem psOK_spec {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} {t x : T4} {s : Bool} {σ : Q4}
    (h : psOK t x s σ = true) :
    vecOf v x = if s then vecOf v t ∘ permFun σ else -(vecOf v t ∘ permFun σ) := by
  have hk := List.all_eq_true.1 h
  funext k
  have hkk := hk k.val (List.mem_range.2 k.isLt)
  have hσ : vecOf v t (permFun σ k) = sellingComb v (decQ (tget t (qget σ k.val))) := by
    simp only [vecOf, permFun, tget_min]
  cases s
  · simp only [Bool.cond_false] at hkk
    simp only [Bool.false_eq_true, ite_false, Pi.neg_apply, Function.comp_apply, hσ]
    simp only [vecOf, qNeg_spec hkk, sellingComb_neg]
  · simp only [Bool.cond_true] at hkk
    simp only [ite_true, Function.comp_apply, hσ]
    simp only [vecOf, qEq_spec hkk]

private theorem moveOK_spec {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} {t x : T4} {i j : ℕ}
    (hi : i < 4) (hj : j < 4) (h : moveOK t x i j = true) :
    vecOf v x = sellingMove (vecOf v t) ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hk := List.all_eq_true.1 h
  funext k
  have hkk := hk k.val (List.mem_range.2 k.isLt)
  simp only [sellingMove]
  by_cases hki : k = ⟨i, hi⟩
  · subst hki
    simp only [beq_self_eq_true, Bool.cond_true] at hkk
    simp only [ite_true, vecOf, qNeg_spec hkk, sellingComb_neg]
  · have hki' : (k.val == i) = false := by
      simp only [beq_eq_false_iff_ne]
      exact fun h => hki (Fin.ext h)
    simp only [hki', Bool.cond_false] at hkk
    simp only [hki, ite_false]
    by_cases hkj : k = ⟨j, hj⟩
    · subst hkj
      simp only [beq_self_eq_true, Bool.cond_true] at hkk
      simp only [ite_true, vecOf, qEq_spec hkk]
    · have hkj' : (k.val == j) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun h => hkj (Fin.ext h)
      simp only [hkj', Bool.cond_false] at hkk
      simp only [hkj, ite_false, vecOf, qAdd_spec hkk, sellingComb_add]

private theorem zeroOK_spec {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ k, v k = 0)
    {es : List (ℕ × ℕ)}
    (hEs : ∀ m, sellingGraph v m = true → ((sbFst m).val, (sbSnd m).val) ∈ es) {t : T4}
    {i j : ℕ} (hi : i < 4) (hj : j < 4) (h : zeroOK es t i j = true) :
    ⟪vecOf v t ⟨i, hi⟩, vecOf v t ⟨j, hj⟩⟫ = 0 := by
  simp only [vecOf]
  rw [inner_sellingComb hSum]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : sellingGraph v m = true
  · have he := List.all_eq_true.1 h _ (hEs m hm)
    simp only [Bool.or_eq_true, beq_iff_eq] at he
    rcases he with he | he
    · have : coordDiff (decQ (tget t i)) m = 0 := by
        simp only [coordDiff, decQ, he, sub_self]
      simp [this]
    · have : coordDiff (decQ (tget t j)) m = 0 := by
        simp only [coordDiff, decQ, he, sub_self]
      simp [this]
  · have : sellingParam v m = 0 := by
      by_contra hne
      exact hm ((sellingParam_ne_zero_iff v m).1 hne)
    simp [this]

private theorem repChk_sound {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ k, v k = 0)
    {es : List (ℕ × ℕ)}
    (hEs : ∀ m, sellingGraph v m = true → ((sbFst m).val, (sbSnd m).val) ∈ es) :
    ∀ (reps : List (T4 × ℕ × ℕ × ℕ)) (done : List T4),
      (∀ t ∈ done, DeloneReach v (vecOf v t)) → repChk es done reps = true →
        ∀ t ∈ done ++ reps.map Prod.fst, DeloneReach v (vecOf v t) := by
  intro reps
  induction reps with
  | nil => intro done hDone _; simpa using hDone
  | cons c rest ih =>
    obtain ⟨x, p, i, j⟩ := c
    intro done hDone hChk
    simp only [repChk, Bool.and_eq_true] at hChk
    obtain ⟨hHead, hRest⟩ := hChk
    have hx : DeloneReach v (vecOf v x) := by
      split at hHead
      · rename_i t ht
        simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hHead
        obtain ⟨⟨⟨⟨hi, hj⟩, hij⟩, hZero⟩, hMove⟩ := hHead
        have hT := hDone t (List.mem_of_getElem? ht)
        rw [moveOK_spec hi hj hMove]
        exact hT.move (fun h => hij (congrArg Fin.val h)) (zeroOK_spec hSum hEs hi hj hZero)
      · exact absurd hHead (by simp)
    have hAll := ih (done ++ [x]) (fun t ht => by
      rcases List.mem_append.1 ht with ht | ht
      · exact hDone t ht
      · rw [List.mem_singleton.1 ht]; exact hx) hRest
    intro t ht
    apply hAll
    simpa using ht

private theorem matchAll_sound {reps : List T4} :
    ∀ (xs : List T4) (hs : List ℕ), matchAll reps xs hs = true →
      ∀ x ∈ xs, ∃ h, matchOne reps x h = true := by
  intro xs
  induction xs with
  | nil => intro _ _ x hx; simp at hx
  | cons y ys ih =>
    intro hs hm x hx
    cases hs with
    | nil => simp [matchAll] at hm
    | cons h hs =>
      simp only [matchAll, Bool.and_eq_true] at hm
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨h, hm.1⟩
      · exact ih hs hm.2 x hx

private theorem matchOne_sound {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} {reps : List T4}
    (hReps : ∀ t ∈ reps, DeloneReach v (vecOf v t)) {x : T4} {h : ℕ}
    (hm : matchOne reps x h = true) : DeloneReach v (vecOf v x) := by
  unfold matchOne at hm
  split at hm
  · rename_i t σ ht hσ
    have hT := hReps t (List.mem_of_getElem? ht)
    have hInj := perms24_injective σ (List.mem_of_getElem? hσ)
    set e : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (permFun σ) (Finite.injective_iff_bijective.1 hInj) with he
    have hcomp : vecOf v t ∘ permFun σ = vecOf v t ∘ e := by
      rw [he, Equiv.coe_ofBijective]
    rw [psOK_spec hm, hcomp]
    split_ifs
    · exact hT.perm e
    · exact (hT.perm e).neg
  · exact absurd hm (by simp)

private theorem matchOne_form {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} {reps : List T4} {x : T4}
    {h : ℕ} (hm : matchOne reps x h = true) :
    ∃ t ∈ reps, ∃ e : Equiv.Perm (Fin 4),
      vecOf v x = vecOf v t ∘ e ∨ vecOf v x = -(vecOf v t ∘ e) := by
  unfold matchOne at hm
  split at hm
  · rename_i t σ ht hσ
    have hInj := perms24_injective σ (List.mem_of_getElem? hσ)
    set e : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (permFun σ) (Finite.injective_iff_bijective.1 hInj) with he
    have hcomp : vecOf v t ∘ permFun σ = vecOf v t ∘ e := by
      rw [he, Equiv.coe_ofBijective]
    refine ⟨t, List.mem_of_getElem? ht, e, ?_⟩
    rw [psOK_spec hm, hcomp]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact absurd hm (by simp)

/-! ### From an obtuse superbase to a survivor -/

private def enc (y : Fin 4 → ℤ) : Q4 :=
  ((y 0 + 4).toNat, (y 1 + 4).toNat, (y 2 + 4).toNat, (y 3 + 4).toNat)

private def Repr (q : Q4) (y : Fin 4 → ℤ) (c : ℤ) : Prop := ∀ k : Fin 4, (qget q k.val : ℤ) = y k + c

private theorem repr_enc {y : Fin 4 → ℤ} (hLo : ∀ k, -4 ≤ y k) : Repr (enc y) y 4 := by
  intro k
  have := hLo k
  fin_cases k <;> simp [enc, qget] at this ⊢ <;> omega

private theorem repr_add {a b : Q4} {y z : Fin 4 → ℤ} {c d : ℤ} (ha : Repr a y c)
    (hb : Repr b z d) : Repr (addQ a b) (y + z) (c + d) := by
  intro k
  have h1 := ha k
  have h2 := hb k
  fin_cases k <;> simp [addQ, qget] at h1 h2 ⊢ <;> omega

private theorem decQ_of_repr {q : Q4} {y : Fin 4 → ℤ} (h : Repr q y 4) : decQ q = y := by
  funext k
  simp [decQ, h k]

private theorem edgeOK_of_repr {E : Fin 6 → Bool} {es : List (ℕ × ℕ)} {q : Q4} {y : Fin 4 → ℤ}
    {c : ℤ} (hq : Repr q y c)
    (hEs : ∀ e ∈ es, ∃ m, E m = true ∧ (sbFst m).val = e.1 ∧ (sbSnd m).val = e.2)
    (hy : ∀ m, E m = true → coordDiff y m ^ 2 ≤ 1) : edgeOK es q = true := by
  refine List.all_eq_true.2 fun e he => ?_
  obtain ⟨m, hm, h1, h2⟩ := hEs e he
  have hd := hy m hm
  have hb : -1 ≤ coordDiff y m ∧ coordDiff y m ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hf := hq (sbFst m)
  have hs := hq (sbSnd m)
  rw [h1] at hf
  rw [h2] at hs
  simp only [coordDiff] at hb
  simp only [nearB, Bool.and_eq_true, Nat.ble_eq]
  omega

private theorem oddQ_of_repr {q : Q4} {y : Fin 4 → ℤ} {c : ℤ} (hq : Repr q y c) (hc : 2 ∣ c)
    (h0 : y 0 = 0) (hOdd : ∃ i, y i % 2 = 1) : oddQ q = true := by
  obtain ⟨i, hi⟩ := hOdd
  obtain ⟨c', rfl⟩ := hc
  have h := hq i
  simp only [oddQ, Bool.or_eq_true, beq_iff_eq]
  fin_cases i
  · simp only [Fin.zero_eta] at hi
    rw [h0] at hi
    norm_num at hi
  · left; left
    simp [qget] at h hi
    omega
  · left; right
    simp [qget] at h hi
    omega
  · right
    simp [qget] at h hi
    omega

private theorem enc_mem_cands {y : Fin 4 → ℤ} (h0 : y 0 = 0)
    (hB : ∀ k, -4 ≤ y k ∧ y k ≤ 4) : enc y ∈ cands := by
  have h1 := hB 1
  have h2 := hB 2
  have h3 := hB 3
  simp only [cands, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨(y 1 + 4).toNat, by omega, (y 2 + 4).toNat, by omega, (y 3 + 4).toNat, by omega, ?_⟩
  simp [enc, h0]

private theorem mem_survivors {es : List (ℕ × ℕ)} {R : List Q4} {A B C : Q4} (hA : A ∈ R)
    (hB : B ∈ R) (hC : C ∈ R) (hoA : oddQ A = true) (hoB : oddQ B = true) (hoC : oddQ C = true)
    (hAB : goodQ es (addQ A B) = true) (hAC : goodQ es (addQ A C) = true)
    (hBC : goodQ es (addQ B C) = true) (hABC : goodQ es (addQ (addQ A B) C) = true) :
    (A, B, C, fourthQ A B C) ∈ survivors es R := by
  simp only [survivors, List.mem_flatMap]
  refine ⟨A, hA, ?_⟩
  rw [hoA, Bool.cond_true]
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true]
  exact ⟨B, ⟨hB, hoB, hAB⟩, C, ⟨hC, ⟨⟨⟨hoC, hAC⟩, hBC⟩, hABC⟩⟩, rfl⟩

private theorem exists_coords {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hw : IsSuperbase L w)
    (k : Fin 4) : ∃ y : Fin 4 → ℤ, sellingComb v y = w k ∧ y 0 = 0 := by
  have hwk : w k ∈ L := by rw [← hw.2]; exact subset_span ⟨k, rfl⟩
  obtain ⟨x, hx⟩ := sellingComb_eq_of_mem hv hwk
  exact ⟨fun i => x i - x 0, by rw [sellingComb_sub_const hv.1, hx], by simp⟩

/-- **Soundness of the checker.** If the three kernel checks pass for an edge list `es` describing
the Selling graph of `v`, every obtuse superbase of the lattice is in the Delone class of `v`. -/
private theorem reach_of_check (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w)
    (es : List (ℕ × ℕ)) (R : List Q4) (reps : List (T4 × ℕ × ℕ × ℕ)) (hints : List ℕ)
    (hEs1 : ∀ m, sellingGraph v m = true → ((sbFst m).val, (sbSnd m).val) ∈ es)
    (hEs2 : ∀ e ∈ es, ∃ m, sellingGraph v m = true ∧ (sbFst m).val = e.1 ∧ (sbSnd m).val = e.2)
    (hBound : ∀ y : Fin 4 → ℤ, y 0 = 0 → (∀ m, sellingGraph v m = true → coordDiff y m ^ 2 ≤ 1) →
      ∀ k, -4 ≤ y k ∧ y k ≤ 4)
    (hR : (cands.filter (edgeOK es) == R) = true) (hReps : repChk es [baseT] reps = true)
    (hHints : matchAll (baseT :: reps.map Prod.fst) (survivors es R) hints = true) :
    DeloneReach v w ∧ ∃ t ∈ baseT :: reps.map Prod.fst, ∃ e : Equiv.Perm (Fin 4),
      w = vecOf v t ∘ e ∨ w = -(vecOf v t ∘ e) := by
  obtain ⟨y₀, hy₀, hy₀0⟩ := exists_coords hv hw 0
  obtain ⟨y₁, hy₁, hy₁0⟩ := exists_coords hv hw 1
  obtain ⟨y₂, hy₂, hy₂0⟩ := exists_coords hv hw 2
  have hBool : ∀ (a₀ a₁ a₂ : ℤ), (a₀ = 0 ∨ a₀ = 1) → (a₁ = 0 ∨ a₁ = 1) → (a₂ = 0 ∨ a₂ = 1) →
      ∀ i, (![a₀, a₁, a₂, 0] : Fin 4 → ℤ) i = 0 ∨ (![a₀, a₁, a₂, 0] : Fin 4 → ℤ) i = 1 := by
    intro a₀ a₁ a₂ h₀ h₁ h₂ i
    fin_cases i <;> simp [h₀, h₁, h₂]
  have hComb : ∀ a₀ a₁ a₂ : ℤ, sellingComb w ![a₀, a₁, a₂, 0] =
      (a₀ : ℝ) • w 0 + (a₁ : ℝ) • w 1 + (a₂ : ℝ) • w 2 := by
    intro a₀ a₁ a₂
    simp [sellingComb, Fin.sum_univ_four]
  have facts := fun (y : Fin 4 → ℤ) (a₀ a₁ a₂ : ℤ) h₀ h₁ h₂ (hne : a₀ = 1 ∨ a₁ = 1 ∨ a₂ = 1)
      (hEq : sellingComb v y = sellingComb w ![a₀, a₁, a₂, 0]) =>
    subset_sum_facts b hv hObt hw hwObt y _ (hBool a₀ a₁ a₂ h₀ h₁ h₂)
      (by
        rcases hne with h | h | h
        · exact ⟨0, 3, by simp [h]⟩
        · exact ⟨1, 3, by simp [h]⟩
        · exact ⟨2, 3, by simp [h]⟩) hEq
  have f₀ := facts y₀ 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hComb, hy₀]; simp)
  have f₁ := facts y₁ 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hComb, hy₁]; simp)
  have f₂ := facts y₂ 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hComb, hy₂]; simp)
  have f₀₁ := facts (y₀ + y₁) 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hComb, sellingComb_add, hy₀, hy₁]; simp)
  have f₀₂ := facts (y₀ + y₂) 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hComb, sellingComb_add, hy₀, hy₂]; simp)
  have f₁₂ := facts (y₁ + y₂) 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hComb, sellingComb_add, hy₁, hy₂]; simp)
  have f₀₁₂ := facts (y₀ + y₁ + y₂) 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hComb, sellingComb_add, sellingComb_add, hy₀, hy₁, hy₂]; simp)
  have hB₀ := hBound y₀ hy₀0 f₀.1
  have hB₁ := hBound y₁ hy₁0 f₁.1
  have hB₂ := hBound y₂ hy₂0 f₂.1
  have rA := repr_enc fun k => (hB₀ k).1
  have rB := repr_enc fun k => (hB₁ k).1
  have rC := repr_enc fun k => (hB₂ k).1
  have hRe : cands.filter (edgeOK es) = R := beq_iff_eq.1 hR
  have memR : ∀ y : Fin 4 → ℤ, y 0 = 0 → (∀ k, -4 ≤ y k ∧ y k ≤ 4) →
      (∀ m, sellingGraph v m = true → coordDiff y m ^ 2 ≤ 1) → enc y ∈ R := by
    intro y h0 hb hy
    rw [← hRe, List.mem_filter]
    exact ⟨enc_mem_cands h0 hb, edgeOK_of_repr (repr_enc fun k => (hb k).1) hEs2 hy⟩
  have two4 : (2 : ℤ) ∣ 4 := ⟨2, by norm_num⟩
  have two8 : (2 : ℤ) ∣ 4 + 4 := ⟨4, by norm_num⟩
  have two12 : (2 : ℤ) ∣ 4 + 4 + 4 := ⟨6, by norm_num⟩
  have good : ∀ {q : Q4} {y : Fin 4 → ℤ} {c : ℤ}, Repr q y c → 2 ∣ c → y 0 = 0 →
      ((∀ m, sellingGraph v m = true → coordDiff y m ^ 2 ≤ 1) ∧ ∃ i, y i % 2 = 1) →
      goodQ es q = true := by
    intro q y c hq hc h0 hf
    simp only [goodQ, Bool.and_eq_true]
    exact ⟨edgeOK_of_repr hq hEs2 hf.1, oddQ_of_repr hq hc h0 hf.2⟩
  have hMem := mem_survivors (es := es) (memR y₀ hy₀0 hB₀ f₀.1) (memR y₁ hy₁0 hB₁ f₁.1)
    (memR y₂ hy₂0 hB₂ f₂.1) (oddQ_of_repr rA two4 hy₀0 f₀.2) (oddQ_of_repr rB two4 hy₁0 f₁.2)
    (oddQ_of_repr rC two4 hy₂0 f₂.2)
    (good (repr_add rA rB) two8 (by simp [hy₀0, hy₁0]) f₀₁)
    (good (repr_add rA rC) two8 (by simp [hy₀0, hy₂0]) f₀₂)
    (good (repr_add rB rC) two8 (by simp [hy₁0, hy₂0]) f₁₂)
    (good (repr_add (repr_add rA rB) rC) two12 (by simp [hy₀0, hy₁0, hy₂0]) f₀₁₂)
  obtain ⟨h, hh⟩ := matchAll_sound _ _ hHints _ hMem
  have hBase : vecOf v baseT = v := vecOf_baseT hv.1
  have hRepsAll := repChk_sound hv.1 hEs1 reps [baseT]
    (fun t ht => by rw [List.mem_singleton.1 ht, hBase]; exact DeloneReach.refl) hReps
  have hReach := matchOne_sound hRepsAll hh
  obtain ⟨t, ht, e, he⟩ := matchOne_form (v := v) hh
  set u := vecOf v (enc y₀, enc y₁, enc y₂, fourthQ (enc y₀) (enc y₁) (enc y₂)) with hu
  have hu0 : u 0 = w 0 := by
    rw [hu, ← hy₀]
    change sellingComb v (decQ (enc y₀)) = _
    rw [decQ_of_repr rA]
  have hu1 : u 1 = w 1 := by
    rw [hu, ← hy₁]
    change sellingComb v (decQ (enc y₁)) = _
    rw [decQ_of_repr rB]
  have hu2 : u 2 = w 2 := by
    rw [hu, ← hy₂]
    change sellingComb v (decQ (enc y₂)) = _
    rw [decQ_of_repr rC]
  have huSum := (hReach.isSuperbase_isObtuse hv hObt).1.1
  have hwSum := hw.1
  simp only [Fin.sum_univ_four] at huSum hwSum
  have hu3 : u 3 = w 3 := by
    rw [hu0, hu1, hu2] at huSum
    have h1 := eq_neg_of_add_eq_zero_right huSum
    have h2 := eq_neg_of_add_eq_zero_right hwSum
    rw [h1, h2]
  have huw : u = w := by
    funext k
    fin_cases k
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
  rw [← huw]
  exact ⟨hReach, t, ht, e, he⟩

/-! ### Data for the six representative Selling graphs (generated, checked by the kernel) -/

private theorem sq_bounds {d : ℤ} (h : d ^ 2 ≤ 1) : -1 ≤ d ∧ d ≤ 1 := ⟨by nlinarith, by nlinarith⟩

/-! Graph 0: K₄; 15 admissible rows, 1 listed superbase up to sign and permutation, 48 survivors. -/

private def es0 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def rows0 : List Q4 :=
  [(4, 3, 3, 3), (4, 3, 3, 4), (4, 3, 4, 3), (4, 3, 4, 4), (4, 4, 3, 3), (4, 4, 3, 4),
    (4, 4, 4, 3), (4, 4, 4, 4), (4, 4, 4, 5), (4, 4, 5, 4), (4, 4, 5, 5), (4, 5, 4, 4),
    (4, 5, 4, 5), (4, 5, 5, 4), (4, 5, 5, 5)]

private def reps0 : List (T4 × ℕ × ℕ × ℕ) := []

private def hints0 : List ℕ :=
  [5, 4, 3, 2, 1, 0, 33, 32, 35, 34, 30, 31, 39, 38, 41, 40, 36, 37, 45, 44, 47, 46, 42, 43,
    19, 18, 22, 23, 20, 21, 13, 12, 16, 17, 14, 15, 7, 6, 10, 11, 8, 9, 24, 25, 26, 27, 28, 29]

private theorem chk0a : (cands.filter (edgeOK es0) == rows0) = true := by decide +kernel

private theorem chk0b : repChk es0 [baseT] reps0 = true := by decide +kernel

private theorem chk0c :
    matchAll (baseT :: reps0.map Prod.fst) (survivors es0 rows0) hints0 = true := by
  decide +kernel

private theorem bound0 (y : Fin 4 → ℤ) (h0 : y 0 = 0)
    (hE : ∀ m, sellingGraphRep 0 m = true → coordDiff y m ^ 2 ≤ 1) :
    ∀ k, -4 ≤ y k ∧ y k ≤ 4 := by
  have g0 := sq_bounds (hE 0 (by decide))
  change -1 ≤ y 0 - y 1 ∧ y 0 - y 1 ≤ 1 at g0
  have g1 := sq_bounds (hE 1 (by decide))
  change -1 ≤ y 0 - y 2 ∧ y 0 - y 2 ≤ 1 at g1
  have g2 := sq_bounds (hE 2 (by decide))
  change -1 ≤ y 0 - y 3 ∧ y 0 - y 3 ≤ 1 at g2
  have g3 := sq_bounds (hE 3 (by decide))
  change -1 ≤ y 1 - y 2 ∧ y 1 - y 2 ≤ 1 at g3
  have g4 := sq_bounds (hE 4 (by decide))
  change -1 ≤ y 1 - y 3 ∧ y 1 - y 3 ≤ 1 at g4
  have g5 := sq_bounds (hE 5 (by decide))
  change -1 ≤ y 2 - y 3 ∧ y 2 - y 3 ≤ 1 at g5
  intro k
  fin_cases k <;> simp <;> omega

/-! Graph 1: K₄ minus an edge; 17 admissible rows, 2 listed superbases up to sign and permutation, 96 survivors. -/

private def es1 : List (ℕ × ℕ) := [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def rows1 : List Q4 :=
  [(4, 2, 3, 3), (4, 3, 3, 3), (4, 3, 3, 4), (4, 3, 4, 3), (4, 3, 4, 4), (4, 4, 3, 3),
    (4, 4, 3, 4), (4, 4, 4, 3), (4, 4, 4, 4), (4, 4, 4, 5), (4, 4, 5, 4), (4, 4, 5, 5),
    (4, 5, 4, 4), (4, 5, 4, 5), (4, 5, 5, 4), (4, 5, 5, 5), (4, 6, 5, 5)]

private def reps1 : List (T4 × ℕ × ℕ × ℕ) :=
  [(((4, 5, 5, 5), (4, 5, 4, 4), (4, 3, 4, 3), (4, 3, 3, 4)), 0, 0, 1)]

private def hints1 : List ℕ :=
  [72, 73, 5, 4, 3, 2, 1, 0, 74, 75, 76, 77, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60,
    78, 79, 33, 32, 35, 34, 80, 81, 82, 83, 30, 31, 39, 38, 41, 40, 36, 37, 45, 44, 47, 46, 42,
    43, 19, 18, 22, 23, 20, 21, 13, 12, 16, 17, 14, 15, 7, 6, 59, 58, 57, 56, 10, 11, 8, 9, 55,
    54, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 53, 52, 51, 50, 24, 25, 26, 27, 28, 29,
    49, 48]

private theorem chk1a : (cands.filter (edgeOK es1) == rows1) = true := by decide +kernel

private theorem chk1b : repChk es1 [baseT] reps1 = true := by decide +kernel

private theorem chk1c :
    matchAll (baseT :: reps1.map Prod.fst) (survivors es1 rows1) hints1 = true := by
  decide +kernel

private theorem bound1 (y : Fin 4 → ℤ) (h0 : y 0 = 0)
    (hE : ∀ m, sellingGraphRep 1 m = true → coordDiff y m ^ 2 ≤ 1) :
    ∀ k, -4 ≤ y k ∧ y k ≤ 4 := by
  have g1 := sq_bounds (hE 1 (by decide))
  change -1 ≤ y 0 - y 2 ∧ y 0 - y 2 ≤ 1 at g1
  have g2 := sq_bounds (hE 2 (by decide))
  change -1 ≤ y 0 - y 3 ∧ y 0 - y 3 ≤ 1 at g2
  have g3 := sq_bounds (hE 3 (by decide))
  change -1 ≤ y 1 - y 2 ∧ y 1 - y 2 ≤ 1 at g3
  have g4 := sq_bounds (hE 4 (by decide))
  change -1 ≤ y 1 - y 3 ∧ y 1 - y 3 ≤ 1 at g4
  have g5 := sq_bounds (hE 5 (by decide))
  change -1 ≤ y 2 - y 3 ∧ y 2 - y 3 ≤ 1 at g5
  intro k
  fin_cases k <;> simp <;> omega

/-! Graph 2: four-cycle; 19 admissible rows, 3 listed superbases up to sign and permutation, 144 survivors. -/

private def es2 : List (ℕ × ℕ) := [(0, 2), (0, 3), (1, 2), (1, 3)]

private def rows2 : List Q4 :=
  [(4, 2, 3, 3), (4, 3, 3, 3), (4, 3, 3, 4), (4, 3, 4, 3), (4, 3, 4, 4), (4, 4, 3, 3),
    (4, 4, 3, 4), (4, 4, 3, 5), (4, 4, 4, 3), (4, 4, 4, 4), (4, 4, 4, 5), (4, 4, 5, 3),
    (4, 4, 5, 4), (4, 4, 5, 5), (4, 5, 4, 4), (4, 5, 4, 5), (4, 5, 5, 4), (4, 5, 5, 5),
    (4, 6, 5, 5)]

private def reps2 : List (T4 × ℕ × ℕ × ℕ) :=
  [(((4, 5, 5, 5), (4, 5, 4, 4), (4, 3, 4, 3), (4, 3, 3, 4)), 0, 0, 1),
    (((4, 3, 4, 3), (4, 5, 5, 4), (4, 4, 3, 4), (4, 4, 4, 5)), 0, 2, 3)]

private def hints2 : List ℕ :=
  [72, 73, 5, 4, 3, 2, 1, 0, 74, 75, 76, 77, 71, 70, 131, 130, 129, 128, 69, 68, 127, 126, 67,
    66, 65, 64, 99, 98, 101, 100, 63, 62, 96, 97, 61, 60, 78, 79, 33, 32, 35, 34, 80, 81, 82,
    83, 30, 31, 109, 108, 39, 38, 41, 40, 112, 113, 110, 111, 36, 37, 141, 140, 45, 44, 47, 46,
    143, 142, 138, 139, 42, 43, 19, 18, 115, 114, 118, 119, 22, 23, 20, 21, 116, 117, 13, 12,
    135, 134, 137, 136, 16, 17, 14, 15, 132, 133, 7, 6, 59, 58, 57, 56, 10, 11, 8, 9, 55, 54,
    84, 85, 121, 120, 86, 87, 124, 125, 122, 123, 88, 89, 90, 91, 102, 103, 92, 93, 104, 105,
    106, 107, 94, 95, 53, 52, 51, 50, 24, 25, 26, 27, 28, 29, 49, 48]

private theorem chk2a : (cands.filter (edgeOK es2) == rows2) = true := by decide +kernel

private theorem chk2b : repChk es2 [baseT] reps2 = true := by decide +kernel

private theorem chk2c :
    matchAll (baseT :: reps2.map Prod.fst) (survivors es2 rows2) hints2 = true := by
  decide +kernel

private theorem bound2 (y : Fin 4 → ℤ) (h0 : y 0 = 0)
    (hE : ∀ m, sellingGraphRep 2 m = true → coordDiff y m ^ 2 ≤ 1) :
    ∀ k, -4 ≤ y k ∧ y k ≤ 4 := by
  have g1 := sq_bounds (hE 1 (by decide))
  change -1 ≤ y 0 - y 2 ∧ y 0 - y 2 ≤ 1 at g1
  have g2 := sq_bounds (hE 2 (by decide))
  change -1 ≤ y 0 - y 3 ∧ y 0 - y 3 ≤ 1 at g2
  have g3 := sq_bounds (hE 3 (by decide))
  change -1 ≤ y 1 - y 2 ∧ y 1 - y 2 ≤ 1 at g3
  have g4 := sq_bounds (hE 4 (by decide))
  change -1 ≤ y 1 - y 3 ∧ y 1 - y 3 ≤ 1 at g4
  intro k
  fin_cases k <;> simp <;> omega

/-! Graph 3: triangle with pendant edge; 21 admissible rows, 6 listed superbases up to sign and permutation, 288 survivors. -/

private def es3 : List (ℕ × ℕ) := [(0, 3), (1, 2), (1, 3), (2, 3)]

private def rows3 : List Q4 :=
  [(4, 2, 2, 3), (4, 2, 3, 3), (4, 3, 2, 3), (4, 3, 3, 3), (4, 3, 3, 4), (4, 3, 4, 3),
    (4, 3, 4, 4), (4, 4, 3, 3), (4, 4, 3, 4), (4, 4, 4, 3), (4, 4, 4, 4), (4, 4, 4, 5),
    (4, 4, 5, 4), (4, 4, 5, 5), (4, 5, 4, 4), (4, 5, 4, 5), (4, 5, 5, 4), (4, 5, 5, 5),
    (4, 5, 6, 5), (4, 6, 5, 5), (4, 6, 6, 5)]

private def reps3 : List (T4 × ℕ × ℕ × ℕ) :=
  [(((4, 5, 5, 5), (4, 5, 4, 4), (4, 3, 4, 3), (4, 3, 3, 4)), 0, 0, 1),
    (((4, 5, 5, 5), (4, 4, 3, 3), (4, 4, 5, 4), (4, 3, 3, 4)), 0, 0, 2),
    (((4, 3, 3, 3), (4, 6, 5, 5), (4, 4, 5, 4), (4, 3, 3, 4)), 1, 0, 3),
    (((4, 3, 3, 3), (4, 5, 4, 4), (4, 5, 6, 5), (4, 3, 3, 4)), 2, 0, 3),
    (((4, 5, 5, 5), (4, 5, 4, 4), (4, 4, 5, 4), (4, 2, 2, 3)), 3, 0, 2)]

private def hints3 : List ℕ :=
  [263, 262, 261, 260, 259, 258, 177, 176, 179, 178, 174, 175, 231, 230, 233, 232, 228, 229,
    149, 196, 197, 148, 264, 72, 73, 265, 266, 122, 123, 267, 5, 4, 147, 3, 2, 146, 120, 121,
    193, 1, 0, 192, 74, 75, 76, 125, 124, 77, 195, 194, 145, 144, 268, 269, 163, 210, 211, 162,
    71, 70, 117, 116, 166, 119, 118, 167, 212, 69, 68, 213, 67, 114, 115, 66, 214, 215, 164,
    165, 65, 64, 63, 62, 61, 60, 225, 224, 270, 78, 79, 271, 272, 33, 32, 273, 35, 34, 80, 81,
    227, 82, 83, 226, 222, 30, 31, 223, 274, 275, 107, 106, 105, 104, 103, 102, 183, 182, 276,
    132, 133, 277, 278, 39, 38, 279, 41, 40, 134, 135, 185, 136, 137, 184, 180, 36, 37, 181,
    280, 281, 45, 44, 47, 46, 42, 43, 19, 18, 22, 23, 20, 21, 257, 256, 157, 13, 12, 156, 160,
    113, 112, 161, 111, 110, 16, 17, 255, 14, 15, 254, 253, 109, 108, 252, 158, 159, 126, 127,
    128, 129, 130, 131, 251, 250, 199, 7, 6, 198, 202, 59, 58, 203, 57, 56, 10, 11, 249, 8, 9,
    248, 247, 55, 54, 246, 200, 201, 84, 85, 86, 87, 88, 89, 189, 188, 239, 238, 90, 139, 138,
    91, 237, 92, 93, 236, 191, 142, 143, 190, 140, 141, 94, 95, 186, 235, 234, 187, 245, 244,
    168, 169, 218, 219, 53, 100, 101, 52, 51, 50, 216, 24, 25, 217, 97, 96, 170, 26, 27, 171,
    28, 29, 243, 99, 98, 242, 241, 49, 48, 240, 172, 221, 220, 173, 205, 204, 208, 209, 206,
    207, 151, 150, 154, 155, 152, 153, 282, 283, 284, 285, 286, 287]

private theorem chk3a : (cands.filter (edgeOK es3) == rows3) = true := by decide +kernel

private theorem chk3b : repChk es3 [baseT] reps3 = true := by decide +kernel

private theorem chk3c :
    matchAll (baseT :: reps3.map Prod.fst) (survivors es3 rows3) hints3 = true := by
  decide +kernel

private theorem bound3 (y : Fin 4 → ℤ) (h0 : y 0 = 0)
    (hE : ∀ m, sellingGraphRep 3 m = true → coordDiff y m ^ 2 ≤ 1) :
    ∀ k, -4 ≤ y k ∧ y k ≤ 4 := by
  have g2 := sq_bounds (hE 2 (by decide))
  change -1 ≤ y 0 - y 3 ∧ y 0 - y 3 ≤ 1 at g2
  have g3 := sq_bounds (hE 3 (by decide))
  change -1 ≤ y 1 - y 2 ∧ y 1 - y 2 ≤ 1 at g3
  have g4 := sq_bounds (hE 4 (by decide))
  change -1 ≤ y 1 - y 3 ∧ y 1 - y 3 ≤ 1 at g4
  have g5 := sq_bounds (hE 5 (by decide))
  change -1 ≤ y 2 - y 3 ∧ y 2 - y 3 ≤ 1 at g5
  intro k
  fin_cases k <;> simp <;> omega

/-! Graph 4: path; 27 admissible rows, 16 listed superbases up to sign and permutation, 768 survivors. -/

private def es4 : List (ℕ × ℕ) := [(0, 3), (1, 2), (2, 3)]

private def rows4 : List Q4 :=
  [(4, 1, 2, 3), (4, 2, 2, 3), (4, 2, 3, 3), (4, 2, 3, 4), (4, 3, 2, 3), (4, 3, 3, 3),
    (4, 3, 3, 4), (4, 3, 4, 3), (4, 3, 4, 4), (4, 3, 4, 5), (4, 4, 3, 3), (4, 4, 3, 4),
    (4, 4, 4, 3), (4, 4, 4, 4), (4, 4, 4, 5), (4, 4, 5, 4), (4, 4, 5, 5), (4, 5, 4, 3),
    (4, 5, 4, 4), (4, 5, 4, 5), (4, 5, 5, 4), (4, 5, 5, 5), (4, 5, 6, 5), (4, 6, 5, 4),
    (4, 6, 5, 5), (4, 6, 6, 5), (4, 7, 6, 5)]

private def reps4 : List (T4 × ℕ × ℕ × ℕ) :=
  [(((4, 5, 5, 5), (4, 5, 4, 4), (4, 3, 4, 3), (4, 3, 3, 4)), 0, 0, 1),
    (((4, 5, 5, 5), (4, 4, 3, 3), (4, 4, 5, 4), (4, 3, 3, 4)), 0, 0, 2),
    (((4, 4, 3, 3), (4, 3, 4, 4), (4, 5, 5, 4), (4, 4, 4, 5)), 0, 1, 3),
    (((4, 3, 3, 3), (4, 6, 5, 5), (4, 4, 5, 4), (4, 3, 3, 4)), 1, 0, 3),
    (((4, 6, 5, 5), (4, 3, 4, 4), (4, 4, 4, 3), (4, 3, 3, 4)), 1, 1, 3),
    (((4, 3, 3, 3), (4, 5, 4, 4), (4, 5, 6, 5), (4, 3, 3, 4)), 2, 0, 3),
    (((4, 3, 3, 3), (4, 5, 4, 4), (4, 5, 5, 4), (4, 3, 4, 5)), 3, 1, 2),
    (((4, 5, 5, 5), (4, 5, 4, 4), (4, 4, 5, 4), (4, 2, 2, 3)), 4, 0, 2),
    (((4, 5, 4, 4), (4, 2, 3, 3), (4, 6, 6, 5), (4, 3, 3, 4)), 4, 1, 3),
    (((4, 2, 3, 3), (4, 5, 5, 5), (4, 6, 5, 4), (4, 3, 3, 4)), 5, 0, 3),
    (((4, 5, 5, 5), (4, 5, 4, 4), (4, 4, 4, 3), (4, 2, 3, 4)), 5, 1, 2),
    (((4, 4, 3, 3), (4, 3, 4, 4), (4, 6, 6, 5), (4, 3, 3, 4)), 6, 1, 3),
    (((4, 5, 5, 5), (4, 4, 3, 3), (4, 5, 5, 4), (4, 2, 3, 4)), 7, 0, 2),
    (((4, 3, 4, 4), (4, 3, 3, 3), (4, 7, 6, 5), (4, 3, 3, 4)), 9, 0, 3),
    (((4, 3, 3, 3), (4, 5, 4, 4), (4, 6, 6, 5), (4, 2, 3, 4)), 12, 1, 2)]

private def hints4 : List ℕ :=
  [709, 708, 712, 713, 710, 711, 469, 758, 759, 468, 407, 406, 612, 613, 405, 614, 615, 404,
    472, 616, 617, 473, 756, 403, 402, 757, 761, 760, 470, 471, 442, 484, 485, 443, 225, 224,
    266, 267, 439, 264, 265, 438, 227, 269, 268, 226, 481, 222, 223, 480, 483, 482, 441, 440,
    738, 519, 518, 739, 645, 644, 551, 550, 740, 549, 548, 741, 521, 647, 646, 520, 642, 547,
    546, 643, 516, 517, 742, 743, 327, 326, 329, 328, 324, 325, 724, 513, 512, 725, 682, 197,
    650, 292, 293, 651, 196, 683, 679, 408, 552, 72, 73, 553, 409, 678, 340, 341, 410, 122, 123,
    411, 554, 5, 4, 555, 195, 3, 2, 194, 648, 120, 121, 649, 721, 289, 337, 1, 0, 336, 288, 720,
    74, 75, 515, 76, 339, 125, 124, 338, 77, 514, 291, 290, 653, 556, 557, 652, 510, 193, 192,
    511, 723, 412, 413, 722, 681, 680, 452, 498, 499, 453, 692, 211, 660, 306, 307, 661, 210,
    693, 71, 70, 690, 596, 261, 375, 374, 260, 597, 691, 594, 117, 116, 595, 263, 184, 185, 262,
    214, 119, 118, 215, 662, 181, 180, 663, 377, 376, 450, 308, 69, 183, 182, 68, 309, 451, 500,
    67, 372, 114, 115, 373, 66, 501, 310, 311, 502, 664, 665, 503, 212, 258, 259, 213, 455, 599,
    598, 454, 695, 694, 65, 64, 63, 62, 61, 60, 459, 752, 753, 458, 321, 320, 673, 414, 558, 78,
    79, 559, 415, 672, 676, 586, 251, 369, 368, 250, 587, 677, 583, 151, 150, 582, 416, 33, 32,
    417, 249, 35, 34, 248, 560, 154, 155, 561, 371, 370, 80, 81, 461, 323, 82, 152, 153, 83,
    322, 460, 750, 318, 366, 30, 31, 367, 319, 751, 755, 562, 563, 754, 456, 247, 246, 457, 418,
    585, 584, 419, 674, 675, 354, 355, 356, 357, 358, 359, 635, 634, 580, 107, 106, 581, 577,
    145, 144, 576, 148, 149, 105, 104, 633, 146, 147, 632, 631, 103, 102, 630, 579, 578, 231,
    230, 420, 132, 133, 421, 422, 39, 38, 423, 41, 40, 134, 135, 233, 136, 137, 232, 228, 36,
    37, 229, 424, 425, 545, 544, 257, 190, 191, 256, 255, 45, 44, 254, 47, 46, 187, 186, 543,
    189, 188, 542, 541, 42, 43, 540, 253, 252, 276, 277, 564, 19, 18, 565, 566, 164, 165, 567,
    162, 163, 22, 23, 278, 20, 21, 279, 280, 167, 166, 281, 568, 569, 401, 400, 205, 13, 12,
    204, 208, 113, 112, 209, 111, 110, 16, 17, 399, 14, 15, 398, 397, 109, 108, 396, 206, 207,
    602, 603, 654, 126, 127, 655, 656, 171, 170, 657, 128, 129, 173, 172, 600, 168, 169, 601,
    605, 130, 131, 604, 658, 659, 383, 382, 381, 380, 379, 378, 699, 698, 395, 608, 609, 394,
    433, 270, 271, 432, 730, 539, 538, 731, 727, 295, 343, 7, 6, 342, 294, 726, 436, 298, 59,
    177, 176, 58, 299, 437, 57, 56, 346, 347, 537, 179, 178, 536, 272, 10, 11, 273, 393, 8, 9,
    392, 606, 174, 175, 607, 701, 611, 274, 344, 345, 275, 610, 700, 696, 391, 535, 55, 54, 534,
    390, 697, 296, 297, 434, 729, 728, 435, 84, 85, 86, 87, 88, 89, 718, 719, 478, 622, 623,
    479, 237, 283, 282, 236, 527, 641, 640, 526, 335, 334, 525, 90, 349, 139, 138, 348, 91, 524,
    475, 333, 92, 158, 159, 93, 332, 474, 352, 353, 639, 156, 157, 638, 239, 142, 143, 238, 286,
    161, 160, 287, 619, 140, 141, 618, 715, 621, 284, 350, 351, 285, 620, 714, 94, 95, 717, 234,
    637, 331, 330, 636, 235, 716, 477, 523, 522, 476, 704, 705, 746, 389, 388, 747, 487, 216,
    217, 486, 628, 533, 532, 629, 314, 315, 490, 53, 362, 100, 101, 363, 52, 491, 51, 50, 744,
    312, 360, 24, 25, 361, 313, 745, 625, 97, 96, 624, 218, 26, 27, 219, 531, 28, 29, 530, 387,
    99, 98, 386, 365, 364, 702, 385, 529, 49, 48, 528, 384, 703, 707, 220, 627, 317, 316, 626,
    221, 706, 749, 488, 489, 748, 301, 300, 304, 305, 302, 303, 767, 766, 493, 492, 667, 570,
    571, 666, 496, 670, 671, 497, 765, 572, 573, 764, 574, 575, 668, 669, 763, 494, 495, 762,
    464, 465, 506, 507, 504, 199, 198, 505, 202, 244, 245, 203, 462, 241, 240, 463, 243, 242,
    200, 201, 467, 509, 508, 466, 447, 446, 736, 737, 733, 426, 427, 732, 449, 593, 592, 448,
    428, 591, 590, 429, 589, 588, 430, 431, 444, 735, 734, 445, 687, 686, 689, 688, 684, 685]

private theorem chk4a : (cands.filter (edgeOK es4) == rows4) = true := by decide +kernel

private theorem chk4b : repChk es4 [baseT] reps4 = true := by decide +kernel

private theorem chk4c :
    matchAll (baseT :: reps4.map Prod.fst) (survivors es4 rows4) hints4 = true := by
  decide +kernel

private theorem bound4 (y : Fin 4 → ℤ) (h0 : y 0 = 0)
    (hE : ∀ m, sellingGraphRep 4 m = true → coordDiff y m ^ 2 ≤ 1) :
    ∀ k, -4 ≤ y k ∧ y k ≤ 4 := by
  have g2 := sq_bounds (hE 2 (by decide))
  change -1 ≤ y 0 - y 3 ∧ y 0 - y 3 ≤ 1 at g2
  have g3 := sq_bounds (hE 3 (by decide))
  change -1 ≤ y 1 - y 2 ∧ y 1 - y 2 ≤ 1 at g3
  have g5 := sq_bounds (hE 5 (by decide))
  change -1 ≤ y 2 - y 3 ∧ y 2 - y 3 ≤ 1 at g5
  intro k
  fin_cases k <;> simp <;> omega

/-! Graph 5: star; 27 admissible rows, 16 listed superbases up to sign and permutation, 768 survivors. -/

private def es5 : List (ℕ × ℕ) := [(0, 3), (1, 3), (2, 3)]

private def rows5 : List Q4 :=
  [(4, 2, 2, 3), (4, 2, 3, 3), (4, 2, 4, 3), (4, 3, 2, 3), (4, 3, 3, 3), (4, 3, 3, 4),
    (4, 3, 4, 3), (4, 3, 4, 4), (4, 3, 5, 4), (4, 4, 2, 3), (4, 4, 3, 3), (4, 4, 3, 4),
    (4, 4, 4, 3), (4, 4, 4, 4), (4, 4, 4, 5), (4, 4, 5, 4), (4, 4, 5, 5), (4, 4, 6, 5),
    (4, 5, 3, 4), (4, 5, 4, 4), (4, 5, 4, 5), (4, 5, 5, 4), (4, 5, 5, 5), (4, 5, 6, 5),
    (4, 6, 4, 5), (4, 6, 5, 5), (4, 6, 6, 5)]

private def reps5 : List (T4 × ℕ × ℕ × ℕ) :=
  [(((4, 5, 5, 5), (4, 5, 4, 4), (4, 3, 4, 3), (4, 3, 3, 4)), 0, 0, 1),
    (((4, 5, 5, 5), (4, 4, 3, 3), (4, 4, 5, 4), (4, 3, 3, 4)), 0, 0, 2),
    (((4, 4, 3, 3), (4, 3, 4, 4), (4, 4, 5, 4), (4, 5, 4, 5)), 0, 1, 2),
    (((4, 3, 3, 3), (4, 6, 5, 5), (4, 4, 5, 4), (4, 3, 3, 4)), 1, 0, 3),
    (((4, 6, 5, 5), (4, 3, 4, 4), (4, 3, 4, 3), (4, 4, 3, 4)), 1, 1, 2),
    (((4, 3, 3, 3), (4, 5, 4, 4), (4, 5, 6, 5), (4, 3, 3, 4)), 2, 0, 3),
    (((4, 5, 4, 4), (4, 4, 5, 5), (4, 4, 5, 4), (4, 3, 2, 3)), 2, 1, 2),
    (((4, 4, 5, 5), (4, 3, 3, 3), (4, 4, 5, 4), (4, 5, 3, 4)), 3, 0, 2),
    (((4, 3, 3, 3), (4, 5, 4, 4), (4, 3, 5, 4), (4, 5, 4, 5)), 3, 1, 3),
    (((4, 5, 5, 5), (4, 5, 4, 4), (4, 4, 5, 4), (4, 2, 2, 3)), 4, 0, 2),
    (((4, 5, 5, 5), (4, 5, 4, 4), (4, 2, 4, 3), (4, 4, 3, 4)), 5, 1, 3),
    (((4, 3, 4, 4), (4, 5, 5, 5), (4, 4, 5, 4), (4, 4, 2, 3)), 7, 0, 2),
    (((4, 6, 5, 5), (4, 3, 4, 4), (4, 4, 5, 4), (4, 3, 2, 3)), 10, 1, 2),
    (((4, 3, 3, 3), (4, 6, 5, 5), (4, 3, 5, 4), (4, 4, 3, 4)), 11, 0, 3),
    (((4, 5, 4, 4), (4, 5, 5, 5), (4, 3, 5, 4), (4, 3, 2, 3)), 12, 0, 1)]

private def hints5 : List ℕ :=
  [503, 502, 501, 500, 499, 498, 650, 225, 224, 651, 707, 268, 269, 706, 705, 704, 648, 265,
    264, 649, 267, 266, 227, 226, 222, 703, 702, 223, 653, 652, 545, 544, 543, 542, 541, 540,
    645, 327, 326, 644, 742, 743, 647, 359, 358, 646, 357, 356, 739, 355, 354, 738, 329, 328,
    324, 741, 740, 325, 642, 643, 197, 292, 293, 196, 504, 553, 750, 72, 73, 751, 552, 505, 675,
    434, 435, 674, 506, 677, 122, 609, 608, 123, 676, 507, 5, 4, 195, 556, 3, 392, 393, 2, 557,
    194, 120, 390, 391, 121, 611, 610, 752, 395, 394, 753, 289, 432, 606, 1, 0, 607, 433, 288,
    74, 437, 436, 75, 76, 125, 124, 77, 291, 754, 755, 290, 554, 555, 193, 672, 673, 192, 508,
    509, 211, 306, 307, 210, 71, 70, 117, 116, 214, 119, 118, 215, 308, 69, 68, 309, 67, 114,
    115, 66, 310, 311, 212, 213, 65, 64, 255, 477, 476, 254, 257, 190, 191, 256, 187, 186, 479,
    478, 63, 189, 188, 62, 61, 474, 475, 60, 252, 253, 635, 321, 320, 634, 510, 559, 744, 78,
    79, 745, 558, 511, 249, 467, 466, 248, 581, 580, 360, 150, 151, 361, 512, 251, 362, 33, 32,
    363, 250, 513, 35, 34, 633, 562, 579, 152, 153, 578, 563, 632, 746, 465, 464, 747, 80, 154,
    155, 81, 323, 82, 83, 322, 318, 463, 577, 30, 31, 576, 462, 319, 748, 364, 365, 749, 560,
    561, 631, 246, 247, 630, 514, 515, 736, 737, 685, 444, 445, 684, 427, 426, 688, 430, 431,
    689, 733, 446, 447, 732, 448, 449, 735, 428, 429, 734, 686, 687, 595, 594, 598, 599, 596,
    597, 107, 106, 366, 144, 145, 367, 413, 412, 368, 411, 410, 369, 105, 146, 147, 104, 148,
    149, 103, 409, 408, 102, 370, 371, 660, 231, 230, 661, 551, 550, 516, 691, 132, 615, 614,
    133, 690, 517, 263, 184, 185, 262, 518, 261, 372, 39, 38, 373, 260, 519, 694, 424, 425, 695,
    374, 421, 420, 375, 41, 40, 134, 181, 180, 135, 617, 616, 662, 549, 612, 183, 182, 613, 548,
    663, 233, 136, 137, 232, 228, 547, 36, 423, 422, 37, 546, 229, 664, 376, 377, 665, 692, 259,
    258, 693, 520, 521, 45, 44, 47, 46, 42, 43, 19, 18, 22, 23, 20, 21, 497, 496, 717, 282, 283,
    716, 641, 353, 352, 640, 205, 570, 13, 398, 399, 12, 571, 204, 208, 113, 112, 209, 639, 572,
    589, 158, 159, 588, 573, 638, 592, 593, 111, 156, 157, 110, 16, 17, 351, 396, 397, 350, 719,
    401, 400, 718, 495, 284, 349, 14, 15, 348, 285, 494, 286, 161, 160, 287, 493, 714, 109, 590,
    591, 108, 715, 492, 574, 575, 637, 206, 207, 636, 347, 346, 126, 384, 385, 127, 173, 172,
    128, 171, 170, 129, 345, 386, 387, 344, 388, 389, 343, 169, 168, 342, 130, 131, 621, 620,
    623, 622, 618, 619, 711, 710, 758, 405, 404, 759, 473, 472, 756, 471, 470, 757, 713, 407,
    406, 712, 402, 403, 708, 469, 468, 709, 761, 760, 491, 490, 654, 271, 270, 655, 537, 536,
    725, 341, 340, 724, 295, 438, 600, 7, 6, 601, 439, 294, 298, 59, 58, 299, 57, 179, 178, 56,
    723, 440, 441, 722, 656, 539, 602, 177, 176, 603, 538, 657, 10, 11, 489, 274, 339, 8, 9,
    338, 275, 488, 337, 175, 174, 336, 604, 605, 272, 442, 443, 273, 487, 534, 721, 55, 54, 720,
    535, 486, 658, 296, 297, 659, 277, 276, 84, 451, 450, 85, 86, 164, 165, 87, 454, 455, 162,
    163, 280, 167, 166, 281, 278, 452, 453, 279, 88, 89, 237, 236, 335, 334, 90, 139, 138, 91,
    333, 92, 93, 332, 239, 142, 143, 238, 140, 141, 94, 95, 234, 331, 330, 235, 485, 484, 216,
    697, 696, 217, 531, 530, 314, 731, 730, 315, 53, 100, 101, 52, 51, 460, 461, 50, 312, 457,
    583, 24, 25, 582, 456, 313, 729, 418, 419, 728, 586, 587, 97, 415, 414, 96, 218, 533, 26,
    417, 416, 27, 532, 219, 28, 29, 483, 700, 99, 584, 585, 98, 701, 482, 698, 459, 458, 699,
    481, 528, 727, 49, 48, 726, 529, 480, 220, 317, 316, 221, 667, 666, 301, 764, 765, 300, 304,
    305, 762, 378, 379, 763, 380, 381, 670, 382, 383, 671, 767, 766, 668, 302, 303, 669, 564,
    565, 566, 567, 568, 569, 628, 629, 199, 678, 679, 198, 202, 203, 242, 243, 625, 240, 241,
    624, 680, 681, 682, 245, 244, 683, 627, 200, 201, 626, 522, 523, 524, 525, 526, 527]

private theorem chk5a : (cands.filter (edgeOK es5) == rows5) = true := by decide +kernel

private theorem chk5b : repChk es5 [baseT] reps5 = true := by decide +kernel

private theorem chk5c :
    matchAll (baseT :: reps5.map Prod.fst) (survivors es5 rows5) hints5 = true := by
  decide +kernel

private theorem bound5 (y : Fin 4 → ℤ) (h0 : y 0 = 0)
    (hE : ∀ m, sellingGraphRep 5 m = true → coordDiff y m ^ 2 ≤ 1) :
    ∀ k, -4 ≤ y k ∧ y k ≤ 4 := by
  have g2 := sq_bounds (hE 2 (by decide))
  change -1 ≤ y 0 - y 3 ∧ y 0 - y 3 ≤ 1 at g2
  have g4 := sq_bounds (hE 4 (by decide))
  change -1 ≤ y 1 - y 3 ∧ y 1 - y 3 ≤ 1 at g4
  have g5 := sq_bounds (hE 5 (by decide))
  change -1 ≤ y 2 - y 3 ∧ y 2 - y 3 ≤ 1 at g5
  intro k
  fin_cases k <;> simp <;> omega
/-! ### The table of obtuse superbases -/

/-- **The obtuse superbases of each Selling graph, in Selling coordinates.** For the representative
graph `r` (`sellingGraphRep r`: `K₄`, `K₄` minus an edge, four-cycle, triangle with pendant edge,
path, star), entry `x` of `superbaseTable r` stands for the family `k ↦ Σᵢ x k i • vᵢ`. Up to
permutation and global sign these are the `1, 2, 3, 6, 16, 16` obtuse superbases of a lattice whose
obtuse superbase `v` has that Selling graph; the first entry is `v` itself. -/
def superbaseTable : Fin 6 → List (Fin 4 → Fin 4 → ℤ)
  | 0 => [![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]]
  | 1 => [![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]]]
  | 2 => [![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]],
      ![![0, -1, 0, -1], ![0, 1, 1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]]
  | 3 => [![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]],
      ![![0, 1, 1, 1], ![0, 0, -1, -1], ![0, 0, 1, 0], ![0, -1, -1, 0]],
      ![![0, -1, -1, -1], ![0, 2, 1, 1], ![0, 0, 1, 0], ![0, -1, -1, 0]],
      ![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 1, 2, 1], ![0, -1, -1, 0]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, -2, -2, -1]]]
  | 4 => [![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]],
      ![![0, 1, 1, 1], ![0, 0, -1, -1], ![0, 0, 1, 0], ![0, -1, -1, 0]],
      ![![0, 0, -1, -1], ![0, -1, 0, 0], ![0, 1, 1, 0], ![0, 0, 0, 1]],
      ![![0, -1, -1, -1], ![0, 2, 1, 1], ![0, 0, 1, 0], ![0, -1, -1, 0]],
      ![![0, 2, 1, 1], ![0, -1, 0, 0], ![0, 0, 0, -1], ![0, -1, -1, 0]],
      ![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 1, 2, 1], ![0, -1, -1, 0]],
      ![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 1, 1, 0], ![0, -1, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, -2, -2, -1]],
      ![![0, 1, 0, 0], ![0, -2, -1, -1], ![0, 2, 2, 1], ![0, -1, -1, 0]],
      ![![0, -2, -1, -1], ![0, 1, 1, 1], ![0, 2, 1, 0], ![0, -1, -1, 0]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 0, -1], ![0, -2, -1, 0]],
      ![![0, 0, -1, -1], ![0, -1, 0, 0], ![0, 2, 2, 1], ![0, -1, -1, 0]],
      ![![0, 1, 1, 1], ![0, 0, -1, -1], ![0, 1, 1, 0], ![0, -2, -1, 0]],
      ![![0, -1, 0, 0], ![0, -1, -1, -1], ![0, 3, 2, 1], ![0, -1, -1, 0]],
      ![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 2, 2, 1], ![0, -2, -1, 0]]]
  | _ => [![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]],
      ![![0, 1, 1, 1], ![0, 0, -1, -1], ![0, 0, 1, 0], ![0, -1, -1, 0]],
      ![![0, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 1]],
      ![![0, -1, -1, -1], ![0, 2, 1, 1], ![0, 0, 1, 0], ![0, -1, -1, 0]],
      ![![0, 2, 1, 1], ![0, -1, 0, 0], ![0, -1, 0, -1], ![0, 0, -1, 0]],
      ![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 1, 2, 1], ![0, -1, -1, 0]],
      ![![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 0], ![0, -1, -2, -1]],
      ![![0, 0, 1, 1], ![0, -1, -1, -1], ![0, 0, 1, 0], ![0, 1, -1, 0]],
      ![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, -1, 1, 0], ![0, 1, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, -2, -2, -1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -2, 0, -1], ![0, 0, -1, 0]],
      ![![0, -1, 0, 0], ![0, 1, 1, 1], ![0, 0, 1, 0], ![0, 0, -2, -1]],
      ![![0, 2, 1, 1], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, -1, -2, -1]],
      ![![0, -1, -1, -1], ![0, 2, 1, 1], ![0, -1, 1, 0], ![0, 0, -1, 0]],
      ![![0, 1, 0, 0], ![0, 1, 1, 1], ![0, -1, 1, 0], ![0, -1, -2, -1]]]

/-- The coded superbases listed by the checker for graph `r`. -/
private def repList : Fin 6 → List T4
  | 0 => baseT :: reps0.map Prod.fst
  | 1 => baseT :: reps1.map Prod.fst
  | 2 => baseT :: reps2.map Prod.fst
  | 3 => baseT :: reps3.map Prod.fst
  | 4 => baseT :: reps4.map Prod.fst
  | _ => baseT :: reps5.map Prod.fst

private theorem repList_decT : ∀ r : Fin 6, (repList r).map decT = superbaseTable r := by
  decide +kernel

/-! ### Main results -/

private theorem check_of_sellingGraph_eq
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) (r : Fin 6)
    (hr : sellingGraph v = sellingGraphRep r) :
    DeloneReach v w ∧ ∃ t ∈ repList r, ∃ e : Equiv.Perm (Fin 4),
      w = vecOf v t ∘ e ∨ w = -(vecOf v t ∘ e) := by
  have hTr : ∀ (y : Fin 4 → ℤ), (∀ m, sellingGraph v m = true → coordDiff y m ^ 2 ≤ 1) →
      ∀ m, sellingGraphRep r m = true → coordDiff y m ^ 2 ≤ 1 :=
    fun y hy m hm => hy m (by rw [hr]; exact hm)
  fin_cases r
  · exact reach_of_check b hv hObt hw hwObt es0 rows0 reps0 hints0 (by rw [hr]; decide)
      (by rw [hr]; decide) (fun y h0 hy => bound0 y h0 (hTr y hy)) chk0a chk0b chk0c
  · exact reach_of_check b hv hObt hw hwObt es1 rows1 reps1 hints1 (by rw [hr]; decide)
      (by rw [hr]; decide) (fun y h0 hy => bound1 y h0 (hTr y hy)) chk1a chk1b chk1c
  · exact reach_of_check b hv hObt hw hwObt es2 rows2 reps2 hints2 (by rw [hr]; decide)
      (by rw [hr]; decide) (fun y h0 hy => bound2 y h0 (hTr y hy)) chk2a chk2b chk2c
  · exact reach_of_check b hv hObt hw hwObt es3 rows3 reps3 hints3 (by rw [hr]; decide)
      (by rw [hr]; decide) (fun y h0 hy => bound3 y h0 (hTr y hy)) chk3a chk3b chk3c
  · exact reach_of_check b hv hObt hw hwObt es4 rows4 reps4 hints4 (by rw [hr]; decide)
      (by rw [hr]; decide) (fun y h0 hy => bound4 y h0 (hTr y hy)) chk4a chk4b chk4c
  · exact reach_of_check b hv hObt hw hwObt es5 rows5 reps5 hints5 (by rw [hr]; decide)
      (by rw [hr]; decide) (fun y h0 hy => bound5 y h0 (hTr y hy)) chk5a chk5b chk5c

private theorem deloneReach_of_sellingGraph_eq
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) (r : Fin 6)
    (hr : sellingGraph v = sellingGraphRep r) : DeloneReach v w :=
  (check_of_sellingGraph_eq b hv hObt hw hwObt r hr).1

/-- Every listed superbase is reachable from `v` by Delone moves. -/
private theorem repList_reach {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ k, v k = 0)
    (r : Fin 6) (hr : sellingGraph v = sellingGraphRep r) :
    ∀ t ∈ repList r, DeloneReach v (vecOf v t) := by
  have hBase : ∀ t ∈ [baseT], DeloneReach v (vecOf v t) := fun t ht => by
    rw [List.mem_singleton.1 ht, vecOf_baseT hSum]
    exact DeloneReach.refl
  fin_cases r
  · exact repChk_sound hSum (by rw [hr]; decide) reps0 [baseT] hBase chk0b
  · exact repChk_sound hSum (by rw [hr]; decide) reps1 [baseT] hBase chk1b
  · exact repChk_sound hSum (by rw [hr]; decide) reps2 [baseT] hBase chk2b
  · exact repChk_sound hSum (by rw [hr]; decide) reps3 [baseT] hBase chk3b
  · exact repChk_sound hSum (by rw [hr]; decide) reps4 [baseT] hBase chk4b
  · exact repChk_sound hSum (by rw [hr]; decide) reps5 [baseT] hBase chk5b

/-- **Every obtuse superbase arises by Delone moves.** If `v` and `w` are obtuse superbases of the
same lattice in `ℝ³`, then `w` is obtained from `v` by finitely many Delone moves (Selling moves at
pairs with vanishing Selling parameter), permutations and sign changes. -/
theorem obtuse_superbase_deloneReach
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) :
    DeloneReach v w := by
  obtain ⟨σ, r, hv', hObt', hr⟩ := obtuse_superbase_selling_graph_cases b hv hObt
  exact (DeloneReach.refl.perm σ).trans (deloneReach_of_sellingGraph_eq b hv' hObt' hw hwObt r hr)

/-- **The obtuse superbases of a lattice form one Delone class.** For an obtuse superbase `v` of
`L`, a family `w` is an obtuse superbase of `L` if and only if it is reachable from `v` by Delone
moves, permutations and sign changes. -/
theorem obtuse_superbase_iff_deloneReach
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) :
    (IsSuperbase (span ℤ (Set.range b)) w ∧ IsObtuseSuperbase w) ↔ DeloneReach v w :=
  ⟨fun h => obtuse_superbase_deloneReach b hv hObt h.1 h.2,
    fun h => h.isSuperbase_isObtuse hv hObt⟩

/-- **Lattice isometries act within the Delone class.** Every linear isometry of `ℝ³` that maps the
lattice onto itself carries an obtuse superbase `v` to a member of the Delone class of `v`. -/
theorem lattice_isometry_deloneReach
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hInto : ∀ x ∈ span ℤ (Set.range b), f x ∈ span ℤ (Set.range b))
    (hOnto : ∀ y ∈ span ℤ (Set.range b), ∃ x ∈ span ℤ (Set.range b), f x = y) :
    DeloneReach v (f ∘ v) := by
  obtain ⟨h1, h2⟩ := hv.map_isometry hObt f hInto hOnto
  exact obtuse_superbase_deloneReach b hv hObt h1 h2

/-- **The obtuse superbases of a lattice, listed.** If `v` is an obtuse superbase of `L` whose
Selling graph is the representative graph `r`, every obtuse superbase `w` of `L` is, up to a
permutation `σ` and the global sign, one of the families listed in `superbaseTable r`. -/
theorem obtuse_superbase_mem_superbaseTable
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) (r : Fin 6)
    (hr : sellingGraph v = sellingGraphRep r) :
    ∃ x ∈ superbaseTable r, ∃ σ : Equiv.Perm (Fin 4),
      w = (fun k => sellingComb v (x (σ k))) ∨ w = -(fun k => sellingComb v (x (σ k))) := by
  obtain ⟨-, t, ht, e, he⟩ := check_of_sellingGraph_eq b hv hObt hw hwObt r hr
  refine ⟨decT t, ?_, e, ?_⟩
  · rw [← repList_decT r]
    exact List.mem_map_of_mem ht
  · simpa only [vecOf_eq_decT, Function.comp_def] using he

/-- **Every listed family is an obtuse superbase.** Conversely, for `v` as above each entry of
`superbaseTable r` gives an obtuse superbase of `L`. -/
theorem superbaseTable_isObtuse {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hObt : IsObtuseSuperbase v)
    (r : Fin 6) (hr : sellingGraph v = sellingGraphRep r) :
    ∀ x ∈ superbaseTable r,
      IsSuperbase L (fun k => sellingComb v (x k)) ∧
        IsObtuseSuperbase (fun k => sellingComb v (x k)) := by
  intro x hx
  rw [← repList_decT r] at hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  rw [← vecOf_eq_decT]
  exact (repList_reach hv.1 r hr t ht).isSuperbase_isObtuse hv hObt

/-- The table lists `1, 2, 3, 6, 16, 16` superbases for the six graphs. -/
theorem superbaseTable_length :
    List.ofFn (fun r => (superbaseTable r).length) = [1, 2, 3, 6, 16, 16] := by
  decide

end Coelestis.SolidState
