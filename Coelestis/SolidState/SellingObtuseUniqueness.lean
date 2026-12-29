import Coelestis.SolidState.SellingGraphPatterns

/-!
# Uniqueness of the obtuse superbase and lattice symmetries (SS-11)

**Theory.** For a lattice `L ⊆ ℝ³` with an obtuse superbase `v` (SS-31), write every lattice vector
in *Selling coordinates* `x : Fin 4 → ℤ`, `u = Σ xᵢ vᵢ`. With the Selling parameters
`p_{ij} = -⟪vᵢ, vⱼ⟫ ≥ 0`, the Gram form is `⟪Σ xᵢ vᵢ, Σ yᵢ vᵢ⟫ = Σ_{i<j} p_{ij} (xᵢ - xⱼ)(yᵢ - yⱼ)`
(`inner_sellingComb`). From this identity and a parity argument we prove:

* `obtuse_superbase_coord_step`: if `w` is a second obtuse superbase of `L`, then every `w k` has
  Selling coordinates `y` with `y 0 = 0` and `(yᵢ - yⱼ)² ≤ 1` on every pair with nonzero Selling
  parameter of `v`. (Both `w k` and its parity representative in `v`-coordinates are shortest in
  their class modulo `2L`; equality of norms forces every positive-weight difference to be `0` or `±1`.)
  This holds for every zero pattern and describes all obtuse superbases relative to one of them.
* `obtuse_superbase_unique_of_neg`: if all six Selling parameters of `v` are positive (Selling graph
  `K₄`), every obtuse superbase of `L` equals `v ∘ σ` or `-(v ∘ σ)` for a permutation `σ`.
  Each `w k` is then the vector of a subset of indices; four such subsets with constant covering
  number, distinct up to complement and pairwise non-nested (nesting would force a positive inner
  product) must be all singletons or all complements of singletons. The small finite facts about
  subsets of `Fin 4` are checked by kernel `decide`.
* `IsSuperbase.map_isometry`: a linear isometry mapping `L` onto `L` maps obtuse superbases to obtuse
  superbases.
* `lattice_isometry_eq_signed_perm`: for `K₄` lattices, every linear isometry mapping `L` onto `L`
  acts on `v` as `± σ` with `σ` preserving all Selling parameters. With
  `sellingSymmetry_linearIsometry` (SS-11.14) this identifies the holohedry of such a lattice with
  `{±1} × Stab_{S₄}(p)`.

**Setting.** As in `SellingReduction`: `L = span ℤ (Set.range b)` for a real basis `b` of
`EuclideanSpace ℝ (Fin 3)`.

**Not covered.** The finite list of obtuse superbases for the patterns with vanishing parameters
(only the coordinate constraint above is proved); the orders and conjugacy types of the stabilisers
`Stab_{S₄}(p)` (hence the identification of holohedries with the seven crystal systems); the
assignment of Delaunay sorts to Bravais types.

Catalogue id: SS-11 (partial). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-- The Selling parameter `p_m = -⟪v a, v b⟫` of the pair `m = {a, b}`. -/
noncomputable def sellingParam (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (m : Fin 6) : ℝ :=
  -⟪v (sbFst m), v (sbSnd m)⟫

/-- Coordinate difference `x a - x b` across the pair `m = {a, b}`. -/
def coordDiff (x : Fin 4 → ℤ) (m : Fin 6) : ℤ := x (sbFst m) - x (sbSnd m)

/-- The lattice vector with Selling coordinates `x`. -/
noncomputable def sellingComb (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (x : Fin 4 → ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ i, (x i : ℝ) • v i

/-! ### The Gram identity in Selling coordinates -/

theorem inner_sellingComb {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ i, v i = 0)
    (x y : Fin 4 → ℤ) :
    ⟪sellingComb v x, sellingComb v y⟫ =
      ∑ m, sellingParam v m * ((coordDiff x m : ℝ) * (coordDiff y m : ℝ)) := by
  have hRow : ∀ i, ∑ j, ⟪v i, v j⟫ = 0 := fun i => by rw [← inner_sum, hSum, inner_zero_right]
  have r0 := hRow 0
  have r1 := hRow 1
  have r2 := hRow 2
  have r3 := hRow 3
  simp only [Fin.sum_univ_four] at r0 r1 r2 r3
  simp only [sellingComb, Fin.sum_univ_four, Fin.sum_univ_six, sellingParam, coordDiff, show sbFst 0 = 0 from rfl, show sbFst 1 = 0 from rfl, show sbFst 2 = 0 from rfl, show sbFst 3 = 1 from rfl, show sbFst 4 = 1 from rfl, show sbFst 5 = 2 from rfl, show sbSnd 0 = 1 from rfl, show sbSnd 1 = 2 from rfl, show sbSnd 2 = 3 from rfl, show sbSnd 3 = 2 from rfl, show sbSnd 4 = 3 from rfl, show sbSnd 5 = 3 from rfl,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, Int.cast_sub]
  rw [real_inner_comm (v 0) (v 1), real_inner_comm (v 0) (v 2), real_inner_comm (v 0) (v 3),
    real_inner_comm (v 1) (v 2), real_inner_comm (v 1) (v 3), real_inner_comm (v 2) (v 3)] at *
  linear_combination ((x 0 : ℝ) * y 0) * r0 + ((x 1 : ℝ) * y 1) * r1 +
    ((x 2 : ℝ) * y 2) * r2 + ((x 3 : ℝ) * y 3) * r3

/-! ### Parity comparison -/

theorem selling_sq_le_sq_of_two_dvd {d d' : ℤ} (hPar : 2 ∣ d - d') (hd' : d' ^ 2 ≤ 1) :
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

theorem sellingParam_nonneg {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hObt : IsObtuseSuperbase v)
    (m : Fin 6) : 0 ≤ sellingParam v m := by
  have hne : sbFst m ≠ sbSnd m := by revert m; decide
  simp only [sellingParam]
  linarith [hObt _ _ hne]

/-- **Parity comparison.** For an obtuse superbase, a lattice vector is at least as long as any
vector whose Selling coordinates have the same parity differences and differences in `{0, ±1}`. -/
theorem sellingComb_parity_le {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ i, v i = 0)
    (hObt : IsObtuseSuperbase v) (x z : Fin 4 → ℤ)
    (hPar : ∀ m, 2 ∣ coordDiff x m - coordDiff z m) (hz : ∀ m, coordDiff z m ^ 2 ≤ 1) :
    ⟪sellingComb v z, sellingComb v z⟫ ≤ ⟪sellingComb v x, sellingComb v x⟫ := by
  rw [inner_sellingComb hSum, inner_sellingComb hSum]
  refine Finset.sum_le_sum fun m _ => ?_
  have h := selling_sq_le_sq_of_two_dvd (hPar m) (hz m)
  have hR : ((coordDiff z m : ℝ)) * coordDiff z m ≤ (coordDiff x m : ℝ) * coordDiff x m := by
    have : ((coordDiff z m ^ 2 : ℤ) : ℝ) ≤ ((coordDiff x m ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  exact mul_le_mul_of_nonneg_left hR (sellingParam_nonneg hObt m)

/-- Every lattice vector has Selling coordinates in a superbase of the lattice. -/
theorem sellingComb_eq_of_mem {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ L) : ∃ x : Fin 4 → ℤ, sellingComb v x = u := by
  have hu' : u ∈ span ℤ (Set.range v) := by rw [hv.2]; exact hu
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hu'
  refine ⟨c, ?_⟩
  rw [← hc]
  simp only [sellingComb, Int.cast_smul_eq_zsmul]

/-- A vector with integer Selling coordinates lies in the lattice. -/
theorem sellingComb_mem {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (x : Fin 4 → ℤ) :
    sellingComb v x ∈ L := by
  rw [← hv.2]
  refine sum_mem fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact zsmul_mem (subset_span (Set.mem_range_self i)) _

/-- Selling coordinates are defined up to a common constant. -/
theorem sellingComb_sub_const {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ i, v i = 0)
    (x : Fin 4 → ℤ) (c : ℤ) : sellingComb v (fun i => x i - c) = sellingComb v x := by
  simp only [sellingComb, Int.cast_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hSum,
    smul_zero, sub_zero]

private theorem sellingComb_unit {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (k : Fin 4) :
    sellingComb v (fun t => if t = k then 1 else 0) = v k := by
  simp [sellingComb]

/-- **All obtuse superbases relative to one.** If `v` and `w` are obtuse superbases of the same
lattice, each `w k` has Selling coordinates `y` in `v` with `y 0 = 0` whose difference across every
pair with nonzero Selling parameter of `v` is `0` or `±1`. -/
theorem obtuse_superbase_coord_step
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) (k : Fin 4) :
    ∃ y : Fin 4 → ℤ, w k = sellingComb v y ∧ y 0 = 0 ∧
      ∀ m, sellingParam v m ≠ 0 → coordDiff y m ^ 2 ≤ 1 := by
  set L := span ℤ (Set.range b)
  have hwk : w k ∈ L := by rw [← hw.2]; exact subset_span ⟨k, rfl⟩
  obtain ⟨x, hx⟩ := sellingComb_eq_of_mem hv hwk
  set y : Fin 4 → ℤ := fun i => x i - x 0 with hy
  have hyw : sellingComb v y = w k := by rw [hy, sellingComb_sub_const hv.1, hx]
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
  -- first inequality: the parity representative is not longer than `w k`
  have hLe1 := sellingComb_parity_le hv.1 hObt y z hParV hzSq
  -- the parity representative differs from `w k` by twice a lattice vector
  have hzq : sellingComb v z = w k - (2 : ℝ) • sellingComb v q := by
    rw [← hyw]
    simp only [sellingComb, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hyzq i]
    push_cast
    rw [add_smul, mul_smul]
    abel
  obtain ⟨s, hs⟩ := sellingComb_eq_of_mem hw (sellingComb_mem hv q)
  set e : Fin 4 → ℤ := fun t => if t = k then 1 else 0 with he
  have hzw : sellingComb v z = sellingComb w (fun t => e t - 2 * s t) := by
    rw [hzq, ← hs, ← sellingComb_unit (v := w) k]
    simp only [sellingComb, Finset.smul_sum, ← Finset.sum_sub_distrib, he]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [sub_smul, mul_smul]
  have heSq : ∀ m, coordDiff e m ^ 2 ≤ 1 := fun m => by
    simp only [coordDiff, he]
    split_ifs <;> norm_num
  have hParW : ∀ m, 2 ∣ coordDiff (fun t => e t - 2 * s t) m - coordDiff e m := fun m =>
    ⟨s (sbSnd m) - s (sbFst m), by simp only [coordDiff]; ring⟩
  have hLe2 := sellingComb_parity_le hw.1 hwObt _ e hParW heSq
  rw [← hzw, he, sellingComb_unit, ← hyw] at hLe2
  -- equality of the two norms, termwise
  have hEq : ⟪sellingComb v y, sellingComb v y⟫ = ⟪sellingComb v z, sellingComb v z⟫ :=
    le_antisymm hLe2 hLe1
  rw [inner_sellingComb hv.1, inner_sellingComb hv.1, ← sub_eq_zero,
    ← Finset.sum_sub_distrib] at hEq
  have hTerm : ∀ m, 0 ≤ sellingParam v m * ((coordDiff y m : ℝ) * coordDiff y m) -
      sellingParam v m * ((coordDiff z m : ℝ) * coordDiff z m) := fun m => by
    rw [← mul_sub]
    refine mul_nonneg (sellingParam_nonneg hObt m) ?_
    have h := selling_sq_le_sq_of_two_dvd (hParV m) (hzSq m)
    have : ((coordDiff z m ^ 2 : ℤ) : ℝ) ≤ ((coordDiff y m ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  have hZero := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hTerm m).1 hEq
  refine ⟨y, hyw.symm, by simp [hy], fun m hm => ?_⟩
  have h0 := hZero m (Finset.mem_univ m)
  rw [← mul_sub] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hm
  · have hSq : ((coordDiff y m ^ 2 : ℤ) : ℝ) = ((coordDiff z m ^ 2 : ℤ) : ℝ) := by
      push_cast
      linarith
    have := hzSq m
    exact_mod_cast hSq ▸ (by exact_mod_cast this : ((coordDiff z m ^ 2 : ℤ) : ℝ) ≤ 1)

/-! ### The case of six positive Selling parameters -/

/-- The `0/1` coordinate vector of a subset `r` of the four indices. -/
private def boolRow (r : Fin 4 → Bool) : Fin 4 → ℤ := fun i => if r i then 1 else 0

private def rowSize (r : Fin 4 → Bool) : ℕ :=
  (r 0).toNat + (r 1).toNat + (r 2).toNat + (r 3).toNat

/-- Class of a two-element subset: which index is paired with `0`. -/
private def pairCls (r : Fin 4 → Bool) : Fin 3 :=
  if r 1 == r 0 then 0 else if r 2 == r 0 then 1 else 2

private theorem rowSize_bounds : ∀ r : Fin 4 → Bool, (∃ i, r i = true) → (∃ i, r i = false) →
    1 ≤ rowSize r ∧ rowSize r ≤ 3 := by
  decide +kernel

private theorem rowSize_one : ∀ r : Fin 4 → Bool, rowSize r = 1 →
    ∃ a : Fin 4, ∀ i, r i = decide (i = a) := by
  decide +kernel

private theorem rowSize_three : ∀ r : Fin 4 → Bool, rowSize r = 3 →
    ∃ a : Fin 4, ∀ i, r i = !decide (i = a) := by
  decide +kernel

private theorem pairCls_eq : ∀ r r' : Fin 4 → Bool, rowSize r = 2 → rowSize r' = 2 →
    pairCls r = pairCls r' → r = r' ∨ r = fun i => !r' i := by
  decide +kernel

private theorem boolRow_subset_coeff : ∀ r r' : Fin 4 → Bool,
    (∃ i, r i = true) → (∃ i, r' i = false) → (∀ i, r i = true → r' i = true) →
    (∀ m, 0 ≤ coordDiff (boolRow r) m * coordDiff (boolRow r') m) ∧
      ∃ m, 0 < coordDiff (boolRow r) m * coordDiff (boolRow r') m := by
  decide +kernel

theorem selling_exists_avoiding : ∀ k l : Fin 4, ∃ r : Fin 4, r ≠ k ∧ r ≠ l := by
  decide

/-- Four subsets of `Fin 4` with constant covering number, pairwise distinct up to complement and
pairwise non-nested are all singletons or all complements of singletons. -/
private theorem rows_singleton_or_cosingleton (B : Fin 4 → Fin 4 → Bool) (c : ℕ)
    (hCount : ∀ i, (B 0 i).toNat + (B 1 i).toNat + (B 2 i).toNat + (B 3 i).toNat = c)
    (hNon : ∀ k, (∃ i, B k i = true) ∧ ∃ i, B k i = false)
    (hNe : ∀ k l, k ≠ l → B k ≠ B l) (hNeC : ∀ k l, k ≠ l → B k ≠ fun i => !B l i)
    (hNest : ∀ k l, k ≠ l → ¬ ∀ i, B k i = true → B l i = true) :
    (∀ k, rowSize (B k) = 1) ∨ (∀ k, rowSize (B k) = 3) := by
  have hSize := fun k => rowSize_bounds (B k) (hNon k).1 (hNon k).2
  have hTot : rowSize (B 0) + rowSize (B 1) + rowSize (B 2) + rowSize (B 3) = 4 * c := by
    have h0 := hCount 0
    have h1 := hCount 1
    have h2 := hCount 2
    have h3 := hCount 3
    simp only [rowSize]
    omega
  have s0 := hSize 0
  have s1 := hSize 1
  have s2 := hSize 2
  have s3 := hSize 3
  by_cases hOne : ∃ k0, rowSize (B k0) = 1
  · obtain ⟨k0, hk0⟩ := hOne
    obtain ⟨a, ha⟩ := rowSize_one _ hk0
    have hval : ∀ l, (B l a).toNat = if l = k0 then 1 else 0 := by
      intro l
      split_ifs with hl
      · subst hl
        simp [ha]
      · have hla : B l a = false := by
          by_contra hla
          rw [Bool.not_eq_false] at hla
          apply hNest k0 l (Ne.symm hl)
          intro i hi
          rw [ha] at hi
          rw [of_decide_eq_true hi]
          exact hla
        simp [hla]
    have hCa := hCount a
    rw [hval 0, hval 1, hval 2, hval 3] at hCa
    have hc : c = 1 := by
      fin_cases k0 <;> simp at hCa <;> omega
    left
    intro k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  by_cases hThree : ∃ k0, rowSize (B k0) = 3
  · obtain ⟨k0, hk0⟩ := hThree
    obtain ⟨a, ha⟩ := rowSize_three _ hk0
    have hval : ∀ l, (B l a).toNat = if l = k0 then 0 else 1 := by
      intro l
      split_ifs with hl
      · subst hl
        simp [ha]
      · have hla : B l a = true := by
          by_contra hla
          rw [Bool.not_eq_true] at hla
          apply hNest l k0 hl
          intro i hi
          rw [ha]
          have hia : i ≠ a := fun h => by rw [h, hla] at hi; exact Bool.false_ne_true hi
          simp [hia]
        simp [hla]
    have hCa := hCount a
    rw [hval 0, hval 1, hval 2, hval 3] at hCa
    have hc : c = 3 := by
      fin_cases k0 <;> simp at hCa <;> omega
    right
    intro k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  push Not at hOne hThree
  have hTwo : ∀ k, rowSize (B k) = 2 := fun k => by
    have := hSize k
    have := hOne k
    have := hThree k
    omega
  obtain ⟨k, l, hkl, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => pairCls (B k))
    (by simp)
  rcases pairCls_eq _ _ (hTwo k) (hTwo l) hEq with h | h
  · exact absurd h (hNe k l hkl)
  · exact absurd h (hNeC k l hkl)

private theorem sq_le_one_bounds {d : ℤ} (h : d ^ 2 ≤ 1) : -1 ≤ d ∧ d ≤ 1 := by
  constructor <;> nlinarith

/-- Coordinates with `y 0 = 0` and all differences in `{0, ±1}` are, up to a constant shift, the
indicator of a subset. -/
private theorem step_to_bool (y : Fin 4 → ℤ) (h0 : y 0 = 0) (hd : ∀ m, coordDiff y m ^ 2 ≤ 1) :
    ∃ r : Fin 4 → Bool, ∃ c : ℤ, (fun i => y i - c) = boolRow r := by
  have hb : ∀ m, -1 ≤ coordDiff y m ∧ coordDiff y m ≤ 1 := fun m => sq_le_one_bounds (hd m)
  have b0 := hb 0
  have b1 := hb 1
  have b2 := hb 2
  have b3 := hb 3
  have b4 := hb 4
  have b5 := hb 5
  simp only [coordDiff, show sbFst 0 = 0 from rfl, show sbFst 1 = 0 from rfl, show sbFst 2 = 0 from rfl, show sbFst 3 = 1 from rfl, show sbFst 4 = 1 from rfl, show sbFst 5 = 2 from rfl, show sbSnd 0 = 1 from rfl, show sbSnd 1 = 2 from rfl, show sbSnd 2 = 3 from rfl, show sbSnd 3 = 2 from rfl, show sbSnd 4 = 3 from rfl, show sbSnd 5 = 3 from rfl] at b0 b1 b2 b3 b4 b5
  by_cases hNeg : y 1 < 0 ∨ y 2 < 0 ∨ y 3 < 0
  · refine ⟨fun i => decide (y i = 0), -1, ?_⟩
    funext i
    simp only [boolRow]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      split_ifs with h <;> simp_all <;> omega
  · refine ⟨fun i => decide (y i = 1), 0, ?_⟩
    funext i
    simp only [boolRow]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      split_ifs with h <;> simp_all <;> omega

/-- Only constant Selling coordinates give the zero vector. -/
theorem sellingComb_zero_coeff (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase (span ℤ (Set.range b)) v)
    (x : Fin 4 → ℤ) (hx : sellingComb v x = 0) : ∀ i, x i = x 0 := by
  have hShift := sellingComb_sub_const hv.1 x (x 0)
  rw [hx] at hShift
  simp only [sellingComb] at hShift
  rw [Fin.sum_univ_succAbove _ 0] at hShift
  simp only [sub_self, Int.cast_zero, zero_smul, zero_add] at hShift
  have hLI := hv.linearIndependent_succAbove b 0
  have hZero := Fintype.linearIndependent_iff.1 hLI
    (fun m => ((x ((0 : Fin 4).succAbove m) - x 0 : ℤ) : ℝ)) hShift
  intro i
  by_cases hi : i = 0
  · rw [hi]
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi
    have := hZero m
    simp only [Int.cast_sub, sub_eq_zero] at this
    exact_mod_cast this

private theorem superbase_ne (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hw : IsSuperbase (span ℤ (Set.range b)) w)
    {k l : Fin 4} (hkl : k ≠ l) : w k ≠ w l ∧ w k ≠ -w l := by
  obtain ⟨r, hrk, hrl⟩ := selling_exists_avoiding k l
  obtain ⟨mk, rfl⟩ := Fin.exists_succAbove_eq hrk.symm
  obtain ⟨ml, rfl⟩ := Fin.exists_succAbove_eq hrl.symm
  have hm : mk ≠ ml := fun h => hkl (by rw [h])
  have hLI := hw.linearIndependent_succAbove b r
  have hInj : Function.Injective ![mk, ml] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hPair := hLI.comp _ hInj
  have hEq : (fun m : Fin 3 => w (r.succAbove m)) ∘ ![mk, ml] =
      ![w (r.succAbove mk), w (r.succAbove ml)] := by
    funext i
    fin_cases i <;> rfl
  rw [hEq, LinearIndependent.pair_iff] at hPair
  constructor
  · intro h
    have := hPair 1 (-1) (by rw [h]; simp)
    norm_num at this
  · intro h
    have := hPair 1 1 (by rw [h]; simp)
    norm_num at this

private theorem sellingComb_boolRow_compl {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hSum : ∑ i, v i = 0) (r : Fin 4 → Bool) :
    sellingComb v (boolRow fun i => !r i) = -sellingComb v (boolRow r) := by
  rw [eq_neg_iff_add_eq_zero]
  simp only [sellingComb, boolRow, ← Finset.sum_add_distrib, ← add_smul]
  rw [← hSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hri : r i = true <;> simp [hri]

/-- **Uniqueness of the obtuse superbase when all six Selling parameters are positive.** If `v` is
an obtuse superbase of `L` with `⟪vᵢ, vⱼ⟫ < 0` for all `i ≠ j`, every obtuse superbase `w` of `L`
is `v ∘ σ` or `-(v ∘ σ)` for a permutation `σ`. -/
theorem obtuse_superbase_unique_of_neg
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hNeg : ∀ i j, i ≠ j → ⟪v i, v j⟫ < 0)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) :
    ∃ σ : Equiv.Perm (Fin 4), w = v ∘ σ ∨ w = -(v ∘ σ) := by
  have hPos : ∀ m, 0 < sellingParam v m := fun m => by
    have hne : sbFst m ≠ sbSnd m := by revert m; decide
    simp only [sellingParam]
    linarith [hNeg _ _ hne]
  -- every `w k` is the vector of a subset
  have hRow : ∀ k, ∃ r : Fin 4 → Bool, w k = sellingComb v (boolRow r) := by
    intro k
    obtain ⟨y, hy, hy0, hyd⟩ := obtuse_superbase_coord_step b hv hObt hw hwObt k
    obtain ⟨r, c, hrc⟩ := step_to_bool y hy0 fun m => hyd m (hPos m).ne'
    refine ⟨r, ?_⟩
    rw [hy, ← hrc, sellingComb_sub_const hv.1]
  choose B hB using hRow
  have hwne : ∀ k, w k ≠ 0 := fun k => by
    obtain ⟨r, hrk, -⟩ := selling_exists_avoiding k k
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hrk.symm
    exact (hw.linearIndependent_succAbove b r).ne_zero m
  have hNon : ∀ k, (∃ i, B k i = true) ∧ ∃ i, B k i = false := by
    intro k
    constructor
    · by_contra h
      push Not at h
      apply hwne k
      rw [hB k]
      have hZ : boolRow (B k) = fun _ => 0 := by
        funext i
        simp [boolRow, h i]
      rw [hZ]
      simp [sellingComb]
    · by_contra h
      push Not at h
      apply hwne k
      rw [hB k]
      have hO : boolRow (B k) = fun _ => 1 := by
        funext i
        simp [boolRow, h i]
      rw [hO]
      simp [sellingComb, hv.1]
  have hNe : ∀ k l, k ≠ l → B k ≠ B l := fun k l hkl h =>
    (superbase_ne b hw hkl).1 (by rw [hB k, hB l, h])
  have hNeC : ∀ k l, k ≠ l → B k ≠ fun i => !B l i := fun k l hkl h =>
    (superbase_ne b hw hkl).2 (by rw [hB k, hB l, h, sellingComb_boolRow_compl hv.1])
  have hNest : ∀ k l, k ≠ l → ¬ ∀ i, B k i = true → B l i = true := by
    intro k l hkl hsub
    obtain ⟨hc0, m, hm⟩ := boolRow_subset_coeff (B k) (B l) (hNon k).1 (hNon l).2 hsub
    have hIn := hwObt k l hkl
    rw [hB k, hB l, inner_sellingComb hv.1] at hIn
    have hpos : 0 < ∑ m, sellingParam v m *
        ((coordDiff (boolRow (B k)) m : ℝ) * coordDiff (boolRow (B l)) m) := by
      apply Finset.sum_pos'
      · intro m' _
        refine mul_nonneg (hPos m').le ?_
        exact_mod_cast hc0 m'
      · exact ⟨m, Finset.mem_univ _, mul_pos (hPos m) (by exact_mod_cast hm)⟩
    linarith
  -- the covering numbers of the four subsets are constant
  have hSumW : sellingComb v (fun i => ∑ k, boolRow (B k) i) = 0 := by
    have hLin : sellingComb v (fun i => ∑ k, boolRow (B k) i) = ∑ k, w k := by
      simp only [hB, sellingComb, Int.cast_sum, Finset.sum_smul]
      exact Finset.sum_comm
    rw [hLin, hw.1]
  have hConst := sellingComb_zero_coeff b hv _ hSumW
  have hCast : ∀ j, (∑ k, boolRow (B k) j) =
      (((B 0 j).toNat + (B 1 j).toNat + (B 2 j).toNat + (B 3 j).toNat : ℕ) : ℤ) := by
    intro j
    simp only [Fin.sum_univ_four, boolRow]
    cases B 0 j <;> cases B 1 j <;> cases B 2 j <;> cases B 3 j <;> simp
  have hCount : ∀ i, (B 0 i).toNat + (B 1 i).toNat + (B 2 i).toNat + (B 3 i).toNat =
      (B 0 0).toNat + (B 1 0).toNat + (B 2 0).toNat + (B 3 0).toNat := by
    intro i
    have h := hConst i
    rw [hCast, hCast] at h
    exact_mod_cast h
  rcases rows_singleton_or_cosingleton B _ hCount hNon hNe hNeC hNest with hS | hS
  · choose a ha using fun k => rowSize_one _ (hS k)
    have hInj : Function.Injective a := by
      intro k l hkl
      by_contra hne
      exact hNe k l hne (funext fun i => by rw [ha k, ha l, hkl])
    refine ⟨Equiv.ofBijective a (Finite.injective_iff_bijective.1 hInj), Or.inl ?_⟩
    funext k
    rw [hB k]
    have hR : boolRow (B k) = fun t => if t = a k then 1 else 0 := by
      funext t
      simp [boolRow, ha k t]
    rw [hR, sellingComb_unit]
    rfl
  · choose a ha using fun k => rowSize_three _ (hS k)
    have hInj : Function.Injective a := by
      intro k l hkl
      by_contra hne
      exact hNe k l hne (funext fun i => by rw [ha k, ha l, hkl])
    refine ⟨Equiv.ofBijective a (Finite.injective_iff_bijective.1 hInj), Or.inr ?_⟩
    funext k
    rw [hB k]
    have hBk : B k = fun t => !decide (t = a k) := funext (ha k)
    rw [hBk, sellingComb_boolRow_compl hv.1]
    have hR : boolRow (fun t => decide (t = a k)) = fun t => if t = a k then 1 else 0 := by
      funext t
      simp [boolRow]
    rw [hR, sellingComb_unit]
    rfl

/-! ### Lattice isometries -/

/-- A linear isometry mapping the lattice onto itself maps obtuse superbases to obtuse
superbases. -/
theorem IsSuperbase.map_isometry {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hObt : IsObtuseSuperbase v)
    (f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hInto : ∀ x ∈ L, f x ∈ L) (hOnto : ∀ y ∈ L, ∃ x ∈ L, f x = y) :
    IsSuperbase L (f ∘ v) ∧ IsObtuseSuperbase (f ∘ v) := by
  have hSum : ∑ i, (f ∘ v) i = 0 := by
    simp only [Function.comp]
    rw [← map_sum, hv.1, map_zero]
  refine ⟨⟨hSum, le_antisymm ?_ ?_⟩, ?_⟩
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact hInto _ (by rw [← hv.2]; exact subset_span (Set.mem_range_self i))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hOnto y hy
    obtain ⟨c, rfl⟩ := sellingComb_eq_of_mem hv hx
    have hfc : f (sellingComb v c) = sellingComb (f ∘ v) c := by
      simp only [sellingComb, map_sum, map_smul, Function.comp]
    rw [hfc]
    exact sellingComb_mem (L := span ℤ (Set.range (f ∘ v))) ⟨hSum, rfl⟩ c
  · intro i j hij
    simp only [Function.comp, LinearIsometry.inner_map_map]
    exact hObt i j hij

/-- **Holohedry of a lattice with six positive Selling parameters.** Every linear isometry mapping
the lattice onto itself acts on the obtuse superbase as `± σ`, where the permutation `σ` preserves
every Selling parameter. -/
theorem lattice_isometry_eq_signed_perm
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hNeg : ∀ i j, i ≠ j → ⟪v i, v j⟫ < 0)
    (f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hInto : ∀ x ∈ span ℤ (Set.range b), f x ∈ span ℤ (Set.range b))
    (hOnto : ∀ y ∈ span ℤ (Set.range b), ∃ x ∈ span ℤ (Set.range b), f x = y) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ i, f (v i) = s • v (σ i)) ∧
      ∀ i j, i ≠ j → ⟪v (σ i), v (σ j)⟫ = ⟪v i, v j⟫ := by
  obtain ⟨hfv, hfObt⟩ := hv.map_isometry hObt f hInto hOnto
  obtain ⟨σ, hσ | hσ⟩ := obtuse_superbase_unique_of_neg b hv hObt hNeg hfv hfObt
  · refine ⟨σ, 1, Or.inl rfl, fun i => ?_, fun i j _ => ?_⟩
    · rw [one_smul]
      exact congrFun hσ i
    · have hi := congrFun hσ i
      have hj := congrFun hσ j
      simp only [Function.comp] at hi hj
      rw [← hi, ← hj, LinearIsometry.inner_map_map]
  · refine ⟨σ, -1, Or.inr rfl, fun i => ?_, fun i j _ => ?_⟩
    · rw [neg_one_smul]
      exact congrFun hσ i
    · have hi := congrFun hσ i
      have hj := congrFun hσ j
      simp only [Function.comp, Pi.neg_apply] at hi hj
      have hi' : v (σ i) = -f (v i) := by rw [hi, neg_neg]
      have hj' : v (σ j) = -f (v j) := by rw [hj, neg_neg]
      rw [hi', hj', inner_neg_neg, LinearIsometry.inner_map_map]

end Coelestis.SolidState
