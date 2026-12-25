import Coelestis.SolidState.SellingObtuseUniqueness

/-!
# Delone moves: non-uniqueness of the obtuse superbase at vanishing Selling parameters (SS-11)

**Theory.** For an obtuse superbase `v` of a lattice `L ⊆ ℝ³` (SS-31), the Selling move at a pair
`(i, j)` with vanishing Selling parameter `⟪vᵢ, vⱼ⟫ = 0` produces another obtuse superbase of `L`
(a *Delone move*); its Selling parameters are those of `v` with `p_{ip}` and `p_{iq}` exchanged
(`inner_sellingMove_cases`). This superbase is never `± v ∘ σ`. Together with SS-11.19 the
obtuse superbase of a lattice is unique up to permutation and sign exactly when all six Selling
parameters are nonzero.

**Setting.** As in `SellingReduction`: `L = span ℤ (Set.range b)` for a real basis `b` of
`EuclideanSpace ℝ (Fin 3)`.

**Not covered.** That every obtuse superbase arises from `v` by Delone moves, permutations and sign
(the explicit finite lists per zero pattern); holohedries of lattices with vanishing parameters;
Bravais types.

Catalogue id: SS-11 (partial). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

private theorem exists_fourth : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide

private theorem exists_avoid_two : ∀ k l : Fin 4, ∃ r : Fin 4, r ≠ k ∧ r ≠ l := by
  decide

private theorem sum_four_distinct {M : Type} [AddCommMonoid M] (f : Fin 4 → M) {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ m, f m = f a + f b + f c + f d := by
  rw [Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all <;> abel

private theorem row_four {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ k, v k = 0)
    {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : ⟪v a, v a⟫ + ⟪v a, v b⟫ + ⟪v a, v c⟫ + ⟪v a, v d⟫ = 0 := by
  have h : ∑ m, ⟪v a, v m⟫ = 0 := by rw [← inner_sum, hSum, inner_zero_right]
  rwa [sum_four_distinct _ hab hac had hbc hbd hcd] at h

/-- **Selling parameters after a Selling move.** For the move at `(i, j)` and the other two
indices `p`, `q`, the new inner products are `-⟪vᵢ, vⱼ⟫`, `⟪vᵢ, vⱼ⟫ + ⟪vᵢ, v_q⟫`,
`⟪vⱼ, v_p⟫ + ⟪vⱼ, vᵢ⟫` and `⟪v_p, v_q⟫ - ⟪vᵢ, vⱼ⟫`. -/
theorem inner_sellingMove_cases {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ k, v k = 0)
    {i j p q : Fin 4} (hij : i ≠ j) (hpi : p ≠ i) (hpj : p ≠ j) (hqi : q ≠ i) (hqj : q ≠ j)
    (hpq : p ≠ q) :
    ⟪sellingMove v i j i, sellingMove v i j j⟫ = -⟪v i, v j⟫ ∧
      ⟪sellingMove v i j i, sellingMove v i j p⟫ = ⟪v i, v j⟫ + ⟪v i, v q⟫ ∧
      ⟪sellingMove v i j j, sellingMove v i j p⟫ = ⟪v j, v p⟫ + ⟪v j, v i⟫ ∧
      ⟪sellingMove v i j p, sellingMove v i j q⟫ = ⟪v p, v q⟫ - ⟪v i, v j⟫ := by
  have hRow := row_four hSum hij hpi.symm hqi.symm (Ne.symm hpj) (Ne.symm hqj) hpq
  rw [sellingMove_left, sellingMove_right v hij, sellingMove_other v hpi hpj,
    sellingMove_other v hqi hqj]
  refine ⟨by rw [inner_neg_left], ?_, ?_, ?_⟩
  · rw [inner_neg_left, inner_add_right]
    linarith
  · rw [inner_add_right, real_inner_comm (v i) (v j)]
  · rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (v i) (v p)]
    linarith

private theorem exists_other : ∀ i j y : Fin 4, i ≠ j → y ≠ i → y ≠ j →
    ∃ q : Fin 4, q ≠ i ∧ q ≠ j ∧ q ≠ y := by
  decide

/-- **Delone move at a vanishing Selling parameter.** If `v` is an obtuse superbase with
`⟪vᵢ, vⱼ⟫ = 0`, the Selling move at `(i, j)` gives another obtuse superbase. -/
theorem IsObtuseSuperbase.sellingMove_of_inner_eq_zero {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hSum : ∑ k, v k = 0) (hObt : IsObtuseSuperbase v) {i j : Fin 4} (hij : i ≠ j)
    (hZero : ⟪v i, v j⟫ = 0) : IsObtuseSuperbase (sellingMove v i j) := by
  have hI : ∀ y, y ≠ i → y ≠ j → ⟪sellingMove v i j i, sellingMove v i j y⟫ ≤ 0 := by
    intro y hyi hyj
    obtain ⟨q, hqi, hqj, hqy⟩ := exists_other i j y hij hyi hyj
    rw [(inner_sellingMove_cases hSum hij hyi hyj hqi hqj (Ne.symm hqy)).2.1]
    linarith [hObt i j hij, hObt i q (Ne.symm hqi)]
  have hJ : ∀ y, y ≠ i → y ≠ j → ⟪sellingMove v i j j, sellingMove v i j y⟫ ≤ 0 := by
    intro y hyi hyj
    obtain ⟨q, hqi, hqj, hqy⟩ := exists_other i j y hij hyi hyj
    rw [(inner_sellingMove_cases hSum hij hyi hyj hqi hqj (Ne.symm hqy)).2.2.1]
    linarith [hObt j y (Ne.symm hyj), hObt j i (Ne.symm hij)]
  have hO : ∀ x y, x ≠ i → x ≠ j → y ≠ i → y ≠ j → x ≠ y →
      ⟪sellingMove v i j x, sellingMove v i j y⟫ ≤ 0 := by
    intro x y hxi hxj hyi hyj hxy
    rw [(inner_sellingMove_cases hSum hij hxi hxj hyi hyj hxy).2.2.2, hZero, sub_zero]
    exact hObt x y hxy
  have hIJ : ⟪sellingMove v i j i, sellingMove v i j j⟫ ≤ 0 := by
    rw [sellingMove_left, sellingMove_right v hij, inner_neg_left, hZero, neg_zero]
  intro x y hxy
  by_cases hxi : x = i
  · rw [hxi] at hxy ⊢
    by_cases hyj : y = j
    · rw [hyj]
      exact hIJ
    · exact hI y (Ne.symm hxy) hyj
  by_cases hxj : x = j
  · rw [hxj] at hxy ⊢
    by_cases hyi : y = i
    · rw [hyi, real_inner_comm]
      exact hIJ
    · exact hJ y hyi (Ne.symm hxy)
  by_cases hyi : y = i
  · rw [hyi, real_inner_comm]
    exact hI x hxi hxj
  by_cases hyj : y = j
  · rw [hyj, real_inner_comm]
    exact hJ x hxi hxj
  exact hO x y hxi hxj hyi hyj hxy


private theorem superbase_pair_indep (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hw : IsSuperbase (span ℤ (Set.range b)) w)
    {k l : Fin 4} (hkl : k ≠ l) (α β : ℝ) (hRel : α • w k + β • w l = 0) : α = 0 ∧ β = 0 := by
  obtain ⟨r, hrk, hrl⟩ := exists_avoid_two k l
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
  exact hPair α β hRel

/-- **Non-uniqueness at a vanishing parameter.** If `⟪vᵢ, vⱼ⟫ = 0` for an obtuse superbase `v`
of `L`, the Selling move at `(i, j)` is an obtuse superbase of `L` that is not `v ∘ σ` or
`-(v ∘ σ)` for any permutation `σ`. -/
theorem obtuse_superbase_not_unique_of_inner_eq_zero
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) {i j : Fin 4}
    (hij : i ≠ j) (hZero : ⟪v i, v j⟫ = 0) :
    IsSuperbase (span ℤ (Set.range b)) (sellingMove v i j) ∧
      IsObtuseSuperbase (sellingMove v i j) ∧
      ∀ σ : Equiv.Perm (Fin 4), sellingMove v i j ≠ v ∘ σ ∧ sellingMove v i j ≠ -(v ∘ σ) := by
  refine ⟨hv.sellingMove hij, hObt.sellingMove_of_inner_eq_zero hv.1 hij hZero, fun σ => ?_⟩
  obtain ⟨k, hki, hkj⟩ := exists_avoid_two i j
  have hwk : sellingMove v i j k = v k + v i := sellingMove_other v hki hkj
  have key : ∀ (c : ℝ) (m : Fin 4), v k + v i ≠ c • v m := by
    intro c m h
    by_cases hmk : m = k
    · rw [hmk] at h
      have hRel : (1 : ℝ) • v i + (1 - c) • v k = 0 := by
        rw [sub_smul, one_smul, one_smul, ← h]
        abel
      exact one_ne_zero (superbase_pair_indep b hv (Ne.symm hki) _ _ hRel).1
    by_cases hmi : m = i
    · rw [hmi] at h
      have hRel : (1 : ℝ) • v k + (1 - c) • v i = 0 := by
        rw [sub_smul, one_smul, one_smul, ← h]
        abel
      exact one_ne_zero (superbase_pair_indep b hv hki _ _ hRel).1
    obtain ⟨l, hli, hlk, hlm⟩ := exists_fourth i k m (Ne.symm hki) (Ne.symm hmi) (Ne.symm hmk)
    have hSum4 : v i + v k + v m + v l = 0 := by
      rw [← hv.1]
      exact (sum_four_distinct (fun t => v t) (Ne.symm hki) (Ne.symm hmi) (Ne.symm hli)
        (Ne.symm hmk) (Ne.symm hlk) (Ne.symm hlm)).symm
    have hRel : (1 : ℝ) • v l + (c + 1) • v m = 0 := by
      rw [one_smul, add_smul, one_smul, ← h]
      calc v l + (v k + v i + v m) = v i + v k + v m + v l := by abel
        _ = 0 := hSum4
    exact one_ne_zero (superbase_pair_indep b hv hlm _ _ hRel).1
  constructor
  · intro h
    have := congrFun h k
    rw [hwk, Function.comp_apply] at this
    exact key 1 _ (by rw [this, one_smul])
  · intro h
    have := congrFun h k
    rw [hwk, Pi.neg_apply, Function.comp_apply] at this
    exact key (-1) _ (by rw [this, neg_one_smul])

/-- **Uniqueness criterion.** An obtuse superbase of a lattice in `ℝ³` is unique up to permutation
and global sign if and only if all six of its Selling parameters are nonzero. -/
theorem obtuse_superbase_unique_iff
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) :
    (∀ w, IsSuperbase (span ℤ (Set.range b)) w → IsObtuseSuperbase w →
        ∃ σ : Equiv.Perm (Fin 4), w = v ∘ σ ∨ w = -(v ∘ σ)) ↔
      ∀ i j, i ≠ j → ⟪v i, v j⟫ ≠ 0 := by
  constructor
  · intro hUniq i j hij hZero
    obtain ⟨hw, hwObt, hNot⟩ := obtuse_superbase_not_unique_of_inner_eq_zero b hv hObt hij hZero
    obtain ⟨σ, h | h⟩ := hUniq _ hw hwObt
    · exact (hNot σ).1 h
    · exact (hNot σ).2 h
  · intro hNe w hw hwObt
    exact obtuse_superbase_unique_of_neg b hv hObt
      (fun i j hij => lt_of_le_of_ne (hObt i j hij) (hNe i j hij)) hw hwObt

end Coelestis.SolidState
