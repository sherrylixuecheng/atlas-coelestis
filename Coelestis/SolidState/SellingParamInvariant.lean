import Coelestis.SolidState.SellingDeloneClosure

/-!
# The Selling parameters of a lattice (SS-11)

**Theory.** The six Selling parameters `p_ij = -⟪vᵢ, vⱼ⟫` of an obtuse superbase `v` of a lattice
`L ⊆ ℝ³` (Conway and Sloane call them the conorms) depend on the choice of obtuse superbase only
up to rearrangement: any two obtuse superbases of the same lattice have the same multiset of
Selling parameters (`sellingParam_multiset_eq`). In particular the number of vanishing Selling
parameters is a lattice invariant, although the Selling graph itself is not (the cubic lattice
has a star and a path superbase).

**Setting.** `L = span ℤ (Set.range b)` for a real basis `b` of `EuclideanSpace ℝ (Fin 3)`, with
the notions of `SellingReduction`, `SellingObtuseUniqueness` and `SellingDeloneClosure`.

**Proof.** Every obtuse superbase lies in the Delone class of any other (SS-11 converse,
`obtuse_superbase_deloneReach`). The sum `Σ_{i ≠ j} g(-⟪vᵢ, vⱼ⟫)` over ordered pairs is unchanged
by permutations (reindexing) and by the sign change. Under a Delone move at `(i, j)` with
`⟪vᵢ, vⱼ⟫ = 0`, the new parameters are the old ones with `p_ip` and `p_iq` exchanged
(SS-11.22), so the sum is unchanged. Taking `g` an indicator gives equal multiplicities.

**Not covered.** Holohedries for the zero patterns, the 24 Delaunay sorts and the Bravais types.

Catalogue id: SS-11 (partial). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-- Sum of `g` over the inner products of ordered pairs of distinct vectors. -/
private noncomputable def pairSum (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (g : ℝ → ℕ) : ℕ :=
  ∑ i, ∑ j, if i = j then 0 else g (-⟪v i, v j⟫)

private theorem pairSum_eq (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (g : ℝ → ℕ) :
    pairSum v g = (∑ m, g (sellingParam v m)) + ∑ m, g (sellingParam v m) := by
  have c : ∀ a b : Fin 4, ⟪v a, v b⟫ = ⟪v b, v a⟫ := fun a b => real_inner_comm _ _
  have f0 : sbFst 0 = 0 := rfl
  have f1 : sbFst 1 = 0 := rfl
  have f2 : sbFst 2 = 0 := rfl
  have f3 : sbFst 3 = 1 := rfl
  have f4 : sbFst 4 = 1 := rfl
  have f5 : sbFst 5 = 2 := rfl
  have s0 : sbSnd 0 = 1 := rfl
  have s1 : sbSnd 1 = 2 := rfl
  have s2 : sbSnd 2 = 3 := rfl
  have s3 : sbSnd 3 = 2 := rfl
  have s4 : sbSnd 4 = 3 := rfl
  have s5 : sbSnd 5 = 3 := rfl
  simp only [pairSum, sellingParam, Fin.sum_univ_four, Fin.sum_univ_six, f0, f1, f2, f3, f4, f5,
    s0, s1, s2, s3, s4, s5]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  rw [c 1 0, c 2 0, c 3 0, c 2 1, c 3 1, c 3 2]
  ring

private theorem pairSum_comp_perm (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (σ : Equiv.Perm (Fin 4))
    (g : ℝ → ℕ) : pairSum (v ∘ σ) g = pairSum v g := by
  let F : Fin 4 → Fin 4 → ℕ := fun a b => if a = b then 0 else g (-⟪v a, v b⟫)
  have hF : ∀ i j, (if i = j then 0 else g (-⟪(v ∘ σ) i, (v ∘ σ) j⟫)) = F (σ i) (σ j) := by
    intro i j
    simp [F, σ.injective.eq_iff]
  simp only [pairSum, hF]
  rw [Equiv.sum_comp σ (fun a => ∑ j, F a (σ j))]
  exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp σ (F a)

private theorem pairSum_neg (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (g : ℝ → ℕ) :
    pairSum (-v) g = pairSum v g := by
  simp [pairSum, inner_neg_left, inner_neg_right]

private theorem sum_four_distinct' (f : Fin 4 → ℕ) {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ m, f m = f a + f b + f c + f d := by
  rw [Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all <;> ring

private theorem exists_two_others : ∀ i j : Fin 4, i ≠ j →
    ∃ p q : Fin 4, p ≠ i ∧ p ≠ j ∧ q ≠ i ∧ q ≠ j ∧ p ≠ q := by
  decide

private theorem pairSum_sellingMove {u : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ k, u k = 0)
    {i j : Fin 4} (hij : i ≠ j) (hZero : ⟪u i, u j⟫ = 0) (g : ℝ → ℕ) :
    pairSum (sellingMove u i j) g = pairSum u g := by
  obtain ⟨p, q, hpi, hpj, hqi, hqj, hpq⟩ := exists_two_others i j hij
  obtain ⟨e1, e2, e3, e4⟩ := inner_sellingMove_cases hSum hij hpi hpj hqi hqj hpq
  obtain ⟨-, e5, e6, -⟩ := inner_sellingMove_cases hSum hij hqi hqj hpi hpj (Ne.symm hpq)
  set M := sellingMove u i j
  have expand : ∀ w : Fin 4 → EuclideanSpace ℝ (Fin 3), pairSum w g =
      g (-⟪w i, w j⟫) + g (-⟪w i, w p⟫) + g (-⟪w i, w q⟫) +
      (g (-⟪w j, w i⟫) + g (-⟪w j, w p⟫) + g (-⟪w j, w q⟫)) +
      (g (-⟪w p, w i⟫) + g (-⟪w p, w j⟫) + g (-⟪w p, w q⟫)) +
      (g (-⟪w q, w i⟫) + g (-⟪w q, w j⟫) + g (-⟪w q, w p⟫)) := by
    intro w
    unfold pairSum
    rw [sum_four_distinct' _ hij (Ne.symm hpi) (Ne.symm hqi) (Ne.symm hpj) (Ne.symm hqj) hpq]
    simp only [sum_four_distinct' _ hij (Ne.symm hpi) (Ne.symm hqi) (Ne.symm hpj) (Ne.symm hqj)
      hpq, hij, hij.symm, hpi, hpj, hqi, hqj, hpq, Ne.symm hpq, hpi.symm, hpj.symm,
      hqi.symm, hqj.symm, ↓reduceIte]
    ring
  rw [expand M, expand u]
  rw [real_inner_comm (M i) (M j), real_inner_comm (M i) (M p), real_inner_comm (M i) (M q),
    real_inner_comm (M j) (M p), real_inner_comm (M j) (M q), real_inner_comm (M p) (M q),
    real_inner_comm (u i) (u j), real_inner_comm (u i) (u p), real_inner_comm (u i) (u q),
    real_inner_comm (u j) (u p), real_inner_comm (u j) (u q), real_inner_comm (u p) (u q)]
  have hZ' : ⟪u j, u i⟫ = 0 := by rw [real_inner_comm]; exact hZero
  rw [e1, e2, e3, e4, e5, e6, hZ', hZero]
  simp only [neg_zero, add_zero, zero_add, sub_zero]
  ring

/-- Summed over the Delone class: sums of any function of the Selling parameters agree. -/
private theorem sum_sellingParam_of_deloneReach {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hSum : ∑ k, v k = 0) (h : DeloneReach v w) (g : ℝ → ℕ) :
    (∑ k, w k = 0) ∧ pairSum w g = pairSum v g := by
  induction h with
  | refl => exact ⟨hSum, rfl⟩
  | perm σ _ ih =>
    refine ⟨?_, (pairSum_comp_perm _ σ g).trans ih.2⟩
    rw [← ih.1]
    exact Equiv.sum_comp σ _
  | neg _ ih =>
    refine ⟨?_, (pairSum_neg _ g).trans ih.2⟩
    simp [Finset.sum_neg_distrib, ih.1]
  | move _ hij hZero ih =>
    refine ⟨?_, (pairSum_sellingMove ih.1 hij hZero g).trans ih.2⟩
    rw [sum_sellingMove _ hij, ih.1]

/-- **The Selling parameters are a lattice invariant (as a multiset).** Any two obtuse superbases
of the same lattice in `ℝ³` have the same multiset of six Selling parameters. -/
theorem sellingParam_multiset_eq
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) :
    Finset.univ.val.map (sellingParam w) = Finset.univ.val.map (sellingParam v) := by
  have hR := obtuse_superbase_deloneReach b hv hObt hw hwObt
  have key : ∀ (u : Fin 4 → EuclideanSpace ℝ (Fin 3)) (a : ℝ),
      Multiset.count a (Finset.univ.val.map (sellingParam u)) =
        ∑ m, if a = sellingParam u m then 1 else 0 := by
    intro u a
    rw [Multiset.count_map, ← Finset.card_filter]
    rfl
  ext a
  have h := (sum_sellingParam_of_deloneReach hv.1 hR (fun t => if a = t then 1 else 0)).2
  rw [pairSum_eq, pairSum_eq] at h
  rw [key, key]
  omega

/-- **The number of vanishing Selling parameters is a lattice invariant.** -/
theorem card_sellingParam_eq_zero_eq
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) :
    (Finset.univ.filter fun m => sellingParam w m = 0).card =
      (Finset.univ.filter fun m => sellingParam v m = 0).card := by
  have h := congrArg (Multiset.count (0 : ℝ)) (sellingParam_multiset_eq b hv hObt hw hwObt)
  rw [Multiset.count_map, Multiset.count_map] at h
  have hc : ∀ u : Fin 4 → EuclideanSpace ℝ (Fin 3),
      (Finset.univ.filter fun m => sellingParam u m = 0).card =
        Multiset.card (Multiset.filter (fun m => (0 : ℝ) = sellingParam u m) Finset.univ.val) := by
    intro u
    rw [Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun m _ => eq_comm
  rw [hc, hc]
  exact h

end Coelestis.SolidState
