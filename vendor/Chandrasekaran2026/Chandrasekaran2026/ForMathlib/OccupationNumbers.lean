/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Weight

/-! # Counting bosonic occupation configurations below a budget -/

@[expose] public section

namespace OccupationNumbers

open Finset

variable {ι : Type*}

lemma mul_le_weight {ν : ι → ℝ} (hν : ∀ i, 0 < ν i) (n : ι →₀ ℕ) {i : ι}
    (hi : i ∈ n.support) : (n i : ℝ) * ν i ≤ Finsupp.weight ν n := by
  rw [Finsupp.weight_apply, Finsupp.sum, ← nsmul_eq_mul]
  exact Finset.single_le_sum (f := fun j => n j • ν j)
    (fun j _ => nsmul_nonneg (hν j).le _) hi

lemma support_subset_cheap {ν : ι → ℝ} {Q : ℝ} {n : ι →₀ ℕ} (hν : ∀ i, 0 < ν i)
    (hn : Finsupp.weight ν n ≤ Q) : ∀ i ∈ n.support, ν i ≤ Q := fun _ hi =>
  (Finsupp.le_weight_of_ne_zero (w := ν) (fun j => (hν j).le)
    (Finsupp.mem_support_iff.mp hi)).trans hn

lemma finite_admitted {ν : ι → ℝ} {Q : ℝ} (hν : ∀ i, 0 < ν i)
    (hcheap : Set.Finite {i | ν i ≤ Q}) : Set.Finite {n : ι →₀ ℕ | Finsupp.weight ν n ≤ Q} := by
  classical
  set F := hcheap.toFinset
  let g : ι →₀ ℕ := ∑ i ∈ F, Finsupp.single i ⌊Q / ν i⌋₊
  refine (Set.finite_Iic g).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  intro j
  by_cases hj : j ∈ n.support
  · have hjF : j ∈ F := by
      simpa [F] using support_subset_cheap hν hn j hj
    have hg : g j = ⌊Q / ν j⌋₊ := by
      simp [g, Finset.sum_apply', Finsupp.single_apply, hjF]
    rw [hg]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (hν j)]
    exact (mul_le_weight hν n hj).trans hn
  · rw [Finsupp.notMem_support_iff.mp hj]
    exact Nat.zero_le _

lemma card_le_of_forall_cost_le [Fintype ι] {ν : ι → ℝ} {Q : ℝ} (hν : ∀ i, 0 < ν i)
    {β : ℝ} (hβ : 0 < β) (S : Finset (ι → ℕ)) (hS : ∀ n ∈ S, ∑ i, (n i : ℝ) * ν i ≤ Q) :
    (S.card : ℝ) ≤ Real.exp (β * Q) * ∏ i, (1 - Real.exp (-β * ν i))⁻¹ := by
  classical
  set r : ι → ℝ := fun i => Real.exp (-β * ν i) with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i => (Real.exp_pos _).le
  have hr1 : ∀ i, r i < 1 := fun i => Real.exp_lt_one_iff.mpr (by nlinarith [hν i])
  set K : ℕ := S.sup fun n => univ.sup n
  have hbox : S ⊆ Fintype.piFinset fun _ => range (K + 1) := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_range, Nat.lt_succ_iff]
    exact (Finset.le_sup (f := n) (mem_univ i)).trans
      (Finset.le_sup (f := fun n => univ.sup n) hn)
  have hweight : ∀ n : ι → ℕ,
      Real.exp (β * Q) * ∏ i, r i ^ n i = Real.exp (β * (Q - ∑ i, (n i : ℝ) * ν i)) := by
    intro n
    have : ∀ i, r i ^ n i = Real.exp (-β * ((n i : ℝ) * ν i)) := by
      intro i
      rw [hr, ← Real.exp_nat_mul]
      ring_nf
    rw [Finset.prod_congr rfl fun i _ => this i, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [neg_mul]
  calc (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ S, Real.exp (β * Q) * ∏ i, r i ^ n i := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [hweight]
      exact Real.one_le_exp (mul_nonneg hβ.le (sub_nonneg.mpr (hS n hn)))
    _ ≤ ∑ n ∈ Fintype.piFinset (fun _ => range (K + 1)), Real.exp (β * Q) * ∏ i, r i ^ n i :=
      Finset.sum_le_sum_of_subset_of_nonneg hbox fun n _ _ =>
        mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => pow_nonneg (hr0 i) _)
    _ = Real.exp (β * Q) * ∏ i, ∑ k ∈ range (K + 1), r i ^ k := by
      rw [← Finset.mul_sum, Finset.prod_univ_sum]
    _ ≤ Real.exp (β * Q) * ∏ i, (1 - r i)⁻¹ := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ => pow_nonneg (hr0 i) _)
        fun i _ => ?_
      rw [← tsum_geometric_of_lt_one (hr0 i) (hr1 i)]
      exact Summable.sum_le_tsum _ (fun k _ => pow_nonneg (hr0 i) k)
        (summable_geometric_of_lt_one (hr0 i) (hr1 i))

lemma card_admitted_le [Fintype ι] {ν : ι → ℝ} {Q : ℝ} (hν : ∀ i, 0 < ν i) {β : ℝ}
    (hβ : 0 < β) :
    ((finite_admitted hν (Set.toFinite {i | ν i ≤ Q})).toFinset.card : ℝ) ≤
      Real.exp (β * Q) * ∏ i, (1 - Real.exp (-β * ν i))⁻¹ := by
  classical
  set T := (finite_admitted hν (Set.toFinite {i | ν i ≤ Q})).toFinset
  have hinj : Set.InjOn (fun n : ι →₀ ℕ => (n : ι → ℕ)) T :=
    fun _ _ _ _ h => DFunLike.coe_injective h
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_of_forall_cost_le hν hβ _ fun n hn => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.weight_eq_sum] at hm
  simpa [nsmul_eq_mul] using hm

lemma log_card_admitted_le [Fintype ι] {ν : ι → ℝ} {Q : ℝ} (hν : ∀ i, 0 < ν i)
    (hQ : 0 ≤ Q) {β : ℝ} (hβ : 0 < β) :
    Real.log ((finite_admitted hν (Set.toFinite {i | ν i ≤ Q})).toFinset.card) ≤
      β * Q - ∑ i, Real.log (1 - Real.exp (-β * ν i)) := by
  have hpos : ∀ i, 0 < 1 - Real.exp (-β * ν i) := fun i =>
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hν i]))
  have hR : 0 < Real.exp (β * Q) * ∏ i, (1 - Real.exp (-β * ν i))⁻¹ :=
    mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => inv_pos.mpr (hpos i))
  set c := ((finite_admitted hν (Set.toFinite {i | ν i ≤ Q})).toFinset.card : ℝ)
  have hlog : Real.log (Real.exp (β * Q) * ∏ i, (1 - Real.exp (-β * ν i))⁻¹) =
      β * Q - ∑ i, Real.log (1 - Real.exp (-β * ν i)) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (Finset.prod_pos fun i _ => inv_pos.mpr (hpos i)).ne',
      Real.log_exp, Real.log_prod fun i _ => (inv_pos.mpr (hpos i)).ne']
    simp only [Real.log_inv, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hmem : (0 : ι →₀ ℕ) ∈ (finite_admitted hν (Set.toFinite {i | ν i ≤ Q})).toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    simpa using hQ
  have h0 : 0 < c := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
  rw [← hlog]
  exact Real.log_le_log h0 (card_admitted_le hν hβ)

lemma exists_beta_bound {A Q : ℝ} (hA : 0 < A) (hQ : 0 < Q) :
    ∃ β > 0, β * Q + A / β ^ 3 = 4 / 3 ^ (3/4 : ℝ) * (A * Q ^ 3) ^ (1/4 : ℝ) := by
  set t := (A * Q ^ 3) ^ (1/4 : ℝ) with ht
  set c := (3 : ℝ) ^ (1/4 : ℝ) with hc
  have hAQ : 0 < A * Q ^ 3 := by positivity
  have ht0 : 0 < t := Real.rpow_pos_of_pos hAQ _
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have ht4 : t ^ 4 = A * Q ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hAQ.le]
    norm_num
  have hc4 : c ^ 4 = 3 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hc3 : (3 : ℝ) ^ (3/4 : ℝ) = c ^ 3 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨c * t / Q, by positivity, ?_⟩
  rw [hc3]
  field_simp
  have hA' : A = t ^ 4 / Q ^ 3 := by
    field_simp
    linarith
  rw [hA']
  field_simp
  linear_combination hc4

end OccupationNumbers
