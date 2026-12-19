import Mathlib

/-!
# CP-19 · Near-zero resolvent on the punctured three-dimensional cube

The nonnegative integer cube is partitioned by the maximum coordinate.
The shell with maximum n contains exactly (n+1)^3 − n^3 points, including
all ties. With a gap at least c(qn)^2, the q³-weighted contribution
of the entire punctured cube is at most 7 q N / c. The nearest-neighbour
cosine dispersion satisfies this estimate up to the Brillouin boundary.
This gives a uniform near-zero mesh bound in dimension three.
-/

set_option autoImplicit false
open Finset
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

def berlinKacOctantBox (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range n).product ((range n).product (range n))

def berlinKacMaxCoordinate (p : ℕ × ℕ × ℕ) : ℕ := max p.1 (max p.2.1 p.2.2)

noncomputable def berlinKacOctantGap (q : ℝ) (p : ℕ × ℕ × ℕ) : ℝ :=
  2 * (1 - Real.cos (q * p.1)) + 2 * (1 - Real.cos (q * p.2.1)) +
    2 * (1 - Real.cos (q * p.2.2))

private theorem mem_octantBox_iff (p : ℕ × ℕ × ℕ) (n : ℕ) :
    p ∈ berlinKacOctantBox n ↔ berlinKacMaxCoordinate p < n := by
  simp [berlinKacOctantBox, berlinKacMaxCoordinate, max_lt_iff]

private theorem octantBox_subset {m n : ℕ} (h : m ≤ n) :
    berlinKacOctantBox m ⊆ berlinKacOctantBox n := by
  intro p hp
  exact (mem_octantBox_iff p n).mpr (((mem_octantBox_iff p m).mp hp).trans_le h)

private theorem octant_shell_card_bound (n : ℕ) (hn : 1 ≤ n) :
    ((berlinKacOctantBox (n + 1) \ berlinKacOctantBox n).card : ℝ) ≤ 7 * (n : ℝ) ^ 2 := by
  have hsub := octantBox_subset (Nat.le_succ n)
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  simp only [berlinKacOctantBox, product_eq_sprod, card_product, card_range, Nat.cast_mul,
    Nat.cast_succ]
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := mul_nonneg (sub_nonneg.mpr h₁) (show (0 : ℝ) ≤ n by positivity)
  nlinarith only [h₁, h₂]

theorem berlinKac_octant_mesh_bound (N : ℕ) (q c : ℝ) (hq : 0 < q) (hc : 0 < c)
    (gap : ℕ × ℕ × ℕ → ℝ)
    (hgap : ∀ p ∈ berlinKacOctantBox (N + 1) \ berlinKacOctantBox 1,
      c * (q * berlinKacMaxCoordinate p) ^ 2 ≤ gap p) :
    q ^ 3 * ∑ p ∈ berlinKacOctantBox (N + 1) \ berlinKacOctantBox 1, (gap p)⁻¹ ≤
      7 * q * N / c := by
  let S := berlinKacOctantBox (N + 1) \ berlinKacOctantBox 1
  have hMaps : ∀ p ∈ S, berlinKacMaxCoordinate p ∈ Icc 1 N := by
    intro p hp
    have hp' := mem_sdiff.mp hp
    have h₁ := not_lt.mp (mt (mem_octantBox_iff p 1).mpr hp'.2)
    have h₂ := (mem_octantBox_iff p (N + 1)).mp hp'.1
    exact mem_Icc.mpr ⟨h₁, Nat.le_of_lt_succ h₂⟩
  have hShell (n : ℕ) (hn : n ∈ Icc 1 N) :
      (∑ p ∈ S with berlinKacMaxCoordinate p = n, (gap p)⁻¹) ≤ 7 / (c * q ^ 2) := by
    let F := S.filter (fun p => berlinKacMaxCoordinate p = n)
    have hfn : F ⊆ berlinKacOctantBox (n + 1) \ berlinKacOctantBox n := by
      intro p hp
      have e := (mem_filter.mp hp).2
      apply mem_sdiff.mpr
      simp only [mem_octantBox_iff, e]
      exact ⟨Nat.lt_succ_self n, lt_irrefl n⟩
    have hn₁ := (mem_Icc.mp hn).1
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn₁)
    have hb : 0 < c * (q * (n : ℝ)) ^ 2 := by positivity
    change (∑ p ∈ F, (gap p)⁻¹) ≤ _
    calc
      _ ≤ ∑ _p ∈ F, (c * (q * (n : ℝ)) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpS, he⟩ := mem_filter.mp hp
        have hpG := hgap p hpS
        rw [he] at hpG
        exact (inv_le_inv₀ (hb.trans_le hpG) hb).mpr hpG
      _ ≤ (7 * (n : ℝ) ^ 2) * (c * (q * n) ^ 2)⁻¹ := by
        rw [sum_const, nsmul_eq_mul]
        have hcard : (F.card : ℝ) ≤
            ((berlinKacOctantBox (n + 1) \ berlinKacOctantBox n).card : ℝ) := by
          exact_mod_cast card_le_card hfn
        exact mul_le_mul_of_nonneg_right (hcard.trans (octant_shell_card_bound n hn₁))
          (inv_nonneg.mpr hb.le)
      _ = _ := by field_simp [hq.ne', hc.ne', hn₀.ne']
  change q ^ 3 * ∑ p ∈ S, (gap p)⁻¹ ≤ _
  rw [← sum_fiberwise_of_maps_to hMaps (fun p => (gap p)⁻¹)]
  calc
    _ ≤ q ^ 3 * ∑ _n ∈ Icc 1 N, 7 / (c * q ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hShell) (by positivity)
    _ = _ := by
      simp [Nat.card_Icc, nsmul_eq_mul]
      field_simp [hq.ne', hc.ne']

theorem berlinKac_cosine_octant_mesh_bound (N : ℕ) (q : ℝ) (hq : 0 < q)
    (hzone : q * N ≤ Real.pi) :
    q ^ 3 * ∑ p ∈ berlinKacOctantBox (N + 1) \ berlinKacOctantBox 1,
      (berlinKacOctantGap q p)⁻¹ ≤ 7 * q * N / (4 / Real.pi ^ 2) := by
  apply berlinKac_octant_mesh_bound N q (4 / Real.pi ^ 2) hq (by positivity)
  intro p hp
  have hm : berlinKacMaxCoordinate p ≤ N :=
    Nat.le_of_lt_succ ((mem_octantBox_iff p (N + 1)).mp (mem_sdiff.mp hp).1)
  have hterm (j : ℕ) (hj : j ≤ N) :
      4 / Real.pi ^ 2 * (q * j) ^ 2 ≤ 2 * (1 - Real.cos (q * j)) := by
    have hcast : (j : ℝ) ≤ N := by exact_mod_cast hj
    have hpj : |q * (j : ℝ)| ≤ Real.pi := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hcast hq.le).trans hzone
    have h := Real.cos_le_one_sub_mul_cos_sq hpj
    rw [show (4 : ℝ) / Real.pi ^ 2 = 2 * (2 / Real.pi ^ 2) by ring]
    nlinarith only [h]
  have hnonneg (j : ℕ) : 0 ≤ 2 * (1 - Real.cos (q * j)) := by
    linarith [Real.cos_le_one (q * j)]
  have hmax := hterm (berlinKacMaxCoordinate p) hm
  unfold berlinKacMaxCoordinate at hmax ⊢
  unfold berlinKacOctantGap
  by_cases h : p.1 ≤ max p.2.1 p.2.2
  · rw [max_eq_right h] at hmax ⊢
    by_cases h' : p.2.1 ≤ p.2.2
    · rw [max_eq_right h'] at hmax ⊢
      linarith [hnonneg p.1, hnonneg p.2.1]
    · rw [max_eq_left (le_of_not_ge h')] at hmax ⊢
      linarith [hnonneg p.1, hnonneg p.2.2]
  · rw [max_eq_left (le_of_not_ge h)] at hmax ⊢
    linarith [hnonneg p.2.1, hnonneg p.2.2]

end Coelestis.CriticalPhenomena
