import Coelestis.Elasticity.DislocationPileUpTip
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# EA-13 · Comparison and uniqueness of ordered finite dislocation pile-ups

Like dislocations glide on a common straight slip line with a positive reciprocal
interaction coefficient and a common applied stress. The first site is pinned.
For two strictly ordered configurations, a positive maximum of their position
difference, given ordered pinned positions, makes the corresponding mobile
driving stress strictly larger in the first configuration. This proves comparison
and therefore uniqueness at fixed pin and force balance. Existence, continuum
limits, and the grain-size dependence of the number of dislocations remain separate.

For the straight slip-line model see Eshelby, Frank and Nabarro (1951),
DOI 10.1080/14786445108561060.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.Elasticity

/-- Ordered pin positions and ordered mobile driving stresses imply ordered positions. -/
theorem discretePileUp_position_comparison {n : ℕ} (x y : Fin (n + 1) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hx : StrictMono x) (hy : StrictMono y) (hPin : x 0 ≤ y 0)
    (hDrive : ∀ i : Fin (n + 1), i ≠ 0 →
      discretePileUpDrive x A τ i ≤ discretePileUpDrive y A τ i) :
    ∀ i : Fin (n + 1), x i ≤ y i := by
  intro i
  by_contra! hi
  obtain ⟨k, _, hMax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin (n + 1) ↦ x j - y j) Finset.univ_nonempty
  have hDiff (j : Fin (n + 1)) : x j - y j ≤ x k - y k :=
    hMax j (Finset.mem_univ j)
  have hStrict : x 0 - y 0 < x k - y k :=
    (sub_nonpos.mpr hPin).trans_lt ((sub_pos.mpr hi).trans_le (hDiff i))
  have hk : k ≠ 0 := by
    intro h
    subst k
    exact (lt_irrefl _ hStrict)
  have hGap (j : Fin (n + 1)) : y k - y j ≤ x k - x j := by
    linarith only [hDiff j]
  have hTerm (j : Fin (n + 1)) : A / (x k - x j) ≤ A / (y k - y j) := by
    rcases lt_trichotomy j k with hj | rfl | hj
    · exact div_le_div_of_nonneg_left hA.le (sub_pos.mpr (hy hj)) (hGap j)
    · simp
    · have hRev : x j - x k ≤ y j - y k := by linarith only [hGap j]
      have hPos : 0 < x j - x k := sub_pos.mpr (hx hj)
      rw [show x k - x j = -(x j - x k) by ring,
        show y k - y j = -(y j - y k) by ring, div_neg, div_neg]
      exact neg_le_neg (div_le_div_of_nonneg_left hA.le hPos hRev)
  have hFirst : A / (x k - x 0) < A / (y k - y 0) := by
    have hkPos : (0 : Fin (n + 1)) < k := lt_of_le_of_ne (Fin.zero_le k) hk.symm
    exact div_lt_div_of_pos_left hA (sub_pos.mpr (hy hkPos)) (by linarith only [hStrict])
  have hSum : (∑ j, A / (x k - x j)) < ∑ j, A / (y k - y j) :=
    Finset.sum_lt_sum (fun j _ ↦ hTerm j) ⟨0, Finset.mem_univ 0, hFirst⟩
  have hDriveK := hDrive k hk
  unfold discretePileUpDrive at hDriveK
  linarith only [hSum, hDriveK]

/-- Strictly ordered mobile equilibria with a common pinned position coincide. -/
theorem discretePileUp_equilibrium_unique {n : ℕ} (x y : Fin (n + 1) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hx : StrictMono x) (hy : StrictMono y) (hPin : x 0 = y 0)
    (hX : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0)
    (hY : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive y A τ i = 0) :
    x = y := by
  have hXY := discretePileUp_position_comparison x y A τ hA hx hy hPin.le
    (fun i hi ↦ by simp [hX i hi, hY i hi])
  have hYX := discretePileUp_position_comparison y x A τ hA hy hx hPin.ge
    (fun i hi ↦ by simp [hY i hi, hX i hi])
  exact funext (fun i ↦ le_antisymm (hXY i) (hYX i))

end Coelestis.Elasticity
