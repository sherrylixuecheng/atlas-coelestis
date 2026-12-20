import Mathlib

/-!
# CP-21 · Correlation factorization at an articulation spin

At zero external field, conditioning on one separating Ising spin
factorizes the two sides. Global spin flip on each side interchanges
the two conditional distributions and reverses odd observables.
For arbitrary finite sides, the two-point function is then the exact
product of the correlations with the articulation spin. The general
separator with several spins needs an inequality in place of this
one-spin factorization.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

theorem simon_lieb_articulation_factorization {L R : Type*} [Fintype L] [Fintype R]
    (flipL : L ≃ L) (flipR : R ≃ R)
    (u : L → ℝ) (v : R → ℝ) (wL : Bool → L → ℝ) (wR : Bool → R → ℝ)
    (hL : ∀ x, wL false x = wL true (flipL x))
    (hR : ∀ y, wR false y = wR true (flipR y))
    (hu : ∀ x, u (flipL x) = -u x) (hv : ∀ y, v (flipR y) = -v y)
    (hZL : ∑ x, wL true x ≠ 0) (hZR : ∑ y, wR true y ≠ 0) :
    let Z := ∑ b : Bool, (∑ x, wL b x) * (∑ y, wR b y)
    let AB := (∑ b : Bool, (∑ x, wL b x * u x) * (∑ y, wR b y * v y)) / Z
    let AM := (∑ b : Bool, (if b then 1 else -1) *
      (∑ x, wL b x * u x) * ∑ y, wR b y) / Z
    let MB := (∑ b : Bool, (if b then 1 else -1) *
      (∑ x, wL b x) * ∑ y, wR b y * v y) / Z
    AB = AM * MB := by
  have hZ₁ : (∑ x, wL false x) = ∑ x, wL true x := by
    simp_rw [hL]
    exact flipL.sum_comp (wL true)
  have hZ₂ : (∑ y, wR false y) = ∑ y, wR true y := by
    simp_rw [hR]
    exact flipR.sum_comp (wR true)
  have hU : (∑ x, wL false x * u x) = -(∑ x, wL true x * u x) := by
    simp_rw [hL]
    have h := flipL.sum_comp (fun x => wL true x * u x)
    simp only [hu, mul_neg, Finset.sum_neg_distrib] at h
    linarith
  have hV : (∑ y, wR false y * v y) = -(∑ y, wR true y * v y) := by
    simp_rw [hR]
    have h := flipR.sum_comp (fun y => wR true y * v y)
    simp only [hv, mul_neg, Finset.sum_neg_distrib] at h
    linarith
  dsimp only
  simp only [Fintype.sum_bool, hZ₁, hZ₂, hU, hV, if_true, Bool.false_eq_true, if_false]
  have hne : (∑ x, wL true x) * (∑ y, wR true y) +
      (∑ x, wL true x) * (∑ y, wR true y) ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hZL hZR)
  field_simp [hne] <;> ring

theorem simon_lieb_articulation_zero_observable {L R : Type*} [Fintype L] [Fintype R]
    (flipL : L ≃ L) (flipR : R ≃ R)
    (wL : Bool → L → ℝ) (wR : Bool → R → ℝ)
    (hL : ∀ x, wL false x = wL true (flipL x))
    (hR : ∀ y, wR false y = wR true (flipR y))
    (hZL : ∑ x, wL true x ≠ 0) (hZR : ∑ y, wR true y ≠ 0) :
    ((∑ b : Bool, (if b then 1 else -1) * (∑ x, wL b x) * ∑ y, wR b y) /
      (∑ b : Bool, (∑ x, wL b x) * (∑ y, wR b y))) = 0 ∧
      (∑ b : Bool, (∑ x, wL b x) * (∑ y, wR b y)) ≠ 0 := by
  have hZ₁ : (∑ x, wL false x) = ∑ x, wL true x := by
    simp_rw [hL]
    exact flipL.sum_comp (wL true)
  have hZ₂ : (∑ y, wR false y) = ∑ y, wR true y := by
    simp_rw [hR]
    exact flipR.sum_comp (wR true)
  simp only [Fintype.sum_bool, hZ₁, hZ₂, if_true, Bool.false_eq_true, if_false]
  constructor
  · ring
  · rw [← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hZL hZR)

end Coelestis.CriticalPhenomena
