import Mathlib

/-!
# CP-08 · Lee–Yang circle theorem for all finite rooted trees

A join adds a single edge between the roots of two disjoint trees and
retains the first root. Each spin-down vertex contributes z. Each unlike
pair across a bond contributes that edge's own factor in [0,1]. Multiplying
the two conditioned sums implements the two independent spin choices in
the second subtree, with a penalty for disagreement. No cycles are allowed.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

inductive LeeYangTree where
  | vertex
  | join (a : Set.Icc (0 : ℝ) 1) (left right : LeeYangTree)

noncomputable def LeeYangTree.ends (z : ℂ) : LeeYangTree → ℂ × ℂ
  | .vertex => (1, z)
  | .join a l r =>
    let (u,v) := ends z l
    let (p,q) := ends z r
    (u * (p + (a.val : ℂ) * q), v * (q + (a.val : ℂ) * p))

noncomputable def LeeYangTree.partition (t : LeeYangTree) (z : ℂ) : ℂ :=
  (LeeYangTree.ends z t).1 + (LeeYangTree.ends z t).2

private lemma join_dom (a : Set.Icc (0 : ℝ) 1) {u v p q : ℂ}
    (hl : ‖v‖ < ‖u‖) (hr : ‖q‖ < ‖p‖) :
    ‖v * (q + (a.val : ℂ) * p)‖ < ‖u * (p + (a.val : ℂ) * q)‖ := by
  have hdiff : ‖p + (a.val : ℂ) * q‖^2 - ‖q + (a.val : ℂ) * p‖^2 =
      (1 - a.val^2) * (‖p‖^2 - ‖q‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnorm : ‖q + (a.val : ℂ) * p‖ ≤ ‖p + (a.val : ℂ) * q‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply sub_nonneg.mp
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ a.property.1 a.property.2))
      (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg q) (norm_nonneg p)).mpr hr.le))
  have hpos : 0 < ‖p + (a.val : ℂ) * q‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h := congrArg norm (eq_neg_of_add_eq_zero_left he)
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg a.property.1] at h
    exact hr.not_ge (h.trans_le (mul_le_of_le_one_left (norm_nonneg q) a.property.2))
  rw [norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right hl hpos)

/-- Inside and outside the unit disk, opposite root spins dominate. -/
theorem LeeYangTree.dominance (t : LeeYangTree) (z : ℂ) :
    (‖z‖ < 1 → ‖(LeeYangTree.ends z t).2‖ < ‖(LeeYangTree.ends z t).1‖) ∧
    (1 < ‖z‖ → ‖(LeeYangTree.ends z t).1‖ < ‖(LeeYangTree.ends z t).2‖) := by
  induction t with
  | vertex => simp [LeeYangTree.ends]
  | join a l r ihl ihr =>
    constructor
    · intro hz
      exact join_dom a (ihl.1 hz) (ihr.1 hz)
    · intro hz
      exact join_dom a (ihl.2 hz) (ihr.2 hz)

theorem LeeYangTree.circle (t : LeeYangTree) {z : ℂ} (h : t.partition z = 0) :
    ‖z‖ = 1 := by
  unfold LeeYangTree.partition at h
  have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg] at he
  exact le_antisymm (le_of_not_gt fun hgt => ((t.dominance z).2 hgt).ne he)
    (le_of_not_gt fun hlt => ((t.dominance z).1 hlt).ne he.symm)

end Coelestis.CriticalPhenomena
