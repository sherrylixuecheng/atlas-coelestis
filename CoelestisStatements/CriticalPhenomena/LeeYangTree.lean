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

/-- Inside and outside the unit disk, opposite root spins dominate. -/
theorem LeeYangTree.dominance (t : LeeYangTree) (z : ℂ) :
    (‖z‖ < 1 → ‖(LeeYangTree.ends z t).2‖ < ‖(LeeYangTree.ends z t).1‖) ∧
    (1 < ‖z‖ → ‖(LeeYangTree.ends z t).1‖ < ‖(LeeYangTree.ends z t).2‖) := by
  sorry

theorem LeeYangTree.circle (t : LeeYangTree) {z : ℂ} (h : t.partition z = 0) :
    ‖z‖ = 1 := by
  sorry

end Coelestis.CriticalPhenomena
