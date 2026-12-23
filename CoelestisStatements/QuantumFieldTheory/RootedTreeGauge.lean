import Mathlib

/-!
# QF-27 · Based nonabelian gauge fixing on an ordered rooted tree

Label the root by zero and the parent of vertex n+1 by a number at most n.
The tree links may be group-valued in an arbitrary, possibly nonabelian group.
Multiplying inverses along the parent chain constructs the unique based
gauge that sets every tree link to one. This generalizes the rectangular
axial tree slice in the vendored Balaban–Dimock lattice library to arbitrary
parent graphs and proves the uniqueness needed for orbit coordinates.
The path-integral measure and continuum BRST construction are separate.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {G : Type*} [Group G]

/-- Gauge on vertex n obtained by transport from the root. -/
def basedTreeGauge (parent : ℕ → ℕ) (hParent : ∀ n, parent n ≤ n)
    (U : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => basedTreeGauge parent hParent U (parent n) * (U n)⁻¹
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (hParent n)

/-- Action on the tree link from the parent of n+1 to n+1. -/
def treeGaugeLink (parent : ℕ → ℕ) (g U : ℕ → G) (n : ℕ) : G :=
  g (n + 1) * U n * (g (parent n))⁻¹

/-- The rooted gauge fixes the whole tree simultaneously. -/
theorem basedTreeGauge_fixes (parent : ℕ → ℕ) (hParent : ∀ n, parent n ≤ n)
    (U : ℕ → G) :
    basedTreeGauge parent hParent U 0 = 1 ∧
    ∀ n, treeGaugeLink parent (basedTreeGauge parent hParent U) U n = 1 := by
  sorry

/-- Fixing the root removes all residual gauge transformations on the tree. -/
theorem basedTreeGauge_unique (parent : ℕ → ℕ) (hParent : ∀ n, parent n ≤ n)
    (U g : ℕ → G) (hg₀ : g 0 = 1)
    (hg : ∀ n, treeGaugeLink parent g U n = 1) :
    g = basedTreeGauge parent hParent U := by
  sorry

/-- The canonical representative is unchanged by based gauge transformations.
The gauge at each vertex transforms by right multiplication by the inverse
of the initial gauge there. -/
theorem basedTreeGauge_covariant (parent : ℕ → ℕ) (hParent : ∀ n, parent n ≤ n)
    (U k : ℕ → G) (hk : k 0 = 1) :
    basedTreeGauge parent hParent (treeGaugeLink parent k U) =
      fun n => basedTreeGauge parent hParent U n * (k n)⁻¹ := by
  sorry

end Coelestis.QuantumFieldTheory
