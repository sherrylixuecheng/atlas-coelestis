import LandauDamping.Gevrey.Radius

/-!
# The low-level datum radius

This module isolates the arithmetic radius used for initial data so low Gevrey modules can use it
without importing the high-level existence and admissibility layers.
-/

namespace LandauDamping

namespace Limit

noncomputable section

variable {d : ℕ}

/-- The initial-datum radius, strictly between the solution radius at zero and `P.lam1`. -/
def datumRadius (P : LDParameters d) : ℝ := (3 * P.lam1 + lam P 0) / 4

theorem datumRadius_eq (P : LDParameters d) :
    datumRadius P = (3 * P.lam1 + lam P 0) / 4 := rfl

theorem lam_zero_lt_datumRadius (P : LDParameters d) : lam P 0 < datumRadius P := by
  have h : lam P 0 < P.lam1 := lam_zero_lt_lam1 P
  rw [datumRadius_eq]
  linarith

theorem datumRadius_lt_lam1 (P : LDParameters d) : datumRadius P < P.lam1 := by
  have h : lam P 0 < P.lam1 := lam_zero_lt_lam1 P
  rw [datumRadius_eq]
  linarith

theorem datumRadius_nonneg (P : LDParameters d) : 0 ≤ datumRadius P := by
  exact (lt_trans (lam_pos P 0) (lam_zero_lt_datumRadius P)).le

theorem datumRadius_pos (P : LDParameters d) : 0 < datumRadius P :=
  lt_trans (lam_pos P 0) (lam_zero_lt_datumRadius P)

end

end Limit

end LandauDamping
