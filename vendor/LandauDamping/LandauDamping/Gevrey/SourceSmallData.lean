import LandauDamping.Gevrey.SmallDataAt

/-!
# Smallness in the source's unweighted Gevrey norm

The public budget uses polynomial order zero at the advertised radius `P.lam1`.
Finiteness is explicit because `ENNReal.toReal` alone does not distinguish an infinite energy
from zero. The internal polynomial weight is paid for by the existing strict radius surplus.
-/

namespace LandauDamping

open CylinderFourier MultiIndex PeriodicBox
open scoped ENNReal

variable {d : ℕ}

/-- The finite source Gevrey norm sum, bounded by a positive scale. -/
structure SourceSmallData (P : LDParameters d)
    (fin : (Fin d → ℕ) → CoeffIndex d d → ℂ) (eps0 : ℝ) : Prop where
  eps_pos : 0 < eps0
  finite : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s) (fin alpha) ≠ ⊤
  budget : ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s) (fin alpha)).toReal ≤ eps0

/-- Convert the source budget to the internal one at a strict lower radius, with a constant
independent of the coefficient family. -/
theorem SourceSmallData.to_smallDataAt {P : LDParameters d}
    {fin : (Fin d → ℕ) → CoeffIndex d d → ℂ} {eps0 mu : ℝ}
    (h : SourceSmallData P fin eps0) (hmu : 0 ≤ mu) (hgap : mu < P.lam1) :
    SmallDataAt P mu fin (sharpAbsorbConst P mu * eps0) := by
  exact smallDataAt_of_sourceBudget P hmu hgap h.eps_pos h.finite h.budget

end LandauDamping
