import LandauDamping.Gevrey.SharpRadius

/-! # Small initial data at a parameterized Gevrey radius -/

namespace LandauDamping

open CylinderFourier MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The three fields of `SmallData`, with the sharp comparison radius made explicit. -/
structure SmallDataAt (P : LDParameters d) (mu : ℝ)
    (fin : (Fin d → ℕ) → CoeffIndex d d → ℂ) (eps0 : ℝ) : Prop where
  eps_pos : 0 < eps0
  finite : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s) (fin alpha) ≠ ⊤
  budget : ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    gevreyNormSharpAt P mu (fin alpha) ≤ eps0

/-- The old `SmallData` predicate is exactly the full-radius specialization. -/
theorem smallDataAt_lam1_iff (P : LDParameters d)
    (fin : (Fin d → ℕ) → CoeffIndex d d → ℂ) (eps0 : ℝ) :
    SmallDataAt P P.lam1 fin eps0 ↔ SmallData P fin eps0 := by
  constructor
  · intro h
    refine ⟨h.eps_pos, h.finite, ?_⟩
    simpa [gevreyNormSharpAt, gevreyNormSharp] using h.budget
  · intro h
    refine ⟨h.eps_pos, h.finite, ?_⟩
    simpa [gevreyNormSharpAt, gevreyNormSharp] using h.budget

/-- Old polynomially weighted small data at `P.lam1` remains small at every smaller radius,
with no change of budget. -/
theorem smallDataAt_of_smallData (P : LDParameters d) {mu : ℝ} (hmu : mu ≤ P.lam1)
    {fin : (Fin d → ℕ) → CoeffIndex d d → ℂ} {eps0 : ℝ}
    (h : SmallData P fin eps0) : SmallDataAt P mu fin eps0 := by
  refine ⟨h.eps_pos, ?_, ?_⟩
  · intro alpha halpha
    exact ne_top_of_le_ne_top (h.finite alpha halpha)
      (weightedCoeffSq_mono_weight (fun k eta =>
        sobolevGevreyWeight_mono_lam hmu (P.sigma + P.b + 5) P.s k eta) (fin alpha))
  · refine le_trans (Finset.sum_le_sum fun alpha halpha => ?_) h.budget
    rw [gevreyNormSharpAt, gevreyNormSharp]
    refine Real.sqrt_le_sqrt (ENNReal.toReal_mono (h.finite alpha halpha) ?_)
    exact weightedCoeffSq_mono_weight (fun k eta =>
      sobolevGevreyWeight_mono_lam hmu (P.sigma + P.b + 5) P.s k eta) (fin alpha)

/-- A source-radius analytic budget yields reduced-radius sharp small data. -/
theorem smallDataAt_of_sourceBudget (P : LDParameters d) {mu eps : ℝ}
    {a : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (hmu : 0 ≤ mu) (hgap : mu < P.lam1) (heps : 0 < eps)
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s) (a alpha) ≠ ⊤)
    (hbudget : ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Real.sqrt (weightedCoeffSq
        (sobolevGevreyWeight 0 P.lam1 P.s) (a alpha)).toReal ≤ eps) :
    SmallDataAt P mu a (sharpAbsorbConst P mu * eps) := by
  have hCpos : 0 < sharpAbsorbConst P mu := sharpAbsorbConst_pos P hmu hgap
  refine ⟨mul_pos hCpos heps, ?_, ?_⟩
  · intro alpha halpha
    have hle := sharpEnergyAt_le_sourceEnergy P hmu hgap (a alpha)
    have htop : ENNReal.ofReal (sharpAbsorbConst P mu) ^ 2 *
        weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s) (a alpha) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (hfin alpha halpha)
    exact ne_top_of_le_ne_top htop hle
  · calc
      ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormSharpAt P mu (a alpha)
          ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              sharpAbsorbConst P mu * Real.sqrt
                (weightedCoeffSq
                  (sobolevGevreyWeight 0 P.lam1 P.s) (a alpha)).toReal :=
        Finset.sum_le_sum fun alpha halpha =>
          sharpNormAt_le_sourceNorm P hmu hgap (hfin alpha halpha)
      _ = sharpAbsorbConst P mu *
          ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), Real.sqrt
            (weightedCoeffSq
              (sobolevGevreyWeight 0 P.lam1 P.s) (a alpha)).toReal := by
        rw [Finset.mul_sum]
      _ ≤ sharpAbsorbConst P mu * eps :=
        mul_le_mul_of_nonneg_left hbudget hCpos.le

end

end LandauDamping
