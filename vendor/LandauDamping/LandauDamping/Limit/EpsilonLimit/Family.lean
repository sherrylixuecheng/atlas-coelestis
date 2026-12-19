import LandauDamping.Limit.EpsilonLimit.Setup

/-!
# P15 Layer E — the retained limit-moment family

The canonical complete-carrier limit is converted into raw coefficient representatives on the
retained velocity-moment range.  The family is extended by zero outside that finite range only so
that existing coefficient algebra can keep its total multi-index interface.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter MeasureTheory MultiIndex
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- The raw finite-moment coefficient family represented by the complete-carrier limit. -/
noncomputable def EpsilonLimitSetup.limitMoment {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T)
    (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  if halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m) then
    xlowCoeffRep P D.q0 (D.limitCurve t) ⟨alpha, halpha⟩
  else 0

/-- On a retained index, `limitMoment` is the canonical representative of that carrier
coordinate. -/
theorem EpsilonLimitSetup.limitMoment_of_mem {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    D.limitMoment t alpha = xlowCoeffRep P D.q0 (D.limitCurve t) ⟨alpha, halpha⟩ := by
  simp [EpsilonLimitSetup.limitMoment, halpha]

/-- Every member of the totalized limit family is measurable. -/
theorem EpsilonLimitSetup.limitMoment_aestronglyMeasurable {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) (alpha : Fin d → ℕ) :
    AEStronglyMeasurable (mixedCoeffUncurry (D.limitMoment t alpha))
      (coeffMeasure d d) := by
  by_cases halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)
  · rw [D.limitMoment_of_mem t halpha]
    exact xlowCoeffRep_aestronglyMeasurable P D.q0 (D.limitCurve t) ⟨alpha, halpha⟩
  · rw [show D.limitMoment t alpha = 0 by
      simp [EpsilonLimitSetup.limitMoment, halpha]]
    exact aestronglyMeasurable_const

/-- Every retained limit moment has finite `H^{q0}` mass. -/
theorem EpsilonLimitSetup.limitMoment_weightedCoeffSq_ne_top {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    weightedCoeffSq (sobolevWeight D.q0)
      (mixedCoeffUncurry (D.limitMoment t alpha)) ≠ ⊤ := by
  rw [D.limitMoment_of_mem t halpha]
  exact xlowCoeffRep_weightedCoeffSq_ne_top P D.q0 (D.limitCurve t) ⟨alpha, halpha⟩

/-- For each retained moment, the Sobolev-multiplied regularized coefficients converge in `L²`
to the corresponding coordinate of the canonical limit. -/
theorem EpsilonLimitSetup.regMomentLp_tendsto {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    Tendsto
      (fun eps => (regXlowPoint P D.S D.C t t.property eps) ⟨alpha, halpha⟩)
      (𝓝[Set.Ioi 0] 0) (𝓝 ((D.limitCurve t) ⟨alpha, halpha⟩)) :=
  tendsto_xlowLp_apply
    (regXlowPoint_tendsto_limit P D.S D.C D.L D.hf0 D.henergy D.hT0 D.hconst D.hdata t)
    ⟨alpha, halpha⟩

/-- The horizon limit family, totalized in time by zero outside `[0,T]`.  All quantitative
statements below evaluate it inside the horizon. -/
noncomputable def EpsilonLimitSetup.limitMomentReal {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : ℝ) (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  if ht : t ∈ Set.Icc (0 : ℝ) D.T then D.limitMoment ⟨t, ht⟩ alpha else 0

/-- Inside the horizon the totalized family is the canonical retained family. -/
theorem EpsilonLimitSetup.limitMomentReal_of_mem {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T)
    (alpha : Fin d → ℕ) :
    D.limitMomentReal t alpha = D.limitMoment ⟨t, ht⟩ alpha := by
  simp [EpsilonLimitSetup.limitMomentReal, ht]

end

end Limit

end LandauDamping
