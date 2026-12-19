import LandauDamping.Gevrey.InitialBounds
import LandauDamping.Limit.DatumRadiusCore
import LandauDamping.Limit.PolyGevAbsorb

/-! # Sharp initial norms at a reduced radius -/

namespace LandauDamping

open CylinderFourier MeasureTheory PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The sharp comparison norm with a free Gevrey radius. -/
def gevreyNormSharpAt (P : LDParameters d) (mu : ℝ) (a : CoeffIndex d d → ℂ) : ℝ :=
  Real.sqrt (weightedCoeffSq
    (sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s) a).toReal

theorem gevreyNormSharpAt_nonneg (P : LDParameters d) (mu : ℝ)
    (a : CoeffIndex d d → ℂ) : 0 ≤ gevreyNormSharpAt P mu a :=
  Real.sqrt_nonneg _

/-- The existing sharp polynomial/stretched-exponential constant at half the radius gap. -/
def sharpAbsorbConst (P : LDParameters d) (mu : ℝ) : ℝ :=
  Limit.polyGevAbsorbConst (P.sigma + P.b + 5) ((P.lam1 - mu) / 2) P.s

theorem sharpAbsorbConst_pos (P : LDParameters d) {mu : ℝ}
    (_hmu : 0 ≤ mu) (hgap : mu < P.lam1) : 0 < sharpAbsorbConst P mu := by
  have hp : 0 < P.sigma + P.b + 5 := by linarith [P.hb, P.hsigma]
  have hs : 0 < P.s := s_pos P
  have hg : 0 < (P.lam1 - mu) / 2 := by linarith
  rw [sharpAbsorbConst, Limit.polyGevAbsorbConst]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- A polynomial sharp weight at a smaller radius is controlled by the source analytic weight. -/
theorem sharpWeightAt_le_sourceWeight (P : LDParameters d) {mu : ℝ}
    (_hmu : 0 ≤ mu) (hgap : mu < P.lam1) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s k eta ≤
      sharpAbsorbConst P mu * sobolevGevreyWeight 0 P.lam1 P.s k eta := by
  let X : ℝ := mixedBracket k eta
  let p : ℝ := P.sigma + P.b + 5
  let gap : ℝ := (P.lam1 - mu) / 2
  have hp : 0 ≤ p := by dsimp [p]; linarith [P.hb, P.hsigma]
  have hs : 0 < P.s := s_pos P
  have hgap0 : 0 < gap := by dsimp [gap]; linarith
  have hX0 : 0 ≤ X := by exact mixedBracket_nonneg k eta
  have habs : X ^ p * Real.exp (-(gap * X ^ P.s)) ≤ sharpAbsorbConst P mu := by
    have h := Analysis.rpow_mul_exp_neg_rpow_le hp hgap0 hs hX0
    simpa [sharpAbsorbConst, Limit.polyGevAbsorbConst, X, p, gap] using h
  have hexp : Real.exp ((mu + gap) * X ^ P.s) ≤ Real.exp (P.lam1 * X ^ P.s) := by
    apply Real.exp_le_exp.mpr
    have hpow : 0 ≤ X ^ P.s := Real.rpow_nonneg hX0 _
    apply mul_le_mul_of_nonneg_right _ hpow
    dsimp [gap]
    linarith
  rw [sobolevGevreyWeight, sobolevGevreyWeight, Real.rpow_zero, one_mul]
  change X ^ p * Real.exp (mu * X ^ P.s) ≤
    sharpAbsorbConst P mu * Real.exp (P.lam1 * X ^ P.s)
  calc
    X ^ p * Real.exp (mu * X ^ P.s) =
        (X ^ p * Real.exp (-(gap * X ^ P.s))) *
          Real.exp ((mu + gap) * X ^ P.s) := by
      rw [show (X ^ p * Real.exp (-(gap * X ^ P.s))) *
          Real.exp ((mu + gap) * X ^ P.s) =
          X ^ p * (Real.exp (-(gap * X ^ P.s)) *
            Real.exp ((mu + gap) * X ^ P.s)) by ring]
      rw [← Real.exp_add]
      congr 1
      ring_nf
    _ ≤ sharpAbsorbConst P mu * Real.exp ((mu + gap) * X ^ P.s) :=
      mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
    _ ≤ sharpAbsorbConst P mu * Real.exp (P.lam1 * X ^ P.s) :=
      mul_le_mul_of_nonneg_left hexp (sharpAbsorbConst_pos P _hmu hgap).le

theorem sharpEnergyAt_le_sourceEnergy (P : LDParameters d) {mu : ℝ}
    (hmu : 0 ≤ mu) (hgap : mu < P.lam1) (a : CoeffIndex d d → ℂ) :
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s) a ≤
      ENNReal.ofReal (sharpAbsorbConst P mu) ^ 2 *
        weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s) a :=
  weightedCoeffSq_le_of_le_mul (sharpAbsorbConst_pos P hmu hgap).le
    (sharpWeightAt_le_sourceWeight P hmu hgap) a

theorem sharpNormAt_le_sourceNorm (P : LDParameters d) {mu : ℝ}
    (hmu : 0 ≤ mu) (hgap : mu < P.lam1) {a : CoeffIndex d d → ℂ}
    (hfin : weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s) a ≠ ⊤) :
    gevreyNormSharpAt P mu a ≤ sharpAbsorbConst P mu *
      Real.sqrt (weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s) a).toReal := by
  let Q := weightedCoeffSq (sobolevGevreyWeight 0 P.lam1 P.s) a
  let C := sharpAbsorbConst P mu
  have hC : 0 ≤ C := (sharpAbsorbConst_pos P hmu hgap).le
  have htop : ENNReal.ofReal C ^ 2 * Q ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) hfin
  have hreal := ENNReal.toReal_mono htop (sharpEnergyAt_le_sourceEnergy P hmu hgap a)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC] at hreal
  rw [gevreyNormSharpAt]
  calc
    Real.sqrt (weightedCoeffSq
        (sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s) a).toReal
        ≤ Real.sqrt (C ^ 2 * Q.toReal) := Real.sqrt_le_sqrt hreal
    _ = C * Real.sqrt Q.toReal := by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

/-- At zero time, the `B` norm is below every sharp norm whose radius is at least `lam P 0`. -/
theorem gevreyNormB_zero_le_sharpAt_of_lam_zero_le (P : LDParameters d) {mu : ℝ}
    (hmu : lam P 0 ≤ mu) {a : CoeffIndex d d → ℂ}
    (hfin : weightedCoeffSq
      (sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s) a ≠ ⊤) :
    gevreyNormB P 0 a ≤ gevreyNormSharpAt P mu a := by
  rw [gevreyNormB_def, gevreyNormSharpAt]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  exact weightedCoeffSq_mono_weight (fun k eta =>
    sobolevGevreyWeight_mono (by linarith [P.hb])
      hmu P.s k eta) a

/-- At zero time, the `B` norm is below the sharp norm at the datum radius. -/
theorem gevreyNormB_zero_le_sharpAt (P : LDParameters d) {a : CoeffIndex d d → ℂ}
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5)
      (Limit.datumRadius P) P.s) a ≠ ⊤) :
    gevreyNormB P 0 a ≤ gevreyNormSharpAt P (Limit.datumRadius P) a :=
  gevreyNormB_zero_le_sharpAt_of_lam_zero_le P
    (Limit.lam_zero_lt_datumRadius P).le hfin

/-- Convert an internal smallness threshold into the advertised source-radius threshold. -/
def sourceThreshold (P : LDParameters d) (epsInternal : ℝ) : ℝ :=
  epsInternal / sharpAbsorbConst P (Limit.datumRadius P)

theorem sourceThreshold_pos (P : LDParameters d) {epsInternal : ℝ}
    (h : 0 < epsInternal) : 0 < sourceThreshold P epsInternal := by
  rw [sourceThreshold]
  exact div_pos h (sharpAbsorbConst_pos P (Limit.datumRadius_nonneg P)
    (Limit.datumRadius_lt_lam1 P))

end

end LandauDamping
