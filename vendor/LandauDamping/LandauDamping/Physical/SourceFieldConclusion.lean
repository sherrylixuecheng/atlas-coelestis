import LandauDamping.Book.PublicAssembly.SourceDecay
import LandauDamping.Book.Independent.SourceNormAgreement

/-! # The source field bound in the independent vector norm -/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal
noncomputable section
variable {d : ℕ}

/-- Finite component budgets bound the total nonnegative field-square series. -/
private theorem fieldSquareSum_le (f : LatticeVec d → Fin d → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ k j, 0 ≤ f k j) (hzero : ∀ j, f 0 j = 0)
    (hsum : Summable fun k => ∑ j, f k j)
    (hbound : ∀ j : Fin d, ∑' k : {k : LatticeVec d // k ≠ 0},
      ENNReal.ofReal (f k.1 j) ≤ ENNReal.ofReal B) :
    ∑' k, ∑ j, f k j ≤ (d : ℝ) * B := by
  classical
  have hfj (j : Fin d) : Summable fun k => f k j :=
    hsum.of_nonneg_of_le (fun k => hf k j) (fun k =>
      Finset.single_le_sum (fun i _ => hf k i) (Finset.mem_univ j))
  have hcomp (j : Fin d) : ∑' k, f k j ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => hf k j) (hfj j)]
    have hsupport : Function.support (fun k => ENNReal.ofReal (f k j)) ⊆
        {k : LatticeVec d | k ≠ 0} := by
      intro k hk hkzero
      subst k
      apply hk
      change ENNReal.ofReal (f 0 j) = 0
      rw [hzero, ENNReal.ofReal_zero]
    rw [← tsum_subtype_eq_of_support_subset hsupport]
    exact hbound j
  rw [Summable.tsum_finsetSum (fun j _ => hfj j)]
  calc
    ∑ j : Fin d, ∑' k, f k j ≤ ∑ _j : Fin d, B :=
      Finset.sum_le_sum (fun j _ => hcomp j)
    _ = _ := by simp

/-- The source vector norm is bounded by budgets on its nonzero spatial modes. -/
theorem fieldGevNormVec_le_of_componentBudget
    (lam s t : ℝ) (E : LatticeVec d → Fin d → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hzero : ∀ j, E 0 j = 0)
    (hsum : Summable fun k : LatticeVec d => ∑ j : Fin d,
      (IndepMV.gevWeight lam s k (t • IndepMV.freqVec k) * ‖E k j‖) ^ 2)
    (hbound : ∀ j : Fin d, ∑' k : {k : LatticeVec d // k ≠ 0},
      ENNReal.ofReal ((IndepMV.gevWeight lam s k.1 (t • IndepMV.freqVec k.1) *
        ‖E k.1 j‖) ^ 2) ≤ ENNReal.ofReal B) :
    IndepMV.fieldGevNormVec lam s t E ≤ Real.sqrt ((d : ℝ) * B) := by
  apply Real.sqrt_le_sqrt
  exact fieldSquareSum_le _ hB (fun k j => sq_nonneg _)
    (fun j => by rw [hzero]; simp) hsum hbound

/-- The componentwise internal field budget bounds the independent vector norm. -/
theorem GlobalEquationFamily.fieldGevNormVec_le_of_budget
    {P : LDParameters d} (H : GlobalEquationFamily P) (t : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hsum : Summable fun k : LatticeVec d => ∑ j : Fin d,
      (Real.exp (P.lam2 * mixedBracket k (t • latticeToEuclidean k) ^ P.s) *
        ‖bareFieldCoeff H.kernel (H.globalCoeff t) t k j‖) ^ 2)
    (hbound : ∀ j : Fin d, ∑' k : {k : LatticeVec d // k ≠ 0},
      fieldDampingTerm H t j k ≤ ENNReal.ofReal B) :
    IndepMV.fieldGevNormVec P.lam2 P.s t
      (bareFieldCoeff H.kernel (H.globalCoeff t) t) ≤ Real.sqrt ((d : ℝ) * B) := by
  have hw (k : LatticeVec d) :
      IndepMV.gevWeight P.lam2 P.s k (t • IndepMV.freqVec k) =
        Real.exp (P.lam2 * mixedBracket k (t • latticeToEuclidean k) ^ P.s) := by
    rw [IndepMV.gevWeight_eq_sobolevGevreyWeight]
    simp only [sobolevGevreyWeight, Real.rpow_zero, one_mul]
    rfl
  apply fieldGevNormVec_le_of_componentBudget P.lam2 P.s t _ hB
    (fun j => congrFun (bareFieldCoeff_zero _ _ t) j)
  · simpa only [hw] using hsum
  · intro j
    convert hbound j using 1
    apply tsum_congr
    intro k
    rw [fieldDampingTerm, hw]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring

/-- The independent field norm has a coefficient fixed before the source datum. -/
theorem SourceConstruction.fieldGevNormVec_le_sourceBudget
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (R : SourceConstruction P W f0 EC KF epsStar u)
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hm : completionMomentOrder d ≤ Nat.floor P.m) (hs : P.s < 1)
    (hKF : 0 ≤ KF) {eps0 : ℝ} (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0)
    (hsmall : sourceConstructionCost d P * eps0 ≤ epsStar) :
    ∀ t : ℝ, 0 ≤ t → IndepMV.fieldGevNormVec P.lam2 P.s t
      (bareFieldCoeff R.H.kernel (R.H.globalCoeff t) t) ≤
        (Real.sqrt ((d : ℝ) * KF) * sourceConstructionCost d P) * eps0 := by
  intro t ht
  have h := R.H.fieldGevNormVec_le_of_budget t (mul_nonneg hKF (sq_nonneg _))
    (R.weightedFieldSquare_summable_sourceBudget D hm hs heps0 hsize hsmall t ht)
    (R.fieldDamping_everywhere_sourceBudget D hm hs heps0 hsize hsmall t ht)
  have hsqrt : Real.sqrt ((d : ℝ) * (KF * (sourceConstructionCost d P * eps0) ^ 2)) =
      (Real.sqrt ((d : ℝ) * KF) * sourceConstructionCost d P) * eps0 := by
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg d) hKF),
      Real.sqrt_sq (mul_pos (sourceConstructionCost_pos d P) heps0).le]
    ring
  rwa [hsqrt] at h

end
end LandauDamping.Limit
