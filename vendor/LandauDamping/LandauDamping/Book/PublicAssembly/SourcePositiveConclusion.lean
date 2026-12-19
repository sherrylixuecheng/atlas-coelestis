import LandauDamping.Book.PublicAssembly.SourcePhysicalUniqueness
import LandauDamping.Physical.SourcePhysicalCompetitorAssembly
import LandauDamping.Physical.SourceFieldConclusion
import LandauDamping.Physical.SourceScatteringPhysical
import LandauDamping.Physical.SourceTransportScattering
import LandauDamping.Book.Independent.Statement

/-! # The positive-data independent conclusion at one constructed solution -/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ}

/-- One numerical constant covers both independent quantitative conclusions. -/
def sourceConclusionConst (d : ℕ) (P : LDParameters d)
    (KF C_W C_f0 equilibriumLam0 epsStar sourceLam0 deltaCap : ℝ) : ℝ :=
  max (Real.sqrt ((d : ℝ) * KF) * sourceConstructionCost d P)
    (SourceConstruction.sourceScatteringConstCap d P C_W C_f0 equilibriumLam0
      epsStar sourceLam0 deltaCap * sourceConstructionCost d P) + 1

/-- The common conclusion constant is strictly positive independently of the datum. -/
theorem sourceConclusionConst_pos (P : LDParameters d)
    (KF C_W C_f0 equilibriumLam0 epsStar sourceLam0 deltaCap : ℝ) :
    0 < sourceConclusionConst d P KF C_W C_f0 equilibriumLam0 epsStar sourceLam0 deltaCap := by
  have h := mul_nonneg (Real.sqrt_nonneg ((d : ℝ) * KF))
    (sourceConstructionCost_pos d P).le
  have := le_max_left
    (Real.sqrt ((d : ℝ) * KF) * sourceConstructionCost d P)
    (SourceConstruction.sourceScatteringConstCap d P C_W C_f0 equilibriumLam0
      epsStar sourceLam0 deltaCap * sourceConstructionCost d P)
  unfold sourceConclusionConst
  linarith

/-- Every positive admissible source-size budget gives the full independent conclusion for
the same constructed physical solution. The constant uses only displayed numerical bounds. -/
theorem SourceConstruction.mvConclusion_positive
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hm : completionMomentOrder d ≤ Nat.floor P.m)
    (hq0 : q0Admissible P ((d : ℝ) + 1)) (hs : P.s < 1) (hsstar : P.sstar < 1)
    {M0 : ℕ} {sourceLam0 deltaCap : ℝ} (hmFloor : Nat.floor P.m ≤ M0)
    (hsourceGap : P.lam1 < sourceLam0)
    (hprofile : AnalyticProfileL2 M0 sourceLam0 (schwartzProfile (velocityDilate f0)))
    (hmomentCap : physicalMomentSum M0 sourceLam0
      (analyticMomentFamilyOfSchwartz (velocityDilate f0)) ≤ deltaCap)
    {K L : ℕ} (hK : 5 * d + 6 ≤ K) (hL : 2 * d + 4 ≤ L)
    (hbudget : L + d / 2 + 2 ≤ Nat.floor P.m)
    (hf0real : ∀ v, conj (f0 v) = f0 v)
    (hCW : 0 < C_W)
    (hW : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ k, W (-k) = conj (W k))
    (hzero : IndepMV.sourceTotalMass u = 0)
    (hKF : 0 ≤ KF) {eps0 : ℝ} (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0)
    (hsmall : sourceConstructionCost d P * eps0 ≤ epsStar)
    (hradius : scatDecayRate P ≤ P.lamInf) :
    IndepMV.MVConclusion d (-W) P.s P.lam1 P.lam2 (Nat.floor P.m) K L
      (sourceConclusionConst d P KF C_W EC.C_f0 EC.lam0 epsStar sourceLam0 deltaCap)
      eps0 f0 u := by
  classical
  have hcompletion := completionMomentBudget hm
  have hq : d < 2 * (d / 2 + 1) := by omega
  have hqm : d / 2 + 1 ≤ Nat.floor P.m := by omega
  have hmold : d + 4 ≤ Nat.floor P.m := by
    unfold completionMomentOrder at hm
    omega
  have hM0 : d + 3 ≤ M0 := by omega
  have hlam0 : 0 < sourceLam0 := (source_lam1_pos P).trans hsourceGap
  have hclassbudget : L + 1 + (d / 2 + 1) ≤ Nat.floor P.m := by omega
  have hLM : L ≤ M0 := by omega
  have hinit : ∀ x v, R.sourcePhysicalSolution 0 x v = f0 v + u x v := by
    intro x v
    rw [R.sourcePhysicalSolution_of_nonneg le_rfl]
    exact R.globalClassicalSolution_zero_velocityDilate_source D hs x v
  obtain ⟨finf, hmem, hfin, hdiff, hrate, hsmooth, hsynth⟩ :=
    R.weighted_scattering_rate_with_source_profile D hm hs heps0 hsize hsmall hW hCW hzero
      hradius hmFloor hsourceGap hprofile hmomentCap
  let bInf : (Fin d → ℕ) → MixedCoeffField d d := fun alpha k eta => finf alpha (k, eta)
  have hidx : IndepMV.multiIdx d (Nat.floor P.m - 1) =
      multiIndexLeDeg d (Nat.floor P.m - 1) := by
    ext alpha
    simp only [IndepMV.mem_multiIdx, mem_multiIndexLeDeg]
  have hfield (t : ℝ) : R.sourceFieldCoeff t =
      bareFieldCoeff R.H.kernel (R.H.globalCoeff t) t := by
    funext k j
    rw [R.sourceFieldCoeff_eq_bareFieldCoeff, R.kernel]
  refine ⟨R.sourcePhysicalSolution, R.sourceDensityCoeff, R.sourceFieldCoeff,
    IndepMV.scatteringProfile bInf,
    (fun t => IndepMV.physicalMomentCoeff (R.H.scatCoeff (d / 2 + 1) t)),
    IndepMV.physicalMomentCoeff bInf, ?_, hinit, ?_, hsmooth, ?_, hsynth,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    exact R.isPhysicalCompetitor_sourcePhysicalSolution D K L (d + 1)
      (by omega) (by omega) (by omega) (by omega) hq (by omega) hsstar
      hlam0 hprofile hLM hclassbudget hf0real hzero hT
  · intro T hT F rho E H hF0
    apply R.eq_of_physicalCompetitor hmold hq0 hM0 hlam0 hprofile hf0real hCW hW hWconj
      hK hL (by simpa only [neg_neg] using H.toLimit (f0 := f0))
    intro x v
    rw [hF0, hinit]
  · intro t ht
    exact R.transportProfile_momentSynthesis hq hqm (Nat.sub_le _ _) ht
  · intro t ht alpha halpha
    exact IndepMV.finiteGevreyCoeff_physicalMomentCoeff alpha
      (R.H.finiteGevreyCoeff_scatCoeff hq t alpha)
  · intro alpha halpha
    apply IndepMV.finiteGevreyCoeff_physicalMomentCoeff alpha
    refine ⟨(hmem alpha).aestronglyMeasurable, ?_⟩
    rw [← IndepMV.weightedCoeffSq_eq_sourceEnergy
      (show AEStronglyMeasurable (mixedCoeffUncurry (bInf alpha)) (coeffMeasure d d)
        from (hmem alpha).aestronglyMeasurable)]
    exact hfin alpha (by rwa [← hidx])
  · intro t ht
    rw [hfield]
    have hh := R.weightedFieldSquare_summable_sourceBudget D hm hs heps0 hsize hsmall t ht
    have hfreq (k : LatticeVec d) : IndepMV.freqVec k = latticeToEuclidean k := rfl
    simpa only [IndepMV.gevWeight_eq_sobolevGevreyWeight, sobolevGevreyWeight,
      hfreq, Real.rpow_zero, one_mul] using hh
  · intro t ht
    rw [hfield]
    have hh := R.fieldGevNormVec_le_sourceBudget D hm hs hKF heps0 hsize hsmall t ht
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ heps0.le
    exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  · intro t ht
    have hconvert : (∑ alpha ∈ IndepMV.multiIdx d (Nat.floor P.m - 1),
        IndepMV.gevMixedNorm P.lam2 P.s
          (fun k eta => IndepMV.physicalMomentCoeff
            (R.H.scatCoeff (d / 2 + 1) t) alpha k eta -
              IndepMV.physicalMomentCoeff bInf alpha k eta)) =
        ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
          gevL2Norm P.lam2 P.s
            (mixedCoeffUncurry (R.H.scatCoeff (d / 2 + 1) t alpha) - finf alpha) := by
      rw [hidx]
      apply Finset.sum_congr rfl
      intro alpha halpha
      exact IndepMV.gevMixedNorm_physicalMomentCoeff_sub alpha
        ((R.H.scatCoeff_aestronglyMeasurable hq t alpha).sub (hmem alpha).aestronglyMeasurable)
        (hdiff t ht alpha halpha)
    rw [hconvert]
    have hbr : IndepMV.timeBracket t = jbr t := by
      simp [IndepMV.timeBracket, jbr, Real.norm_eq_abs, sq_abs]
    rw [hbr]
    apply (hrate t ht).trans
    rw [show (P.lam1 - P.lam2) / 10 = scatRate P from rfl]
    have hc : sourceScatteringConstCap d P C_W EC.C_f0 EC.lam0 epsStar sourceLam0 deltaCap *
        sourceConstructionCost d P ≤
        sourceConclusionConst d P KF C_W EC.C_f0 EC.lam0 epsStar sourceLam0 deltaCap :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    calc
      _ = (sourceScatteringConstCap d P C_W EC.C_f0 EC.lam0 epsStar sourceLam0 deltaCap *
          sourceConstructionCost d P) * eps0 * Real.exp (-(scatRate P * jbr t ^ P.s)) := by ring
      _ ≤ sourceConclusionConst d P KF C_W EC.C_f0 EC.lam0 epsStar sourceLam0 deltaCap *
          eps0 * Real.exp (-(scatRate P * jbr t ^ P.s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc heps0.le)
        (Real.exp_pos _).le
      _ = _ := by rw [neg_mul]

end
end LandauDamping.Limit
