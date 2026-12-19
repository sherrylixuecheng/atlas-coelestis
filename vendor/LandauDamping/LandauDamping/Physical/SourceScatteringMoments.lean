import LandauDamping.Book.PublicAssembly.SourceDecay
import LandauDamping.Book.Independent.ScatteringMoments
import LandauDamping.Book.Independent.SourceNormAgreement
import LandauDamping.Limit.SourceApproximation.PhysicalMoments

/-! # Physical moments of the constructed scattering profile -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex Filter PeriodicBox
  PeriodicSynthesis
open scoped ENNReal ContDiff Topology

noncomputable section

variable {d : ℕ}

namespace SourceConstruction

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
  {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
  {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
  {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}

set_option maxHeartbeats 1600000 in
-- The wrapper elaborates the full quantitative scattering conclusion together with its lets.
/-- The coefficient selected by the quantitative scattering theorem reconstructs a smooth
physical profile whose literal retained moments have the independently normalized coefficients. -/
theorem weighted_scattering_rate_with_physical_moments
    (R : SourceConstruction P W f0 EC KF epsStar u)
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hm : completionMomentOrder d ≤ Nat.floor P.m)
    (hs : P.s < 1) {eps0 : ℝ} (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0)
    (hsmall : sourceConstructionCost d P * eps0 ≤ epsStar)
    (hW : ∀ k : LatticeVec d, k ≠ 0 →
      ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hCW : 0 < C_W) (hzero : IndepMV.sourceTotalMass u = 0)
    (hradius : scatDecayRate P ≤ P.lamInf) :
    let N := Nat.floor P.m - 1
    let C_R := Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0
    let gammaRes := Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0
    let Kρ := Density.KRho d P C_R gammaRes
    let KE := ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * KEnerAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m)
        (bgThetaZero P (analyticMomentFamilyOfSchwartz f0))) (Cb1Of P) C_R gammaRes
    let ε := sourceConstructionCost d P * eps0
    let CD := retainedEnvelopeConst d N (retainedSobNorm N 1 R.H.equilibrium)
      (regUniformConst d P ((d : ℝ) + 1) C_W EC.C_f0 EC.lam0 epsStar
        (analyticMomentFamilyOfSchwartz f0))
    ∃ finf : (Fin d → ℕ) → CoeffIndex d d → ℂ,
      (∀ α, MemLp (finf α) 2 (coeffMeasure d d)) ∧
      (∀ α ∈ multiIndexLeDeg d N,
        weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) P.lam2 P.s) (finf α) ≠ ⊤ ∧
          gevL2Norm P.lam2 P.s (finf α) ≤ 2 * KE * ε) ∧
      (∀ t, 0 ≤ t → ∀ α ∈ multiIndexLeDeg d N,
        weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) P.lam2 P.s)
          (mixedCoeffUncurry (R.H.scatCoeff (d / 2 + 1) t α) - finf α) ≠ ⊤) ∧
      (∀ t, 0 ≤ t →
        ∑ α ∈ multiIndexLeDeg d N,
          gevL2Norm P.lam2 P.s
            (mixedCoeffUncurry (R.H.scatCoeff (d / 2 + 1) t α) - finf α) ≤
          (scatDecayConst P C_W Kρ CD + (multiIndexLeDeg d N).card * (4 * KE)) * ε *
            Real.exp (-(scatRate P * jbr t ^ P.s))) ∧
      let bInf : (Fin d → ℕ) → MixedCoeffField d d :=
        fun α k η => finf α (k, η)
      let gInf : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ :=
        fun x v => profileReconstruction (bInf 0) x v
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry gInf) ∧
        IndepMV.IsMomentSynthesisOn N
          (fun α k η => (fourierModeNormalization d : ℂ) *
            IndepMV.physicalMomentCoeff bInf α k η) gInf := by
  dsimp only
  obtain ⟨finf, hmem, hfin, hdiff, hrate⟩ :=
    R.weighted_scattering_rate D hm hs heps0 hsize hsmall hW hCW hzero hradius
  refine ⟨finf, hmem, hfin, hdiff, hrate, ?_⟩
  let bInf : (Fin d → ℕ) → MixedCoeffField d d := fun α k η => finf α (k, η)
  have hq : d < 2 * (d / 2 + 1) := by omega
  have hmeasInf (beta : Fin d → ℕ) : AEStronglyMeasurable
      (mixedCoeffUncurry (bInf beta)) (coeffMeasure d d) := (hmem beta).aestronglyMeasurable
  have hmeasDiff (t : ℝ) (beta : Fin d → ℕ) : AEStronglyMeasurable
      (mixedCoeffUncurry (R.H.scatCoeff (d / 2 + 1) t beta - bInf beta))
        (coeffMeasure d d) :=
    (R.H.scatCoeff_aestronglyMeasurable hq t beta).sub (hmeasInf beta)
  have hconv : ∀ beta ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      Tendsto (fun t => gevL2Norm P.lam2 P.s
        (mixedCoeffUncurry (R.H.scatCoeff (d / 2 + 1) t beta - bInf beta)))
        atTop (nhds 0) := by
    intro beta hbeta
    let A : ℝ := (scatDecayConst P C_W
      (Density.KRho d P
        (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0))
      (retainedEnvelopeConst d (Nat.floor P.m - 1)
        (retainedSobNorm (Nat.floor P.m - 1) 1 R.H.equilibrium)
        (regUniformConst d P ((d : ℝ) + 1) C_W EC.C_f0 EC.lam0 epsStar
          (analyticMomentFamilyOfSchwartz f0))) +
      (multiIndexLeDeg d (Nat.floor P.m - 1)).card *
        (4 * (((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * KEnerAt d P
          (Background.Cstar P.sigma C_W d (Nat.floor P.m)
            (bgThetaZero P (analyticMomentFamilyOfSchwartz f0))) (Cb1Of P)
          (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
          (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)))) *
      (sourceConstructionCost d P * eps0)
    have hjbr : Tendsto (fun t : ℝ => jbr t) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change t ≤ jbr t
      simpa only [Real.norm_eq_abs, abs_of_nonneg ht] using! (norm_le_jbr t)
    have hjpow : Tendsto (fun t : ℝ => jbr t ^ P.s) atTop atTop :=
      (tendsto_rpow_atTop (s_pos P)).comp hjbr
    have hlin : Tendsto (fun t : ℝ => -(scatRate P * jbr t ^ P.s)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (scatRate_pos P) hjpow)
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(scatRate P * jbr t ^ P.s)))
        atTop (nhds 0) := Real.tendsto_exp_atBot.comp hlin
    have hupper : Tendsto
        (fun t : ℝ => A * Real.exp (-(scatRate P * jbr t ^ P.s))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hexp
    refine squeeze_zero'
      (g := fun t : ℝ => A * Real.exp (-(scatRate P * jbr t ^ P.s)))
      (Eventually.of_forall fun t => gevL2Norm_nonneg _ _ _) ?_ hupper
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    calc
      gevL2Norm P.lam2 P.s
          (mixedCoeffUncurry (R.H.scatCoeff (d / 2 + 1) t beta - bInf beta))
        ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
            gevL2Norm P.lam2 P.s
              (mixedCoeffUncurry (R.H.scatCoeff (d / 2 + 1) t alpha) - finf alpha) := by
          exact Finset.single_le_sum
            (fun alpha _ => gevL2Norm_nonneg P.lam2 P.s
              (mixedCoeffUncurry (R.H.scatCoeff (d / 2 + 1) t alpha) - finf alpha)) hbeta
      _ ≤ A * Real.exp (-(scatRate P * jbr t ^ P.s)) := by
        simpa only [A] using hrate t ht
  have hmoment : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1), ∀ x v,
      velMonomial alpha v * profileReconstruction (bInf 0) x v =
        profileReconstruction (IndepMV.physicalMomentCoeff bInf alpha) x v := by
    intro alpha halpha x v
    apply scatteringProfileReconstruction_moment (P.hlam2) (s_pos P)
      (fun t beta => R.H.scatCoeff (d / 2 + 1) t beta) bInf hmeasInf
    · exact fun beta hbeta => (hfin beta hbeta).1
    · exact hmeasDiff
    · exact fun t ht beta hbeta => hdiff t ht beta hbeta
    · exact hconv
    · intro t ht beta hbeta
      exact R.profileReconstruction_moment_scatCoeff hq ht
        (by
          rw [mem_multiIndexLeDeg] at hbeta ⊢
          omega)
    · exact halpha
  have hfinite : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1),
      IndepMV.FiniteGevreyCoeff P.lam2 P.s (bInf alpha) := by
    intro alpha halpha
    refine ⟨hmeasInf alpha, ?_⟩
    rw [← IndepMV.weightedCoeffSq_eq_sourceEnergy (hmeasInf alpha) P.lam2 P.s]
    exact (hfin alpha halpha).1
  have hsmoothSynth := IndepMV.scatteringProfile_smooth
    (hfinite 0 (by simp [mem_multiIndexLeDeg])) P.hlam2 (s_pos P)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun x v => profileReconstruction (bInf 0) x v)) := by
    have hi := (hfinite 0 (by simp [mem_multiIndexLeDeg])).integrable P.hlam2 (s_pos P)
    have heq : Function.uncurry (fun x v => profileReconstruction (bInf 0) x v) =
        fun z => (fourierModeNormalization d : ℂ) *
          Function.uncurry (IndepMV.scatteringProfile bInf) z := by
      funext z
      change profileReconstruction (bInf 0) z.1 z.2 =
        (fourierModeNormalization d : ℂ) * IndepMV.synth (bInf 0) z.1 z.2
      rw [IndepMV.synth_eq_inv_fourierModeNormalization_mul_profileReconstruction hi]
      rw [← mul_assoc, mul_inv_cancel₀ (fourierModeNormalization_ne_zero_complex d), one_mul]
    rw [heq]
    exact contDiff_const.mul hsmoothSynth
  refine ⟨hsmooth, ?_⟩
  apply IndepMV.reconstructedProfile_momentSynthesisOn (lam := P.lam2) (s := P.s)
  · intro alpha halpha
    apply hfinite alpha
    simpa only [mem_multiIndexLeDeg, IndepMV.mem_multiIdx] using halpha
  · exact P.hlam2
  · exact s_pos P
  · intro alpha halpha
    have halpha' : alpha ∈ multiIndexLeDeg d (Nat.floor P.m - 1) := by
      simpa only [mem_multiIndexLeDeg, IndepMV.mem_multiIdx] using halpha
    intro x v
    have hv : ((IndepMV.velMonomial alpha v : ℝ) : ℂ) =
        CylinderFourier.velMonomial alpha v := by
      simp only [IndepMV.velMonomial, CylinderFourier.velMonomial]
      push_cast
      rfl
    rw [hv]
    simpa only [bInf] using hmoment alpha halpha' x v

end SourceConstruction

end

end LandauDamping.Limit
