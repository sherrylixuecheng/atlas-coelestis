import LandauDamping.Book.PublicAssembly.SourceScattering
import LandauDamping.Limit.EpsilonLimit.GlobalFieldDamping
import LandauDamping.Limit.EpsilonLimit.GlobalFieldEverywhere
import LandauDamping.Limit.WeightedScattering.Close

/-! # Decay bounds from the public source construction -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

namespace SourceConstruction

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
  {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
  {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
  {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}

/-- A numerical upper bound for the coefficient in the source scattering estimate.  Its
arguments contain only the public parameters, equilibrium bounds, regularization threshold, and
the displayed analytic source cap. -/
def sourceScatteringConstCap (d : ℕ) (P : LDParameters d)
    (C_W C_f0 equilibriumLam0 epsStar sourceLam0 deltaCap : ℝ) : ℝ :=
  let N := Nat.floor P.m - 1
  let C_R := Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0
  let gammaRes := Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0
  let Kρ := Density.KRho d P C_R gammaRes
  let KE := ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) *
    KEnerAt d P (analyticCstarUpper P C_W sourceLam0 deltaCap) (Cb1Of P) C_R gammaRes
  let CD := retainedEnvelopeConst d N
    (retainedSobNormAbsorbConst 1 sourceLam0 * deltaCap)
    (analyticRegUniformConstUpper d P ((d : ℝ) + 1) C_W C_f0 equilibriumLam0
      epsStar sourceLam0 deltaCap)
  scatDecayConst P C_W Kρ CD + (multiIndexLeDeg d N).card * (4 * KE)

theorem sourceScatteringConstCap_nonneg (P : LDParameters d)
    {C_W C_f0 equilibriumLam0 epsStar sourceLam0 deltaCap : ℝ}
    (hCW : 0 < C_W) (hsourceGap : P.lam1 < sourceLam0)
    (hdeltaCap : 0 ≤ deltaCap) :
    0 ≤ sourceScatteringConstCap d P C_W C_f0 equilibriumLam0 epsStar sourceLam0
      deltaCap := by
  have hsourceLam0 : 0 < sourceLam0 := (source_lam1_pos P).trans hsourceGap
  have hCstar := analyticCstarUpper_nonneg P hCW.le hsourceGap.le hdeltaCap
  have hKE : 0 ≤ KEnerAt d P (analyticCstarUpper P C_W sourceLam0 deltaCap)
      (Cb1Of P) (Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
      (Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0) :=
    (one_le_KEnerAt d P _ _ hCstar (Cb1Of_nonneg P)).trans' zero_le_one
  have hB0 : 0 ≤ retainedSobNormAbsorbConst 1 sourceLam0 * deltaCap :=
    mul_nonneg (retainedSobNormAbsorbConst_nonneg zero_le_one hsourceLam0.le) hdeltaCap
  have hBE : 0 ≤ analyticRegUniformConstUpper d P ((d : ℝ) + 1) C_W C_f0
      equilibriumLam0 epsStar sourceLam0 deltaCap :=
    analyticRegUniformConstUpper_nonneg d P (by positivity) hsourceLam0.le hdeltaCap
  have hCD := retainedEnvelopeConst_nonneg d (Nat.floor P.m - 1) hB0 hBE
  have hKρ : 0 ≤ Density.KRho d P
      (Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
      (Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0) :=
    (Density.one_le_KRho d P _ _).trans' zero_le_one
  have hdecay := scatDecayConst_nonneg P hCW hKρ hCD
  unfold sourceScatteringConstCap
  positivity

/-- The sharp regularized field budget passes to an everywhere-in-time bound for the global
coefficient field. -/
theorem fieldDamping_everywhere_sourceBudget
    (R : SourceConstruction P W f0 EC KF epsStar u)
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hm : completionMomentOrder d ≤ Nat.floor P.m)
    (hs : P.s < 1) {eps0 : ℝ} (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0)
    (hsmall : sourceConstructionCost d P * eps0 ≤ epsStar) :
    ∀ t : ℝ, 0 ≤ t → ∀ j : Fin d,
      ∑' k : {k : LatticeVec d // k ≠ 0}, fieldDampingTerm R.H t j k ≤
        ENNReal.ofReal (KF * (sourceConstructionCost d P * eps0) ^ 2) := by
  have hq : d < 2 * Nat.floor P.m := by
    have := completionMomentBudget hm
    omega
  let e1 := min R.epsMax 1
  have he1pos : 0 < e1 := lt_min R.epsMax_pos zero_lt_one
  have he1one : e1 ≤ 1 := min_le_right _ _
  have hae := R.H.gevreyFieldDamping_global hq le_rfl
    (fun n ↦ by simpa only [R.kernel] using R.H.kernel_eq n)
    R.horizonTime R.paddedFamily he1pos he1one
    (KF := KF) (eps0 := sourceConstructionCost d P * eps0)
    (fun eps heps _ he1 T hT ↦ by
      have hwin : eps ∈ Set.Ioc (0 : ℝ) R.epsMax :=
        ⟨heps, he1.trans (min_le_left _ _)⟩
      rw [R.paddedWindow eps hwin]
      exact (R.exports eps hwin).hfield
        (sourceConstructionCost d P * eps0)
        (mul_pos (sourceConstructionCost_pos d P) heps0) hsmall
        (smallDataAt_sourceBudget D hs heps0 hsize eps heps) T hT)
  have hae' : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ j : Fin d,
      ∑' k : {k : LatticeVec d // k ≠ 0}, fieldDampingTerm R.H t j k ≤
        ENNReal.ofReal (KF * (sourceConstructionCost d P * eps0) ^ 2) := by
    simpa only [fieldDampingTerm, R.kernel] using hae
  exact R.H.fieldDamping_everywhere_of_ae hq le_rfl hae'

/-- The everywhere source field budget also licenses the real-valued all-mode square series used
by the independent public field norm. -/
theorem weightedFieldSquare_summable_sourceBudget
    (R : SourceConstruction P W f0 EC KF epsStar u)
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hm : completionMomentOrder d ≤ Nat.floor P.m)
    (hs : P.s < 1) {eps0 : ℝ} (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0)
    (hsmall : sourceConstructionCost d P * eps0 ≤ epsStar) :
    ∀ t : ℝ, 0 ≤ t → Summable fun k : LatticeVec d =>
      ∑ j : Fin d,
        (Real.exp (P.lam2 * mixedBracket k (t • latticeToEuclidean k) ^ P.s) *
          ‖bareFieldCoeff R.H.kernel (R.H.globalCoeff t) t k j‖) ^ 2 := by
  classical
  intro t ht
  have hbound := R.fieldDamping_everywhere_sourceBudget D hm hs heps0 hsize hsmall t ht
  have hcomponent : ∀ j : Fin d, Summable fun k : LatticeVec d =>
      (Real.exp (P.lam2 * mixedBracket k (t • latticeToEuclidean k) ^ P.s) *
        ‖bareFieldCoeff R.H.kernel (R.H.globalCoeff t) t k j‖) ^ 2 := by
    intro j
    let f : LatticeVec d → ℝ := fun k =>
      (Real.exp (P.lam2 * mixedBracket k (t • latticeToEuclidean k) ^ P.s) *
        ‖bareFieldCoeff R.H.kernel (R.H.globalCoeff t) t k j‖) ^ 2
    have hsub : Summable fun k : {k : LatticeVec d // k ≠ 0} => f k.1 := by
      refine summable_of_finset_sum_ofReal_le (B :=
        ENNReal.ofReal (KF * (sourceConstructionCost d P * eps0) ^ 2))
        (fun _ => sq_nonneg _) ENNReal.ofReal_ne_top ?_
      intro F
      calc
        ∑ k ∈ F, ENNReal.ofReal (f k.1) = ∑ k ∈ F, fieldDampingTerm R.H t j k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [fieldDampingTerm]
          congr 2
          dsimp [f]
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          ring
        _ ≤ ∑' k : {k : LatticeVec d // k ≠ 0}, fieldDampingTerm R.H t j k :=
          ENNReal.sum_le_tsum F
        _ ≤ ENNReal.ofReal (KF * (sourceConstructionCost d P * eps0) ^ 2) := hbound j
    have hind : Summable (Set.indicator {k : LatticeVec d | k ≠ 0} f) := by
      exact summable_subtype_iff_indicator.mp hsub
    refine hind.congr fun k => ?_
    by_cases hk : k = 0
    · subst hk
      simp [f, bareFieldCoeff_zero]
    · simp [f, hk]
  let S : Finset (Fin d) := Finset.univ
  change Summable fun k => ∑ j ∈ S,
    (Real.exp (P.lam2 * mixedBracket k (t • latticeToEuclidean k) ^ P.s) *
      ‖bareFieldCoeff R.H.kernel (R.H.globalCoeff t) t k j‖) ^ 2
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j F hj ih =>
      simpa [Finset.sum_insert hj] using (hcomponent j).add ih

/-- The constructed carrier has a finite Gevrey scattering profile and the quantitative
weighted convergence rate, without requiring callers to provide scattering data. -/
theorem weighted_scattering_rate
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
      ∀ t, 0 ≤ t →
        ∑ α ∈ multiIndexLeDeg d N,
          gevL2Norm P.lam2 P.s
            (mixedCoeffUncurry (R.H.scatCoeff (d / 2 + 1) t α) - finf α) ≤
          (scatDecayConst P C_W Kρ CD + (multiIndexLeDeg d N).card * (4 * KE)) * ε *
            Real.exp (-(scatRate P * jbr t ^ P.s)) := by
  dsimp only
  have hSD := R.globalScatteringData D hm hs heps0 hsize hsmall hW hCW hzero
  let SD := Classical.choose hSD
  have hf := (Classical.choose_spec hSD).1
  obtain ⟨finf, hmem, hfin, hdiff, hrate⟩ :=
    LandauDamping.Limit.weighted_scattering_rate_pinned SD hradius
  rw [hf] at hdiff hrate
  refine ⟨finf, hmem, hfin, ?_, ?_⟩
  · exact hdiff
  · exact hrate

/-- The source scattering rate with a coefficient depending only on the displayed analytic cap.
The limiting profile is the same witness supplied by `weighted_scattering_rate`. -/
theorem weighted_scattering_rate_le_analyticCap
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
    (hradius : scatDecayRate P ≤ P.lamInf)
    {M0 : ℕ} {sourceLam0 deltaCap : ℝ} (hmFloor : Nat.floor P.m ≤ M0)
    (hsourceGap : P.lam1 < sourceLam0)
    (hfin : AnalyticProfileL2 M0 sourceLam0 (schwartzProfile f0))
    (hmoment : physicalMomentSum M0 sourceLam0
      (analyticMomentFamilyOfSchwartz f0) ≤ deltaCap) :
    let N := Nat.floor P.m - 1
    let KEcap := ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) *
      KEnerAt d P (analyticCstarUpper P C_W sourceLam0 deltaCap) (Cb1Of P)
        (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
    let ε := sourceConstructionCost d P * eps0
    ∃ finf : (Fin d → ℕ) → CoeffIndex d d → ℂ,
      (∀ α, MemLp (finf α) 2 (coeffMeasure d d)) ∧
      (∀ α ∈ multiIndexLeDeg d N,
        weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) P.lam2 P.s) (finf α) ≠ ⊤ ∧
          gevL2Norm P.lam2 P.s (finf α) ≤ 2 * KEcap * ε) ∧
      (∀ t, 0 ≤ t → ∀ α ∈ multiIndexLeDeg d N,
        weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) P.lam2 P.s)
          (mixedCoeffUncurry (R.H.scatCoeff (d / 2 + 1) t α) - finf α) ≠ ⊤) ∧
      ∀ t, 0 ≤ t →
        ∑ α ∈ multiIndexLeDeg d N,
          gevL2Norm P.lam2 P.s
            (mixedCoeffUncurry (R.H.scatCoeff (d / 2 + 1) t α) - finf α) ≤
          sourceScatteringConstCap d P C_W EC.C_f0 EC.lam0 epsStar sourceLam0
            deltaCap * ε * Real.exp (-(scatRate P * jbr t ^ P.s)) := by
  dsimp only
  have hdeltaCap : 0 ≤ deltaCap :=
    (physicalMomentSum_nonneg M0 sourceLam0
      (analyticMomentFamilyOfSchwartz f0)).trans hmoment
  have hsourceLam0 : 0 < sourceLam0 := (source_lam1_pos P).trans hsourceGap
  have hbase := R.weighted_scattering_rate D hm hs heps0 hsize hsmall hW hCW hzero hradius
  dsimp only at hbase
  obtain ⟨finf, hmem, hfinf, hdiff, hrate⟩ := hbase
  let N := Nat.floor P.m - 1
  let C_R := Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0
  let gammaRes := Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0
  let Kρ := Density.KRho d P C_R gammaRes
  let KE := ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * KEnerAt d P
    (Background.Cstar P.sigma C_W d (Nat.floor P.m)
      (bgThetaZero P (analyticMomentFamilyOfSchwartz f0))) (Cb1Of P) C_R gammaRes
  let KEcap := ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) *
    KEnerAt d P (analyticCstarUpper P C_W sourceLam0 deltaCap) (Cb1Of P) C_R gammaRes
  let B0 := retainedSobNorm N 1 R.H.equilibrium
  let B0cap := retainedSobNormAbsorbConst 1 sourceLam0 * deltaCap
  let BE := regUniformConst d P ((d : ℝ) + 1) C_W EC.C_f0 EC.lam0 epsStar
    (analyticMomentFamilyOfSchwartz f0)
  let BEcap := analyticRegUniformConstUpper d P ((d : ℝ) + 1) C_W EC.C_f0 EC.lam0
    epsStar sourceLam0 deltaCap
  let CD := retainedEnvelopeConst d N B0 BE
  let CDcap := retainedEnvelopeConst d N B0cap BEcap
  have hB0 : B0 ≤ B0cap := by
    dsimp [B0, B0cap]
    rw [R.equilibrium]
    have hsob := retainedSobNorm_analyticMomentFamilyOfSchwartz_le f0
      (by change Nat.floor P.m - 1 ≤ M0; omega) zero_le_one hsourceLam0 hfin
    exact hsob.trans (mul_le_mul_of_nonneg_left hmoment
      (retainedSobNormAbsorbConst_nonneg zero_le_one hsourceLam0.le))
  have hBE : BE ≤ BEcap := by
    have hstar : 0 ≤ epsStar :=
      (mul_pos (sourceConstructionCost_pos d P) heps0).le.trans hsmall
    exact EquilibriumClass.regUniformConst_schwartz_le P ((d : ℝ) + 1) epsStar f0 EC
      hmFloor (by positivity) hCW.le hstar
      hsourceLam0 hsourceGap hfin hmoment
  have hKE : KE ≤ KEcap := by
    have htop := topEnerConst_analyticMomentFamilyOfSchwartz_le P C_W EC.C_f0 EC.lam0
      f0 hmFloor hCW.le hsourceGap hfin hmoment
    have henergy : KEnerAt d P
        (Background.Cstar P.sigma C_W d (Nat.floor P.m)
          (bgThetaZero P (analyticMomentFamilyOfSchwartz f0))) (Cb1Of P) C_R gammaRes ≤
        KEnerAt d P (analyticCstarUpper P C_W sourceLam0 deltaCap) (Cb1Of P)
          C_R gammaRes := by
      unfold topEnerConst analyticTopEnerConstUpper at htop
      nlinarith
    exact mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg _)
  have hB0zero : 0 ≤ B0 := retainedSobNorm_nonneg _ _ _
  have hBEzero : 0 ≤ BE := regUniformConst_nonneg _ _ _ _ _ _ _ _
  have hCD : CD ≤ CDcap := by
    dsimp [CD, CDcap, retainedEnvelopeConst]
    gcongr
    · exact div_nonneg (Nat.cast_nonneg d)
        (PeriodicSynthesis.fourierModeNormalization_nonneg d)
    · exact (retainedRhsConst_pos d N).le
  have hdecay : scatDecayConst P C_W Kρ CD ≤ scatDecayConst P C_W Kρ CDcap := by
    have hKρ : 0 ≤ Kρ := (Density.one_le_KRho d P C_R gammaRes).trans' zero_le_one
    have hfield : 0 ≤ scatFieldConst d P C_W := scatFieldConst_nonneg (d := d) P hCW
    have hsqrt : 0 ≤ Real.sqrt (2 * Kρ) := Real.sqrt_nonneg _
    unfold scatDecayConst
    gcongr
  have hprefactor : scatDecayConst P C_W Kρ CD + (multiIndexLeDeg d N).card * (4 * KE) ≤
      sourceScatteringConstCap d P C_W EC.C_f0 EC.lam0 epsStar sourceLam0 deltaCap := by
    dsimp [sourceScatteringConstCap, N, C_R, gammaRes, Kρ, KEcap, B0cap, BEcap, CDcap]
    gcongr
  refine ⟨finf, hmem, ?_, hdiff, ?_⟩
  · intro alpha halpha
    refine ⟨(hfinf alpha halpha).1, (hfinf alpha halpha).2.trans ?_⟩
    have hepsilon : 0 ≤ sourceConstructionCost d P * eps0 :=
      mul_nonneg (sourceConstructionCost_pos d P).le heps0.le
    gcongr
  · intro t ht
    refine (hrate t ht).trans ?_
    have hepsilon : 0 ≤ sourceConstructionCost d P * eps0 :=
      mul_nonneg (sourceConstructionCost_pos d P).le heps0.le
    have hexp : 0 ≤ Real.exp (-(scatRate P * jbr t ^ P.s)) := (Real.exp_pos _).le
    gcongr

end SourceConstruction

end

end LandauDamping.Limit
