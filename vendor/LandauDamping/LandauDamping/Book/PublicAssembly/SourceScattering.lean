import LandauDamping.Book.PublicAssembly.SourceBudgets
import LandauDamping.Book.PublicAssembly.SourceConstructionTrace
import LandauDamping.Limit.EpsilonLimit.GlobalScatBundle

/-! # Scattering inputs from the public source construction -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

namespace SourceConstruction

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
  {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
  {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
  {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Density traces along the standard positive scale sequence are measurable for the padded
all-scale family. -/
theorem positiveScaleSeq_densityTrace_measurable
    (R : SourceConstruction P W f0 EC KF epsStar u) (n : ℕ) (k : LatticeVec d) :
    Measurable fun t ↦ densityTrace (positiveScaleSeq n)
      ((R.paddedS (positiveScaleSeq n)).a t 0) t k := by
  by_cases hw : positiveScaleSeq n ∈ Set.Ioc (0 : ℝ) R.epsMax
  · rw [R.paddedWindow (positiveScaleSeq n) hw]
    exact (R.exports (positiveScaleSeq n) hw).hbudget.1 k
  · have hz : ∀ t, (R.paddedS (positiveScaleSeq n)).a t 0 = 0 := by
      intro t
      funext k eta
      rw [R.paddedZero (positiveScaleSeq n) hw t 0]
    simp_rw [hz]
    have htrace : (fun t ↦ densityTrace (positiveScaleSeq n)
        (0 : MixedCoeffField d d) t k) = 0 := by
      funext t
      rw [densityTrace_def, Jeps_apply]
      simp
    rw [htrace]
    fun_prop

/-- The density functional along the standard positive scale sequence has finite time integral. -/
theorem positiveScaleSeq_rhoIntegrand_ne_top
    (R : SourceConstruction P W f0 EC KF epsStar u) (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ t in Set.Ioc (0 : ℝ) T,
      rhoIntegrand P (fun t k ↦ densityTrace (positiveScaleSeq n)
        ((R.paddedS (positiveScaleSeq n)).a t 0) t k) t) ≠ ⊤ := by
  by_cases hw : positiveScaleSeq n ∈ Set.Ioc (0 : ℝ) R.epsMax
  · rw [R.paddedWindow (positiveScaleSeq n) hw]
    exact (R.exports (positiveScaleSeq n) hw).hbudget.2.1 T hT
  · have hz : ∀ t, (R.paddedS (positiveScaleSeq n)).a t 0 = 0 := by
      intro t
      funext k eta
      rw [R.paddedZero (positiveScaleSeq n) hw t 0]
    simp_rw [hz]
    have htrace : ∀ t k, densityTrace (positiveScaleSeq n)
        (0 : MixedCoeffField d d) t k = 0 := by
      intro t k
      rw [densityTrace_def, Jeps_apply]
      simp
    simp [rhoIntegrand, htrace]

/-- Sharp density bound along the standard positive scale sequence. -/
theorem positiveScaleSeq_rho_eps_le_sourceBudget
    (R : SourceConstruction P W f0 EC KF epsStar u)
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hs : P.s < 1) {eps0 : ℝ} (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0)
    (hsmall : sourceConstructionCost d P * eps0 ≤ epsStar)
    (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    Rho_eps P (fun t k ↦ densityTrace (positiveScaleSeq n)
      ((R.paddedS (positiveScaleSeq n)).a t 0) t k) T ≤
      2 * Density.KRho d P
        (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) *
          (sourceConstructionCost d P * eps0) := by
  by_cases hw : positiveScaleSeq n ∈ Set.Ioc (0 : ℝ) R.epsMax
  · rw [R.paddedWindow (positiveScaleSeq n) hw]
    exact R.rho_eps_le_sourceBudget D hs heps0 hsize hsmall hw T hT
  · have hz : ∀ t, (R.paddedS (positiveScaleSeq n)).a t 0 = 0 := by
      intro t
      funext k eta
      rw [R.paddedZero (positiveScaleSeq n) hw t 0]
    simp_rw [hz]
    have hzero : Rho_eps P (fun t k ↦ densityTrace (positiveScaleSeq n)
        (0 : MixedCoeffField d d) t k) T = 0 := by
      have htrace : ∀ t k, densityTrace (positiveScaleSeq n)
          (0 : MixedCoeffField d d) t k = 0 := by
        intro t k
        rw [densityTrace_def, Jeps_apply]
        simp
      simp [Rho_eps, htrace]
    rw [hzero]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Density.KRho_pos _ _ _ _).le)
      (mul_nonneg (sourceConstructionCost_pos _ _).le heps0.le)

/-- The retained source construction supplies the complete scattering carrier at the completion
moment budget.  Its epsilon parameter is the explicit source-size budget. -/
theorem globalScatteringData
    (R : SourceConstruction P W f0 EC KF epsStar u)
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hm : completionMomentOrder d ≤ Nat.floor P.m)
    (hs : P.s < 1) {eps0 : ℝ} (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0)
    (hsmall : sourceConstructionCost d P * eps0 ≤ epsStar)
    (hW : ∀ k : LatticeVec d, k ≠ 0 →
      ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hCW : 0 < C_W) (hzero : IndepMV.sourceTotalMass u = 0) :
    let q := d / 2 + 1
    let mrange := d / 2 + 2
    let Nscat := Nat.floor P.m - 1
    let C_R := Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0
    let gammaRes := Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0
    let Kρ := Density.KRho d P C_R gammaRes
    let KE := KEnerAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m)
        (bgThetaZero P (analyticMomentFamilyOfSchwartz f0)))
      (Cb1Of P) C_R gammaRes
    let ε := sourceConstructionCost d P * eps0
    ∃ SD : ScatteringData P W C_W 1 Nscat mrange q Kρ
        (((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * KE) ε
        (retainedEnvelopeConst d Nscat
          (retainedSobNorm Nscat 1 R.H.equilibrium)
          (regUniformConst d P ((d : ℝ) + 1) C_W EC.C_f0 EC.lam0 epsStar
            (analyticMomentFamilyOfSchwartz f0))),
      SD.f = R.H.scatCoeff q ∧ SD.dtTrace = R.H.globalDtTrace := by
  dsimp only
  have hq : d < 2 * (d / 2 + 1) := by omega
  have hq0 : d / 2 + 1 ≤ Nat.floor P.m := by
    have := completionMomentBudget hm
    omega
  have hq1 : 1 + (d / 2 + 1) ≤ Nat.floor P.m := by
    have := completionMomentBudget hm
    omega
  have hmq : d / 2 + 2 ≤ Nat.floor P.m := by
    have := completionMomentBudget hm
    omega
  have hbudget := completionMomentBudget hm
  have hN := completionScatteringRange hm
  have hM0 : 0 ≤ regUniformConst d P ((d : ℝ) + 1) C_W EC.C_f0 EC.lam0 epsStar
      (analyticMomentFamilyOfSchwartz f0) := regUniformConst_nonneg _ _ _ _ _ _ _ _
  have hW' : ∀ k : LatticeVec d, k ≠ 0 →
      ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + (1 : ℝ))) := by
    simpa only [one_add_one_eq_two] using hW
  have hKE : 0 ≤ KEnerAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m)
        (bgThetaZero P (analyticMomentFamilyOfSchwartz f0)))
      (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) := by
    exact (one_le_KEnerAt d P _ _
      (Background.Cstar_nonneg hCW.le
        (bgThetaZero_nonneg P (analyticMomentFamilyOfSchwartz f0)))
      (Cb1Of_nonneg P)).trans' zero_le_one
  obtain ⟨SD, hf, hdt, _⟩ := R.H.globalScatteringData
    (q := d / 2 + 1) (mrange := d / 2 + 2) (Nscat := Nat.floor P.m - 1)
    (W := W) (C_W := C_W) (gamma := 1) (S := R.paddedS)
    (M := regUniformConst d P ((d : ℝ) + 1) C_W EC.C_f0 EC.lam0 epsStar
      (analyticMomentFamilyOfSchwartz f0))
    (BEe := 2 * KEnerAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m)
        (bgThetaZero P (analyticMomentFamilyOfSchwartz f0)))
      (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) *
        (sourceConstructionCost d P * eps0))
    (BEd := regUniformConst d P ((d : ℝ) + 1) C_W EC.C_f0 EC.lam0 epsStar
      (analyticMomentFamilyOfSchwartz f0))
    (KRho := Density.KRho d P (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0))
    (KEner := ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * KEnerAt d P
      (Background.Cstar P.sigma C_W d (Nat.floor P.m)
        (bgThetaZero P (analyticMomentFamilyOfSchwartz f0)))
      (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0))
    (eps0 := sourceConstructionCost d P * eps0)
    hq hq0 hq1 hmq hbudget hN hW' hCW (by norm_num) R.kernel R.potentialConst
    hM0 R.horizonTime R.paddedFamily R.classConst
    (fun eps _ t k ↦ R.paddedRegularity eps t k)
    (fun eps _ t ↦ R.paddedVelocity eps t)
    (fun eps _ Twin ↦ R.paddedGevrey eps Twin)
    (mul_nonneg (mul_nonneg (by norm_num) hKE)
      (mul_nonneg (sourceConstructionCost_pos _ _).le heps0.le))
    hM0 (Density.KRho_pos _ _ _ _).le
    (mul_nonneg (Nat.cast_nonneg _) hKE)
    (mul_nonneg (sourceConstructionCost_pos _ _).le heps0.le)
    (fun tau htau ↦ R.eventually_padded_enerFun_le_sourceBudget
      D hs heps0 hsize hsmall tau htau)
    (fun eps heps tau htau ↦ R.padded_enerFun_le_classConst eps heps tau htau)
    (by apply le_of_eq; ring)
    positiveScaleSeq positiveScaleSeq_pos positiveScaleSeq_le_one positiveScaleSeq_tendsto
    R.positiveScaleSeq_densityTrace_measurable
    R.positiveScaleSeq_rhoIntegrand_ne_top
    (R.positiveScaleSeq_rho_eps_le_sourceBudget D hs heps0 hsize hsmall)
    (fun tau htau ↦ R.bareTrace_globalCoeff_zero_of_sourceTotalMass D
      (by omega) hzero htau)
  exact ⟨SD, hf, hdt⟩

end SourceConstruction

end

end LandauDamping.Limit
