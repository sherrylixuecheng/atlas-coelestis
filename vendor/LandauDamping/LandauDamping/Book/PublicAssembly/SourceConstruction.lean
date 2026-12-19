import LandauDamping.Limit.SourceApproximation.SourceEstimates
import LandauDamping.Limit.SourceApproximation.GlobalFromWindow
import LandauDamping.Book.PublicAssembly.CompletionParameters
import LandauDamping.Limit.DensityThreshold
import LandauDamping.Limit.EpsilonLimit.GlobalSolution
import LandauDamping.Limit.SourceApproximation.VaryingBoundedClassFamily
import LandauDamping.Limit.EquilibriumBridge.QuantitativeNorms
import LandauDamping.Limit.EquilibriumBridge.ConstructionConstant

/-! # Construction from finite source data
The threshold and the regularized class constant are fixed before the perturbation. Qualitative
approximation envelopes are constructed internally and do not occur in those constants.
-/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff FourierTransform
noncomputable section
variable {d : ℕ}

/-- One source construction retaining the same regularized witnesses for later quantitative
limit estimates. All horizons use the same family and the same class constant. -/
structure SourceConstruction (P : LDParameters d) (W : LatticeVec d → ℂ) {C_W : ℝ}
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0))
    (KF epsStar : ℝ) (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) where
  S : ∀ eps : ℝ, RegProfileSolution P eps W
  epsMax : ℝ
  epsMax_pos : 0 < epsMax
  exports : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax,
    VaryingClassExports P (q0 := (d : ℝ) + 1) (C_W := C_W) (gamma := 1) (N := d + 2)
      W (fapp := boundedSourceApproxCarrier eps u) EC (datumRadius P) KF epsStar epsStar
      eps (S eps)
  paddedS : ∀ eps : ℝ, RegProfileSolution P eps W
  H : GlobalEquationFamily P
  kernel : H.kernel = W
  equilibrium : H.equilibrium = analyticMomentFamilyOfSchwartz f0
  classConst : ∀ n, (H.horizon n).toEpsilonLimitSetup.M =
    regUniformConst d P ((d : ℝ) + 1) C_W EC.C_f0 EC.lam0 epsStar
      (analyticMomentFamilyOfSchwartz f0)
  sobolevOrder : ∀ n, (H.horizon n).toEpsilonLimitSetup.q0 = (d : ℝ) + 1
  potentialOrder : ∀ n, (H.horizon n).toEpsilonLimitSetup.gamma = 1
  commutatorOrder : ∀ n, (H.horizon n).toEpsilonLimitSetup.N = d + 2
  horizonTime : ∀ n, (H.horizon n).toEpsilonLimitSetup.T = (n : ℝ) + 1
  potentialConst : H.potentialConst = C_W
  paddedFamily : ∀ n eps t alpha,
    ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (paddedS eps).a t alpha
  paddedWindow : ∀ eps, eps ∈ Set.Ioc (0 : ℝ) epsMax → paddedS eps = S eps
  paddedZero : ∀ eps, eps ∉ Set.Ioc (0 : ℝ) epsMax → ∀ t alpha,
    (paddedS eps).a t alpha = 0
  paddedVelocity : ∀ eps t, IsVelocityMomentFamily ((paddedS eps).a t)
  paddedRegularity : ∀ eps t k, ContDiff ℝ ∞
    (fun zeta : X d ↦ (paddedS eps).a t 0 k (xToEuclidean zeta))
  paddedGevrey : ∀ eps Twin, ∃ lwin Gwin, lam P 0 < lwin ∧
    ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      GevBound lwin P.s Gwin ((paddedS eps).a t alpha) ∧
      GevBound lwin P.s Gwin
        (regProfileRhs eps W (paddedS eps).f0 t ((paddedS eps).a t) alpha)
  family : ∀ n eps, eps ∈ Set.Ioc (0 : ℝ) epsMax → ∀ t alpha,
    ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha

/-- The retained global carrier solves the physical equation with the prescribed kernel. -/
theorem SourceConstruction.vlasov
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W f0 EC KF epsStar u)
    (hq : d < 2 * Nat.floor P.m) {t : ℝ} (ht : 0 < t)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ L : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
      HasFDerivAt (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        R.H.globalClassicalSolution p.1 p.2.1 p.2.2) L (t, x, v) ∧
      L ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d))) +
        ∑ j : Fin d, physicalField W (R.H.globalCoeff t) t x j *
          L ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) = 0 := by
  obtain ⟨L, hL, hvl⟩ := R.H.globalClassicalSolution_vlasov hq le_rfl ht x v
  exact ⟨L, hL, by rwa [R.kernel] at hvl⟩

/-- Every horizon's class constant is controlled by the displayed analytic moment bound. -/
theorem SourceConstruction.classConst_le_analyticBound
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W f0 EC KF epsStar u)
    {M0 : ℕ} {lam0 delta0 : ℝ} (hm : Nat.floor P.m ≤ M0)
    (hCW : 0 ≤ C_W) (hstar : 0 ≤ epsStar) (hgap : P.lam1 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    (hmom : physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) ≤ delta0)
    (n : ℕ) :
    (R.H.horizon n).toEpsilonLimitSetup.M ≤
      analyticRegUniformConstUpper d P ((d : ℝ) + 1) C_W EC.C_f0 EC.lam0 epsStar
        lam0 delta0 := by
  rw [R.classConst n]
  exact EquilibriumClass.regUniformConst_schwartz_le P
    ((d : ℝ) + 1) epsStar f0 EC hm (by positivity) hCW hstar
    ((source_lam1_pos P).trans hgap) hgap hfin hmom

private theorem measurable_source_equilibrium
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (beta : Fin d → ℕ) :
    Measurable (fun eta => analyticMomentFamilyOfSchwartz f0 beta 0 eta) := by
  simp_rw [analyticMomentFamilyOfSchwartz_zero_eq_fourier_momentSchwartz]
  fun_prop

/-- Every sufficiently small finite source datum has a coherent global construction, with no
datum-envelope or class-residual assumptions. The constants precede the datum quantifier. -/
theorem exists_sourceConstruction_pinned (P : LDParameters d)
    (htrace : d / 2 + 2 ≤ Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2) (hs : P.s < 1) (hsstar : P.sstar < 1)
    (hq0 : s3Admissible P ((d : ℝ) + 1))
    {C_W : ℝ} (hCW : 0 < C_W) (W : LatticeVec d → ℂ)
    (hW : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ k, W (-k) = conj (W k))
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    {M0 : ℕ} {lam0 : ℝ} (hm : Nat.floor P.m ≤ M0) (hlam1 : P.lam1 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    (deltaCap : ℝ)
    (hmom : physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) ≤ deltaCap)
    (EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0))
    (hf0conj : conjRefl (analyticMomentFamilyOfSchwartz f0 0) =
      analyticMomentFamilyOfSchwartz f0 0) :
    ∃ KF epsStar,
      KF = boundedBackgroundPinnedFieldDefault P C_W EC.C_f0 EC.lam0 EC.G0 1
        (bgThetaZeroAbsorbConst P lam0 * deltaCap) (by omega) has hathr
        (Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hstar)
        (Volterra.Resolvent.kappa0_nonneg hCW.le EC.hC_f0 EC.hlam0) hCW EC.G0_nonneg
        (mul_nonneg (bgThetaZeroAbsorbConst_nonneg P hlam1.le)
          (le_trans (physicalMomentSum_nonneg _ _ _) hmom)) ∧
      epsStar = boundedBackgroundThreshold P C_W EC.C_f0 EC.lam0 1
        (bgThetaZeroAbsorbConst P lam0 * deltaCap) (by omega) has hathr
        (Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hstar)
        (Volterra.Resolvent.kappa0_nonneg hCW.le EC.hC_f0 EC.hlam0) hCW ∧
      0 ≤ KF ∧ 0 < epsStar ∧
      ∀ (u : X d → EuclideanSpace ℝ (Fin d) → ℂ)
        (a : (Fin d → ℕ) → MixedCoeffField d d)
        (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a),
        IndepMV.sourceDatumSize D ≤ epsStar / sourceConstructionCost d P →
        Nonempty (SourceConstruction P W f0 EC KF epsStar u) := by
  classical
  have hlam0 : 0 < lam0 := (source_lam1_pos P).trans hlam1
  have hN : ((d + 2 : ℕ) : ℝ) = ((d : ℝ) + 1) + 1 := by push_cast; ring
  have hW' : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + (1 : ℝ))) := by
    simpa only [one_add_one_eq_two] using hW
  obtain ⟨KF, epsStar, hKFeq, hStarEq, hKF, hstar, hproduce⟩ :=
    exists_regClassFamily_uniform_of_approximation_bounded_background_pinned
      P htrace has hathr hq0 hN hCW
      (le_refl 1) W hW' hWconj EC hf0conj (measurable_source_equilibrium f0)
      (bgThetaZeroAbsorbConst P lam0 * deltaCap)
      (le_trans (bgThetaZero_analyticMomentFamilyOfSchwartz_le P f0 hm hlam1 hfin)
        (mul_le_mul_of_nonneg_left hmom (bgThetaZeroAbsorbConst_nonneg P hlam1.le)))
  refine ⟨KF, epsStar, ?_, ?_, hKF, hstar, ?_⟩
  · simpa only using hKFeq
  · simpa only using hStarEq
  intro u a D hsize
  have hclasses (eps : ℝ) := exists_sourceApproxCarrier_classes P hsstar f0 hm hlam0 hfin
    D (source_lam1_pos P) (s_pos P) (sourceApproximationScale_pos eps)
    (lam_zero_lt_datumRadius P).le (datumRadius_lt_lam1 P)
    (le_refl (mixedL2Norm (boundedSourceApproxCarrier eps u 0)))
  choose Sf0 Sin Gf0 Gin hMD hGD hIC hconj hNin using hclasses
  have hsmall : ∀ eps, 0 < eps → SmallDataAt P (datumRadius P)
      (fun alpha => mixedCoeffUncurry (boundedSourceApproxCarrier eps u alpha)) epsStar := by
    intro eps heps
    have hh := smallDataAt_boundedSourceApproxCarrier D hs heps
      (div_pos hstar (sourceConstructionCost_pos d P)) hsize
    have heq : sourceConstructionCost d P * (epsStar / sourceConstructionCost d P) =
        epsStar := by field_simp [(sourceConstructionCost_pos d P).ne']
    rwa [heq] at hh
  obtain ⟨S, hS⟩ := hproduce
    (fun eps => mixedL2Norm (boundedSourceApproxCarrier eps u 0)) Gf0 Gin
    (fun _ => datumRadius P) Sf0 Sin (fun eps => boundedSourceApproxCarrier eps u)
    (fun eps _ => hIC eps) (fun eps _ => hMD eps) (fun eps _ => hGD eps)
    (fun eps _ => hconj eps) (fun eps _ => hNin eps)
    epsStar hstar le_rfl hsmall
  let epsMax := min 1 (Density.eps1 P
    (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
    (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0)
  have hmax : 0 < epsMax := by
    apply lt_min (by norm_num)
    exact EC.density_eps1_pos hCW.le
  have hE : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax,
      VaryingClassExports P (q0 := (d : ℝ) + 1) (C_W := C_W) (gamma := 1) (N := d + 2)
        W (fapp := boundedSourceApproxCarrier eps u) EC (datumRadius P) KF epsStar epsStar
        eps (S eps) := by
    intro eps heps
    exact hS eps heps.1 (heps.2.trans (min_le_left _ _))
      (heps.2.trans (min_le_right _ _))
  obtain ⟨H, Sp, hHW, hHq, hHT, hHM, hHCW, hHgamma, hHN, hHf0, hHSp, hSpwin, hSpzero,
      hSpvel, hSpreg, hSpgev⟩ :=
    exists_globalEquationFamily_of_varyingDatum_window P (by omega) hq0 hN hCW
      (le_refl 1) W hW' hWconj (fun eps => boundedSourceApproxCarrier eps u)
      (IndepMV.signedRetainedSource (Nat.floor P.m) a) EC S (fun _ => datumRadius P)
      hmax hE
      (fun eps heps _ ha => aestronglyMeasurable_boundedSourceApproxCarrier D hs heps.1 ha)
      (fun eps heps _ ha => weightedCoeffSq_boundedSourceApproxCarrier_sobolev_ne_top
        D hs (by positivity) heps.1 ha)
      (fun alpha _ => D.aestronglyMeasurable_signedRetainedSource alpha)
      (fun _ ha => weightedCoeffSq_signedRetainedSource_sobolev_ne_top D (by positivity) ha)
      (tendsto_xlowNorm_boundedSourceApproxCarrier D hs (by positivity))
  have hHfamily : ∀ n eps, eps ∈ Set.Ioc (0 : ℝ) epsMax → ∀ t alpha,
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha := by
    intro n eps heps t alpha
    rw [hHSp n eps t alpha, hSpwin eps heps]
  exact ⟨{ S := S, epsMax := epsMax, epsMax_pos := hmax, exports := hE, paddedS := Sp,
           H := H
           kernel := (H.kernel_eq 0).symm.trans (hHW 0)
           equilibrium := (H.equilibrium_eq 0).symm.trans (hHf0 0)
           classConst := hHM, sobolevOrder := hHq, horizonTime := hHT
           potentialOrder := hHgamma, commutatorOrder := hHN
           potentialConst := by exact hHCW 0
           paddedFamily := hHSp, paddedWindow := hSpwin, paddedZero := hSpzero
           paddedVelocity := hSpvel, paddedRegularity := hSpreg, paddedGevrey := hSpgev
           family := hHfamily }⟩


/-- Compatibility wrapper retaining the original source-construction interface. -/
theorem exists_sourceConstruction (P : LDParameters d)
    (htrace : d / 2 + 2 ≤ Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2) (hs : P.s < 1) (hsstar : P.sstar < 1)
    (hq0 : s3Admissible P ((d : ℝ) + 1))
    {C_W : ℝ} (hCW : 0 < C_W) (W : LatticeVec d → ℂ)
    (hW : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ k, W (-k) = conj (W k))
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    {M0 : ℕ} {lam0 : ℝ} (hm : Nat.floor P.m ≤ M0) (hlam1 : P.lam1 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    (EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0))
    (hf0conj : conjRefl (analyticMomentFamilyOfSchwartz f0 0) =
      analyticMomentFamilyOfSchwartz f0 0) :
    ∃ KF epsStar, 0 ≤ KF ∧ 0 < epsStar ∧
      ∀ (u : X d → EuclideanSpace ℝ (Fin d) → ℂ)
        (a : (Fin d → ℕ) → MixedCoeffField d d)
        (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a),
        IndepMV.sourceDatumSize D ≤ epsStar / sourceConstructionCost d P →
        Nonempty (SourceConstruction P W f0 EC KF epsStar u) := by
  obtain ⟨KF, epsStar, -, -, hKF, hstar, hmain⟩ :=
    exists_sourceConstruction_pinned P htrace has hathr hs hsstar hq0 hCW W hW hWconj f0 hm
      hlam1 hfin (physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0)) le_rfl EC
      hf0conj
  exact ⟨KF, epsStar, hKF, hstar, hmain⟩

end
end LandauDamping.Limit
