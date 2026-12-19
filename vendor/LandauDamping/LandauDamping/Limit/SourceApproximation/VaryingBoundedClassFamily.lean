import LandauDamping.Limit.SourceApproximation.VaryingClassFamily
import LandauDamping.Limit.EpsilonLimit.UniformField.BoundedBackground

/-! # Varying source construction at a prescribed equilibrium budget
The threshold is chosen at an upper bound for the equilibrium background norm. All regularized
witnesses and their quantitative exports are retained by the same diagonal construction.
-/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
variable {d : ℕ}

/-- One diagonal family for a scale-indexed datum. Constants are fixed before that datum. -/
theorem exists_regClassFamily_uniform_of_approximation_bounded_background_pinned
    (P : LDParameters d)
    (htrace : d / 2 + 2 ≤ Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2) {q0 C_W gamma : ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ k, W (-k) = conj (W k))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0)
    (hf0conj : conjRefl (f0 0) = f0 0)
    (hf0meas : ∀ beta, Measurable fun xi : EuclideanSpace ℝ (Fin d) => f0 beta 0 xi)
    (thetaCap : ℝ) (htheta : bgThetaZero P f0 ≤ thetaCap) :
    ∃ KF epsStar,
    KF = boundedBackgroundPinnedFieldDefault P C_W EC.C_f0 EC.lam0 EC.G0 gamma thetaCap
      (by omega) has hathr (Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hstar)
      (Volterra.Resolvent.kappa0_nonneg hCW.le EC.hC_f0 EC.hlam0) hCW EC.G0_nonneg
      ((bgThetaZero_nonneg P f0).trans htheta) ∧
    epsStar = boundedBackgroundThreshold P C_W EC.C_f0 EC.lam0 gamma thetaCap
      (by omega) has hathr (Volterra.Resolvent.gammaRes_pos EC.hlam0 EC.hstar)
      (Volterra.Resolvent.kappa0_nonneg hCW.le EC.hC_f0 EC.hlam0) hCW ∧
    0 ≤ KF ∧ 0 < epsStar ∧
    ∀ (Nin Gf0 Gin lam' : ℝ → ℝ) (Sf0 Sin : ℝ → ℕ → ℝ)
      (fapp : ℝ → (Fin d → ℕ) → MixedCoeffField d d),
      (∀ eps, 0 < eps → InitialClassAt P (lam' eps) (fapp eps)) →
      (∀ eps, 0 < eps → MomentData d q0 (Sf0 eps) (Sin eps) f0 (fapp eps)) →
      (∀ eps, 0 < eps → GevData d P (Gf0 eps) (Gin eps) f0 (fapp eps)) →
      (∀ eps, 0 < eps → conjRefl (fapp eps 0) = fapp eps 0) →
      (∀ eps, 0 < eps → mixedL2Norm (fapp eps 0) ≤ Nin eps) →
      ∀ epsInternal, 0 < epsInternal → epsInternal ≤ epsStar →
      (∀ eps, 0 < eps → SmallDataAt P (lam' eps)
        (fun alpha => mixedCoeffUncurry (fapp eps alpha)) epsInternal) →
      ∃ S : ∀ eps, RegProfileSolution P eps W,
        ∀ eps, 0 < eps → eps ≤ 1 →
          eps ≤ Density.eps1 P
            (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
          VaryingClassExports P (q0 := q0) (C_W := C_W) (gamma := gamma) (N := N)
            W (fapp := fapp eps) EC (lam' eps) KF epsStar epsInternal eps (S eps) := by
  classical
  have hq : d < 2 * Nat.floor P.m := by omega
  obtain ⟨KF, epsStar, hKFeq, hStarEq, hKF, hstar, hprod⟩ :=
    exists_uniform_fieldCoeff_bound_of_classes_bounded_background_pinned P hq has hathr hq0.q0Admissible.1
      hCW hgam W hW hWconj EC hf0conj hf0meas thetaCap htheta
  refine ⟨KF, epsStar, ?_, ?_, hKF, hstar, ?_⟩
  · simpa only using hKFeq
  · simpa only using hStarEq
  intro Nin Gf0 Gin lam' Sf0 Sin fapp hIC hMD hGD happconj hNin
    epsInternal hInternal hInternalStar hsmallInternal
  have hwin : ∀ eps, 0 < eps → eps ≤ 1 →
      eps ≤ Density.eps1 P
        (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
      ∃ S : RegProfileSolution P eps W,
        VaryingClassExports P (q0 := q0) (C_W := C_W) (gamma := gamma) (N := N)
          W (fapp := fapp eps) EC (lam' eps) KF epsStar epsInternal eps S := by
    intro eps heps he1 heWindow
    obtain ⟨F, hf0, hinit, hareg, hvel, hconj, hgev, hbudget, hfield⟩ :=
      hprod (Nin eps) (Gf0 eps) (Gin eps) (lam' eps) (Sf0 eps) (Sin eps) (fapp eps)
        (hIC eps heps) (hMD eps heps) (hGD eps heps) (happconj eps heps) (hNin eps heps)
    let S := F eps
    have hb := hbudget eps heps he1 heWindow
    have Q : RegClassQual P eps W q0 S := by
      constructor
      · intro alpha halpha
        rw [show S.f0 = f0 from hf0 eps]
        have hlam1 : 0 < P.lam1 := lt_trans (lam_pos P 0) (lam_zero_lt_lam1 P)
        have hfgev := weightedCoeffSq_ne_top_of_gevBound_order P
          (r := P.sigma + 1) (mu := lam P 0) (lam_pos P 0).le hlam1
          ((hGD eps heps).hf0gev alpha halpha)
        refine ⟨l1L2Norm_ne_top_of_gevrey_fin P hq0.pmidAdmissible 0 _ hfgev
          (fun k => ((hMD eps heps).hf0contAll alpha k).aestronglyMeasurable), ?_⟩
        have hw : sobolevGevreyWeight (d := d) (n := d) (q0 + 1) 0 P.s =
            sobolevWeight (q0 + 1) := by
          funext k eta; rw [sobolevGevreyWeight_lam_zero, sobolevWeight_apply]
        simpa only [hw] using weightedCoeffSq_ne_top_of_gevBound_order P
          (r := q0 + 1) (mu := 0) (le_refl 0) hlam1 ((hGD eps heps).hf0gev alpha halpha)
      · intro alpha
        rw [show S.f0 = f0 from hf0 eps]
        exact (measurable_from_prod_countable_right
          (fun k => ((hMD eps heps).hf0contAll alpha k).measurable)).aestronglyMeasurable
    refine ⟨S, ?_⟩
    refine VaryingClassExports.mk (hf0 eps) (hinit eps heps) (hareg eps heps)
      (hvel eps heps) (hconj eps heps) (hgev eps heps) hb
      (hfield eps heps he1 heWindow) ?_
    intro T hT
    have henergy := (hb.2.2 epsInternal hInternal hInternalStar ?_ T hT).2
    · exact regClass_of_window_energy P S heps htrace hq0 hN hCW hgam hW hWconj Q
        (fun t _ => hconj eps heps t) (fun t _ => hvel eps heps t)
        (fun t _ => hareg eps heps t)
        (fun Twin => (hgev eps heps Twin).imp fun l hl => hl.imp fun G hG =>
          ⟨hG.1, fun t ht alpha ha => (hG.2 t ht alpha ha).1⟩)
        (by
          rw [hf0 eps]
          exact xmid_f0_le_regUniformConst
            d P q0 C_W EC.C_f0 EC.lam0 epsInternal f0)
        (by
          rw [hf0 eps]
          exact xlow_f0_le_regUniformConst
            d P q0 C_W EC.C_f0 EC.lam0 epsInternal f0)
        (le_trans henergy (topEner_mul_le_regUniformConst d P q0 C_W EC.C_f0 EC.lam0 epsInternal f0))
    · exact hsmallInternal eps heps
  choose Swin hSwin using hwin
  choose Sout hSout using fun eps => exists_regProfileSolution_f0 P eps W EC.hf0vel EC.hf0hom
  let S : ∀ eps, RegProfileSolution P eps W := fun eps =>
    if h : 0 < eps ∧ eps ≤ 1 ∧ eps ≤ Density.eps1 P
      (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
      (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0
    then Swin eps h.1 h.2.1 h.2.2 else Sout eps
  refine ⟨S, ?_⟩
  intro eps heps he1 heWindow
  dsimp only [S]
  rw [dif_pos ⟨heps, ⟨he1, heWindow⟩⟩]
  convert hSwin eps heps he1 heWindow using 1


/-- Compatibility wrapper retaining the original existential interface. -/
theorem exists_regClassFamily_uniform_of_approximation_bounded_background (P : LDParameters d)
    (htrace : d / 2 + 2 ≤ Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2) {q0 C_W gamma : ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ k, W (-k) = conj (W k))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0)
    (hf0conj : conjRefl (f0 0) = f0 0)
    (hf0meas : ∀ beta, Measurable fun xi : EuclideanSpace ℝ (Fin d) => f0 beta 0 xi)
    (thetaCap : ℝ) (htheta : bgThetaZero P f0 ≤ thetaCap) :
    ∃ KF epsStar, 0 ≤ KF ∧ 0 < epsStar ∧
    ∀ (Nin Gf0 Gin lam' : ℝ → ℝ) (Sf0 Sin : ℝ → ℕ → ℝ)
      (fapp : ℝ → (Fin d → ℕ) → MixedCoeffField d d),
      (∀ eps, 0 < eps → InitialClassAt P (lam' eps) (fapp eps)) →
      (∀ eps, 0 < eps → MomentData d q0 (Sf0 eps) (Sin eps) f0 (fapp eps)) →
      (∀ eps, 0 < eps → GevData d P (Gf0 eps) (Gin eps) f0 (fapp eps)) →
      (∀ eps, 0 < eps → conjRefl (fapp eps 0) = fapp eps 0) →
      (∀ eps, 0 < eps → mixedL2Norm (fapp eps 0) ≤ Nin eps) →
      ∀ epsInternal, 0 < epsInternal → epsInternal ≤ epsStar →
      (∀ eps, 0 < eps → SmallDataAt P (lam' eps)
        (fun alpha => mixedCoeffUncurry (fapp eps alpha)) epsInternal) →
      ∃ S : ∀ eps, RegProfileSolution P eps W,
        ∀ eps, 0 < eps → eps ≤ 1 →
          eps ≤ Density.eps1 P
            (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) C_W EC.G0 →
          VaryingClassExports P (q0 := q0) (C_W := C_W) (gamma := gamma) (N := N)
            W (fapp := fapp eps) EC (lam' eps) KF epsStar epsInternal eps (S eps) := by
  obtain ⟨KF, epsStar, -, -, hKF, hstar, hmain⟩ :=
    exists_regClassFamily_uniform_of_approximation_bounded_background_pinned P htrace has hathr
      hq0 hN hCW hgam W hW hWconj EC hf0conj hf0meas thetaCap htheta
  exact ⟨KF, epsStar, hKF, hstar, hmain⟩

end
end LandauDamping.Limit
