import LandauDamping.Limit.EpsilonLimit.UniformField.Bound
import LandauDamping.Limit.EpsilonLimit.UniformField.ClassFromBounds

/-! # Same-family classes for a varying source datum -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff ENNReal

noncomputable section
variable {d : ℕ}

/-- All conclusions of the public producer at one member of the diagonal family. -/
structure VaryingClassExports (P : LDParameters d) {q0 C_W gamma : ℝ} {N : ℕ}
    (W : LatticeVec d → ℂ) {f0 fapp : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0) (lam' KF epsStar epsBudget eps : ℝ)
    (S : RegProfileSolution P eps W) where
  hf0 : S.f0 = f0
  hinit : ∀ beta, S.a 0 beta = fapp beta
  hareg : ∀ t k, ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta))
  hvel : ∀ t, IsVelocityMomentFamily (S.a t)
  hconj : ∀ t k eta, S.a t 0 (-k) (-eta) = conj (S.a t 0 k eta)
  hgev : ∀ Twin, ∃ lwin Gwin, lam P 0 < lwin ∧
    ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      GevBound lwin P.s Gwin (S.a t alpha) ∧
      GevBound lwin P.s Gwin (regProfileRhs eps W S.f0 t (S.a t) alpha)
  hbudget :
    (∀ k, Measurable fun t => densityTrace eps (S.a t 0) t k) ∧
    (∀ T, 0 ≤ T → (∫⁻ t in Set.Ioc (0 : ℝ) T,
      rhoIntegrand P (fun t k => densityTrace eps (S.a t 0) t k) t) ≠ ⊤) ∧
    ∀ eps0, 0 < eps0 → eps0 ≤ epsStar →
      SmallDataAt P lam' (fun alpha => mixedCoeffUncurry (fapp alpha)) eps0 →
      ∀ T, 0 ≤ T →
        Rho_eps P (fun t k => densityTrace eps (S.a t 0) t k) T ≤
          2 * Density.KRho d P
            (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0 ∧
        Ener_eps P (fun t alpha => mixedCoeffUncurry (S.a t alpha)) T ≤
          2 * KEnerAt d P
            (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P f0))
            (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) * eps0
  hfield : ∀ eps0, 0 < eps0 → eps0 ≤ epsStar →
    SmallDataAt P lam' (fun alpha => mixedCoeffUncurry (fapp alpha)) eps0 →
    ∀ T, 0 < T → ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), ∀ j : Fin d,
      ∑' k : {k : LatticeVec d // k ≠ 0},
        ENNReal.ofReal (Real.exp (2 * P.lam2 *
          mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s) *
          ‖fieldCoeff eps W (S.a t 0) t k.1 j‖ ^ 2) ≤
        ENNReal.ofReal (KF * eps0 ^ 2)
  hclass : ∀ T, 0 ≤ T → RegClass P eps W q0 T
    (regUniformConst d P q0 C_W EC.C_f0 EC.lam0 epsBudget f0) C_W gamma N S

/-- One diagonal family for a scale-indexed datum. Constants are fixed before that datum. -/
theorem exists_regClassFamily_uniform_of_approximation (P : LDParameters d)
    (htrace : d / 2 + 2 ≤ Nat.floor P.m) (has : P.a < P.s)
    (hathr : P.a < (3 * P.s - 1) / 2) {q0 C_W gamma : ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ k, W (-k) = conj (W k))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0)
    (hf0conj : conjRefl (f0 0) = f0 0)
    (hf0meas : ∀ beta, Measurable fun xi : EuclideanSpace ℝ (Fin d) => f0 beta 0 xi) :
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
  classical
  have hq : d < 2 * Nat.floor P.m := by omega
  obtain ⟨KF, epsStar, hKF, hstar, hprod⟩ :=
    exists_uniform_fieldCoeff_bound_of_classes P hq has hathr hq0.q0Admissible.1
      hCW hgam W hW hWconj EC hf0conj hf0meas
  refine ⟨KF, epsStar, hKF, hstar, ?_⟩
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

end
end LandauDamping.Limit
