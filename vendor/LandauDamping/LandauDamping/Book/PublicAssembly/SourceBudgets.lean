import LandauDamping.Book.PublicAssembly.SourceConstruction
import LandauDamping.Limit.GlobalData.EnerBudget

/-! # Sharp source budgets retained by the public construction

The class constant remains fixed at the construction threshold.  These lemmas separately recover
the sharper density and energy bounds at the actual source-size budget from the retained window
exports.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

namespace SourceConstruction

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
  {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
  {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
  {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual source-size budget supplies the small-data input consumed by every member of the
positive scale window. -/
theorem smallDataAt_sourceBudget
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hs : P.s < 1) {eps0 : ℝ} (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0) (eps : ℝ) (heps : 0 < eps) :
    SmallDataAt P (datumRadius P)
      (fun alpha ↦ mixedCoeffUncurry (boundedSourceApproxCarrier eps u alpha))
      (sourceConstructionCost d P * eps0) :=
  smallDataAt_boundedSourceApproxCarrier D hs heps heps0 hsize

/-- Sharp density budget for an original solution inside the positive scale window. -/
theorem rho_eps_le_sourceBudget
    (R : SourceConstruction P W f0 EC KF epsStar u)
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hs : P.s < 1) {eps0 : ℝ} (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0)
    (hsmall : sourceConstructionCost d P * eps0 ≤ epsStar)
    {eps : ℝ} (heps : eps ∈ Set.Ioc (0 : ℝ) R.epsMax) (T : ℝ) (hT : 0 ≤ T) :
    Rho_eps P (fun t k ↦ densityTrace eps ((R.S eps).a t 0) t k) T ≤
      2 * Density.KRho d P
        (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) *
          (sourceConstructionCost d P * eps0) := by
  exact ((R.exports eps heps).hbudget.2.2
    (sourceConstructionCost d P * eps0)
    (mul_pos (sourceConstructionCost_pos d P) heps0) hsmall
    (smallDataAt_sourceBudget D hs heps0 hsize eps heps.1) T hT).1

/-- Sharp energy budget for an original solution inside the positive scale window. -/
theorem ener_eps_le_sourceBudget
    (R : SourceConstruction P W f0 EC KF epsStar u)
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hs : P.s < 1) {eps0 : ℝ} (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0)
    (hsmall : sourceConstructionCost d P * eps0 ≤ epsStar)
    {eps : ℝ} (heps : eps ∈ Set.Ioc (0 : ℝ) R.epsMax) (T : ℝ) (hT : 0 ≤ T) :
    Ener_eps P (fun t alpha ↦ mixedCoeffUncurry ((R.S eps).a t alpha)) T ≤
      2 * KEnerAt d P
        (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P
          (analyticMomentFamilyOfSchwartz f0)))
        (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
        (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) *
          (sourceConstructionCost d P * eps0) := by
  exact ((R.exports eps heps).hbudget.2.2
    (sourceConstructionCost d P * eps0)
    (mul_pos (sourceConstructionCost_pos d P) heps0) hsmall
    (smallDataAt_sourceBudget D hs heps0 hsize eps heps.1) T hT).2

/-- The padded all-scale family retains the fixed class energy bound at every nonnegative time. -/
theorem padded_enerFun_le_classConst
    (R : SourceConstruction P W f0 EC KF epsStar u) (eps : ℝ) (heps : 0 < eps)
    (tau : ℝ) (htau : 0 ≤ tau) :
    EnergyBootstrap.enerFun P
      (fun s alpha ↦ mixedCoeffUncurry ((R.paddedS eps).a s alpha)) tau ≤
      regUniformConst d P ((d : ℝ) + 1) C_W EC.C_f0 EC.lam0 epsStar
        (analyticMomentFamilyOfSchwartz f0) := by
  let n := Nat.ceil tau
  have ht : tau ∈ Set.Icc (0 : ℝ) (R.H.horizon n).toEpsilonLimitSetup.T := by
    refine ⟨htau, ?_⟩
    rw [R.horizonTime n]
    have hceil : tau ≤ (Nat.ceil tau : ℝ) := Nat.le_ceil tau
    linarith
  have h := ((R.H.horizon n).toEpsilonLimitSetup.C eps heps).hener tau ht
  rw [R.classConst n] at h
  simpa only [EnergyBootstrap.enerFun, R.paddedFamily n eps tau] using h

/-- Near zero, the padded family obeys the sharp pointwise energy budget determined by the
actual source size. -/
theorem eventually_padded_enerFun_le_sourceBudget
    (R : SourceConstruction P W f0 EC KF epsStar u)
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hs : P.s < 1) {eps0 : ℝ} (heps0 : 0 < eps0)
    (hsize : IndepMV.sourceDatumSize D ≤ eps0)
    (hsmall : sourceConstructionCost d P * eps0 ≤ epsStar)
    (tau : ℝ) (htau : 0 ≤ tau) :
    ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      EnergyBootstrap.enerFun P
        (fun s alpha ↦ mixedCoeffUncurry ((R.paddedS eps).a s alpha)) tau ≤
        2 * KEnerAt d P
          (Background.Cstar P.sigma C_W d (Nat.floor P.m) (bgThetaZero P
            (analyticMomentFamilyOfSchwartz f0)))
          (Cb1Of P) (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
          (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0) *
            (sourceConstructionCost d P * eps0) := by
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT R.epsMax_pos] with eps heps hwin
  have hclass := (R.exports eps hwin).hclass tau htau
  have hbdd : BddAbove (EnergyBootstrap.enerFun P
      (fun s alpha ↦ mixedCoeffUncurry ((R.S eps).a s alpha)) '' Set.Icc 0 tau) := by
    refine ⟨regUniformConst d P ((d : ℝ) + 1) C_W EC.C_f0 EC.lam0 epsStar
      (analyticMomentFamilyOfSchwartz f0), ?_⟩
    rintro y ⟨s, hsI, rfl⟩
    exact hclass.hener s hsI
  have hsharp := enerFun_le_of_Ener_eps_le P
    (fun s alpha ↦ mixedCoeffUncurry ((R.S eps).a s alpha)) hbdd
    (R.ener_eps_le_sourceBudget D hs heps0 hsize hsmall hwin tau htau)
    ⟨htau, le_rfl⟩
  rw [R.paddedWindow eps hwin]
  exact hsharp

end SourceConstruction

end

end LandauDamping.Limit
