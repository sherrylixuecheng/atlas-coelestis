import LandauDamping.Limit.EquilibriumBridge.QuantitativeNorms
import LandauDamping.Limit.RegLicence.Numerical

/-! # A datum-only upper bound for the regularity construction constant -/

namespace LandauDamping
namespace Limit

open Background CylinderFourier Geometry

noncomputable section

variable {d : ℕ}

/-- The upper bound for `C_*` obtained from a bound on the physical analytic moment sum. -/
def analyticCstarUpper (P : LDParameters d) (C_W sourceLam0 delta0 : ℝ) : ℝ :=
  Background.Cstar P.sigma C_W d (Nat.floor P.m)
    (bgThetaZeroAbsorbConst P sourceLam0 * delta0)

/-- The corresponding upper bound for the energy constant `2 K_E`. -/
def analyticTopEnerConstUpper (d : ℕ) (P : LDParameters d)
    (C_W C_f0 equilibriumLam0 sourceLam0 delta0 : ℝ) : ℝ :=
  2 * KEnerAt d P (analyticCstarUpper P C_W sourceLam0 delta0) (Cb1Of P)
    (Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0)

/-- A bound for `regUniformConst` whose arguments contain no equilibrium coefficient family. -/
def analyticRegUniformConstUpper (d : ℕ) (P : LDParameters d)
    (q0 C_W C_f0 equilibriumLam0 epsStar sourceLam0 delta0 : ℝ) : ℝ :=
  max (analyticTopEnerConstUpper d P C_W C_f0 equilibriumLam0 sourceLam0 delta0 * epsStar)
    (max (xmidNormAbsorbConst q0 sourceLam0 d * delta0)
      (xlowNormAbsorbConst (q0 + 1) sourceLam0 * delta0))

theorem analyticCstarUpper_nonneg (P : LDParameters d) {C_W sourceLam0 delta0 : ℝ}
    (hCW : 0 ≤ C_W) (hgap : P.lam1 ≤ sourceLam0) (hdelta0 : 0 ≤ delta0) :
    0 ≤ analyticCstarUpper P C_W sourceLam0 delta0 := by
  exact Background.Cstar_nonneg hCW
    (mul_nonneg (bgThetaZeroAbsorbConst_nonneg P hgap) hdelta0)

theorem analyticTopEnerConstUpper_nonneg (d : ℕ) (P : LDParameters d)
    {C_W C_f0 equilibriumLam0 sourceLam0 delta0 : ℝ}
    (hCW : 0 ≤ C_W) (hgap : P.lam1 ≤ sourceLam0) (hdelta0 : 0 ≤ delta0) :
    0 ≤ analyticTopEnerConstUpper d P C_W C_f0 equilibriumLam0 sourceLam0 delta0 := by
  have hKE := one_le_KEnerAt d P
    (Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0)
    (analyticCstarUpper_nonneg P hCW hgap hdelta0) (Cb1Of_nonneg P)
  unfold analyticTopEnerConstUpper
  positivity

theorem analyticRegUniformConstUpper_nonneg (d : ℕ) (P : LDParameters d)
    {q0 C_W C_f0 equilibriumLam0 epsStar sourceLam0 delta0 : ℝ}
    (hq0 : 0 ≤ q0) (hsourceLam0 : 0 ≤ sourceLam0) (hdelta0 : 0 ≤ delta0) :
    0 ≤ analyticRegUniformConstUpper d P q0 C_W C_f0 equilibriumLam0 epsStar
      sourceLam0 delta0 := by
  unfold analyticRegUniformConstUpper
  exact le_trans
    (mul_nonneg (xlowNormAbsorbConst_nonneg (add_nonneg hq0 zero_le_one) hsourceLam0)
      hdelta0)
    (le_trans (le_max_right _ _) (le_max_right _ _))

theorem Cstar_mono_Theta0 {sigma C_W Theta0 Theta1 : ℝ} {d m : ℕ}
    (hCW : 0 ≤ C_W) (hTheta : Theta0 ≤ Theta1) :
    Background.Cstar sigma C_W d m Theta0 ≤ Background.Cstar sigma C_W d m Theta1 := by
  rw [Background.Cstar, Background.Cstar]
  exact mul_le_mul_of_nonneg_left hTheta (by
    positivity)

theorem KEnerAt_le_of_Cstar_le (d : ℕ) (P : LDParameters d) {Cstar0 Cstar1 : ℝ}
    (Cb1 C_R gamma : ℝ) (hCb1 : 0 ≤ Cb1) (hCstar : Cstar0 ≤ Cstar1) :
    KEnerAt d P Cstar0 Cb1 C_R gamma ≤ KEnerAt d P Cstar1 Cb1 C_R gamma := by
  rw [KEnerAt, KEnerAt, KEner, KEner]
  have hNm : (0 : ℝ) ≤ Nonlinear.Nm d (Nat.floor P.m) := Nat.cast_nonneg _
  have hKR : (0 : ℝ) ≤ Density.KRho d P C_R gamma :=
    le_trans zero_le_one (Density.one_le_KRho d P C_R gamma)
  gcongr

theorem topEnerConst_analyticMomentFamilyOfSchwartz_le
    (P : LDParameters d) (C_W C_f0 equilibriumLam0 : ℝ)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ}
    {sourceLam0 delta0 : ℝ} (hm : Nat.floor P.m ≤ M0)
    (hCW : 0 ≤ C_W) (hsourceGap : P.lam1 < sourceLam0)
    (hfin : AnalyticProfileL2 M0 sourceLam0 (schwartzProfile f0))
    (hmoment : physicalMomentSum M0 sourceLam0
      (analyticMomentFamilyOfSchwartz f0) ≤ delta0) :
    topEnerConst d P C_W C_f0 equilibriumLam0
        (analyticMomentFamilyOfSchwartz f0) ≤
      analyticTopEnerConstUpper d P C_W C_f0 equilibriumLam0 sourceLam0 delta0 := by
  have htheta := bgThetaZero_analyticMomentFamilyOfSchwartz_le P f0 hm hsourceGap hfin
  have habs : 0 ≤ bgThetaZeroAbsorbConst P sourceLam0 :=
    bgThetaZeroAbsorbConst_nonneg P hsourceGap.le
  have htheta' : bgThetaZero P (analyticMomentFamilyOfSchwartz f0) ≤
      bgThetaZeroAbsorbConst P sourceLam0 * delta0 :=
    htheta.trans (mul_le_mul_of_nonneg_left hmoment habs)
  have hCstar := Cstar_mono_Theta0 (sigma := P.sigma) (d := d)
    (m := Nat.floor P.m) hCW htheta'
  unfold topEnerConst analyticTopEnerConstUpper analyticCstarUpper
  gcongr
  exact KEnerAt_le_of_Cstar_le d P (Cb1Of P)
    (Volterra.Resolvent.kappa0 C_W C_f0 equilibriumLam0)
    (Volterra.Resolvent.gammaRes C_W C_f0 equilibriumLam0) (Cb1Of_nonneg P) hCstar

/-- The regularity constant used by the construction is bounded by a scalar depending only on
the parameters, the two analytic equilibrium constants, the regularization ceiling, the source
analytic radius, and a bound for the displayed physical moment sum. -/
theorem regUniformConst_analyticMomentFamilyOfSchwartz_le
    (P : LDParameters d) (q0 C_W C_f0 equilibriumLam0 epsStar : ℝ)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ}
    {sourceLam0 delta0 : ℝ} (hm : Nat.floor P.m ≤ M0)
    (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hepsStar : 0 ≤ epsStar)
    (hsourceLam0 : 0 < sourceLam0) (hsourceGap : P.lam1 < sourceLam0)
    (hfin : AnalyticProfileL2 M0 sourceLam0 (schwartzProfile f0))
    (hmoment : physicalMomentSum M0 sourceLam0
      (analyticMomentFamilyOfSchwartz f0) ≤ delta0) :
    regUniformConst d P q0 C_W C_f0 equilibriumLam0 epsStar
        (analyticMomentFamilyOfSchwartz f0) ≤
      analyticRegUniformConstUpper d P q0 C_W C_f0 equilibriumLam0 epsStar
        sourceLam0 delta0 := by
  have htop := topEnerConst_analyticMomentFamilyOfSchwartz_le P C_W C_f0 equilibriumLam0
    f0 hm hCW hsourceGap hfin hmoment
  have hmid := xmidNorm_analyticMomentFamilyOfSchwartz_le P f0 hm hq0 hsourceLam0 hfin
  have hq1 : 0 ≤ q0 + 1 := add_nonneg hq0 zero_le_one
  have hlow := xlowNorm_analyticMomentFamilyOfSchwartz_le P f0 hm hq1
    hsourceLam0 hfin
  have hmidC : 0 ≤ xmidNormAbsorbConst q0 sourceLam0 d :=
    xmidNormAbsorbConst_nonneg hq0 hsourceLam0.le
  have hlowC : 0 ≤ xlowNormAbsorbConst (q0 + 1) sourceLam0 :=
    xlowNormAbsorbConst_nonneg hq1 hsourceLam0.le
  unfold regUniformConst analyticRegUniformConstUpper
  apply max_le_max
  · exact mul_le_mul_of_nonneg_right htop hepsStar
  · apply max_le_max
    · exact hmid.trans (mul_le_mul_of_nonneg_left hmoment hmidC)
    · exact hlow.trans (mul_le_mul_of_nonneg_left hmoment hlowC)

/-- The same bound at the analytic constants stored in an `EquilibriumClass`. -/
theorem EquilibriumClass.regUniformConst_schwartz_le
    {W : (Fin d → ℤ) → ℂ} {C_W : ℝ} (P : LDParameters d) (q0 epsStar : ℝ)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)) {M0 : ℕ}
    {sourceLam0 delta0 : ℝ} (hm : Nat.floor P.m ≤ M0)
    (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hepsStar : 0 ≤ epsStar)
    (hsourceLam0 : 0 < sourceLam0) (hsourceGap : P.lam1 < sourceLam0)
    (hfin : AnalyticProfileL2 M0 sourceLam0 (schwartzProfile f0))
    (hmoment : physicalMomentSum M0 sourceLam0
      (analyticMomentFamilyOfSchwartz f0) ≤ delta0) :
    regUniformConst d P q0 C_W EC.C_f0 EC.lam0 epsStar
        (analyticMomentFamilyOfSchwartz f0) ≤
      analyticRegUniformConstUpper d P q0 C_W EC.C_f0 EC.lam0 epsStar
        sourceLam0 delta0 :=
  regUniformConst_analyticMomentFamilyOfSchwartz_le P q0 C_W EC.C_f0 EC.lam0 epsStar
    f0 hm hq0 hCW hepsStar hsourceLam0 hsourceGap hfin hmoment

end
end Limit
end LandauDamping
