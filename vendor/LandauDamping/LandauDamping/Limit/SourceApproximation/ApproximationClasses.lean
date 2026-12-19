import LandauDamping.Limit.SourceApproximation.ApproximationCarrier
import LandauDamping.Limit.EquilibriumBridge.SchwartzGevrey
import LandauDamping.Limit.DatumRadius
import LandauDamping.Limit.Existence.Barrier.ConjSymmetry
import LandauDamping.Physical.CompetitorConj

/-! # Class bundles for the Gaussian source approximation -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff

noncomputable section

variable {d m : ℕ} {lam s : ℝ}

/-- The zeroth member of the approximation carrier is Hermitian when the physical source is real. -/
theorem sourceApproxCarrier_conjRefl
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (D : IndepMV.SourceDatum m lam s u a) (eps : ℝ) :
    conjRefl (sourceApproxCarrier eps u 0) = sourceApproxCarrier eps u 0 := by
  let ucut := sourceApproxPhysicalCutoff eps u
  have hreal : ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
      (starRingEnd ℂ) (ucut x v) = ucut x v := by
    intro x v
    simp only [ucut, sourceApproxPhysicalCutoff, IndepMV.sourceGaussianCutoff, map_mul,
      Complex.conj_ofReal]
    congr 1
    exact D.real (fun i => x i) v
  have hphys : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      physCompetitorFamily ucut 0 (-k) (-eta) =
        (starRingEnd ℂ) (physCompetitorFamily ucut 0 k eta) := by
    intro k eta
    rw [physCompetitorFamily_zero]
    change ((PeriodicSynthesis.fourierModeNormalization d : ℝ) : ℂ) *
        physCoeff ucut (-k) (-eta) = (starRingEnd ℂ)
          (((PeriodicSynthesis.fourierModeNormalization d : ℝ) : ℂ) * physCoeff ucut k eta)
    rw [physCoeff_conj_of_real hreal, map_mul, Complex.conj_ofReal]
  have hbase : conjRefl (sourceApproxCutoffFamily eps u 0) =
      sourceApproxCutoffFamily eps u 0 := by
    rw [conjRefl_eq_iff]
    intro k eta
    change (Pieps eps (-k) : ℂ) * physCompetitorFamily ucut 0 (-k) (-eta) =
      (starRingEnd ℂ) ((Pieps eps k : ℂ) * physCompetitorFamily ucut 0 k eta)
    rw [Pieps_neg, hphys, map_mul, Complex.conj_ofReal]
  rw [sourceApproxCarrier, sepsMoment_zero, ← Seps_conjRefl, hbase]

private theorem envBound_sourceApproxCarrier_public
    {eps : ℝ} {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {Sin : ℕ → ℝ}
    (h : ∀ alpha : Fin d → ℕ, EnvBound ((d : ℝ) + 2) (Sin (∑ i, alpha i))
      (sourceApproxCarrier eps u alpha)) :
    ∀ alpha : Fin d → ℕ, EnvBound ((d : ℝ) + 1) (Sin (∑ i, alpha i))
      (sourceApproxCarrier eps u alpha) := by
  intro alpha k eta
  have hj : (1 : ℝ) ≤ mixedBracket k eta := one_le_mixedBracket k eta
  have hp : mixedBracket k eta ^ ((d : ℝ) + 1) ≤
      mixedBracket k eta ^ ((d : ℝ) + 2) :=
    Real.rpow_le_rpow_of_exponent_le hj (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (h alpha k eta)

/-- The actual approximation carrier, together with a Schwartz equilibrium, supplies the datum
class bundles at the public order `d + 1`. Its quantitative `mixedL2Norm` budget is an independent
input and is merely carried through the result. -/
theorem exists_sourceApproxCarrier_classes
    (P : LDParameters d) (hsstar : P.sstar < 1)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ} {lam0 : ℝ}
    (hm : Nat.floor P.m ≤ M0) (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (D : IndepMV.SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s)
    {eps lam' Nin : ℝ} (heps : 0 < eps) (hlo : LandauDamping.lam P 0 ≤ lam')
    (hhi : lam' < P.lam1)
    (hNin : mixedL2Norm (sourceApproxCarrier eps u 0) ≤ Nin) :
    ∃ Sf0 Sin : ℕ → ℝ, ∃ Gf0 Gin : ℝ,
      MomentData d ((d : ℝ) + 1) Sf0 Sin
          (analyticMomentFamilyOfSchwartz f0) (sourceApproxCarrier eps u) ∧
      GevData d P Gf0 Gin
          (analyticMomentFamilyOfSchwartz f0) (sourceApproxCarrier eps u) ∧
      InitialClassAt P lam' (sourceApproxCarrier eps u) ∧
      conjRefl (sourceApproxCarrier eps u 0) = sourceApproxCarrier eps u 0 ∧
      mixedL2Norm (sourceApproxCarrier eps u 0) ≤ Nin := by
  obtain ⟨hvel, hsm, ⟨Sin, hSinmono, henv⟩, ⟨Gin, hgev⟩⟩ :=
    sourceApproxCarrier_qualitative P D hlam hs heps
  have henvPublic := envBound_sourceApproxCarrier_public henv
  obtain ⟨Sf0, Gf0, MD, GD⟩ :=
    exists_momentData_gevData_of_schwartz_equilibrium P hsstar f0 hm hlam0 hfin
      hvel hsm henvPublic hSinmono hgev
  exact ⟨Sf0, Sin, Gf0, Gin, MD, GD,
    initialClass_of_momentGev hlo hhi MD GD, sourceApproxCarrier_conjRefl D eps, hNin⟩

end
end LandauDamping.Limit
