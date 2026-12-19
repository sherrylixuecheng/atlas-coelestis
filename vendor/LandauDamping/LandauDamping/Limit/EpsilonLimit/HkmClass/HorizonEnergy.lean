import LandauDamping.Limit.CauchyRepair.EnergyLocal
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonLicense
import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonRhs

/-!
# Horizon energy differentiation with no second trace

The pair licenses are derived from separate envelopes. The derivative majorant uses their
difference envelope and a uniform flat RHS bound. The latter is an explicit remaining input
for the flat-bound assembler; no energy-identity assumption is hidden here.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal
noncomputable section

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
  {q0 T M C_W gamma : ℝ} {N : ℕ} {U U' : UnregProfileSolutionOn P W T}

/-- The horizon energy identity follows from separate envelopes and a flat RHS bound.
The dominated differentiation argument reads only open-horizon coefficients. -/
theorem unregOn_energy_hasDerivAt_of_envelopes
    (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U') (hf0 : U.f0 = U'.f0)
    {S S' B : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (hU : HasPolynomialEnvelopeOn U.a T (uniqSigma q0 d) S (Nat.floor P.m))
    (hU' : HasPolynomialEnvelopeOn U'.a T (uniqSigma q0 d) S' (Nat.floor P.m))
    (hflat : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ k eta, ‖unregDiffRhs W s (U.a s) (U'.a s) U.f0 alpha k eta‖ ≤ B)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    HasDerivAt
      (fun s => sobolevNormQ q0 (mixedCoeffUncurry ((U.a s - U'.a s) alpha)) ^ 2)
      (2 * (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) alpha))
        (sobolevMulCoeff q0 (unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha))).re) t := by
  have htcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  let L := unregDiffLicenseOn_of_envelopes CU CU' hU hU'
  have hD := hU.sub hU'
  let r : ℝ := min t (T - t)
  have hr : 0 < r := lt_min ht.1 (sub_pos.mpr ht.2)
  have hwin : ∀ s ∈ Set.Ioo (t - r) (t + r), s ∈ Set.Ioo (0 : ℝ) T := by
    intro s hs
    have hrt : r ≤ t := min_le_left _ _
    have hrT : r ≤ T - t := min_le_right _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hwincc : ∀ s ∈ Set.Ioo (t - r) (t + r), s ∈ Set.Icc (0 : ℝ) T :=
    fun s hs => ⟨(hwin s hs).1.le, (hwin s hs).2.le⟩
  have hF := unregOnDiffRhs_meas_fin CU CU' htcc halpha
    (L.hgradDiff t htcc alpha halpha) (L.hmomDiff t htcc alpha halpha)
    (L.hmomTail t htcc alpha halpha)
  have hderiv : ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun z => (U.a z - U'.a z) alpha k eta)
        (unregDiffRhs W s (U.a s) (U'.a s) U.f0 alpha k eta) s := by
    intro s hs k eta
    have hscc := hwincc s hs
    exact unregOn_diff_hasDerivAt U U' hf0 (hwin s hs) halpha k eta
      ((L.hgradU s hscc alpha halpha).summable_shearTerm k eta)
      ((L.hgradU' s hscc alpha halpha).summable_shearTerm k eta)
      ((L.hmomUU s hscc alpha halpha).summable_shearTerm k eta)
      ((L.hmomU'U s hscc alpha halpha).summable_shearTerm k eta)
      ((L.hmomU'U' s hscc alpha halpha).summable_shearTerm k eta)
  apply sq_sobolevNormQ_hasDerivAt_local q0 (fun s => (U.a s - U'.a s) alpha)
    (unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha)
    (fun s => unregDiffRhs W s (U.a s) (U'.a s) U.f0 alpha) hr rfl
    (fun s hs => UnregClassOn.diff_meas s (hwincc s hs) alpha halpha U U')
    hF.1 (CU.diff_fin0 CU' t htcc alpha halpha) hF.2 hderiv
    (unregEnergyDomFun d (S + S') B) (integrable_unregEnergyDomFun (S + S') B)
  intro s hs p
  have hflat' : ∀ k eta, mixedBracket k eta ^ (0 : ℝ) *
      ‖unregDiffRhs W s (U.a s) (U'.a s) U.f0 alpha k eta‖ ≤ B := by
    simpa only [Real.rpow_zero, one_mul] using hflat s (hwincc s hs) alpha halpha
  have hmain := abs_energyDeriv_le (q := q0) (p1 := uniqSigma q0 d) (p2 := 0)
    (fun z => (U.a z - U'.a z) alpha)
    (unregDiffRhs W s (U.a s) (U'.a s) U.f0 alpha) s (add_nonneg hS hS')
    (hD s (hwincc s hs) alpha halpha) hflat' p.1 p.2
  have he : 2 * q0 - uniqSigma q0 d - 0 = -(2 * (d : ℝ) + 3) := by
    unfold uniqSigma
    ring
  simpa only [he, unregEnergyDomFun] using hmain

end
end Limit
end LandauDamping
