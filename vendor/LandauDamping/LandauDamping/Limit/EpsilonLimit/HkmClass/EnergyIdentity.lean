import LandauDamping.Limit.EpsilonLimit.HkmClass.EnergyDom

/-!
# R9: the energy identity at a pair of finite-order class members

The difference equation is differentiated under the frequency integral on the open horizon.
The integrable majorant comes from `EnergyDom`; the right-hand side's weighted square is finite
by the already established sheared product estimate. No Gevrey assumption is used.
-/

namespace LandauDamping
namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
  {q0 T M C_W gamma : ℝ} {N : ℕ} {U U' : UnregProfileSolution P W}

/-- Measurability and finite weighted square of the difference equation's right-hand side.
This exposes the three product estimates already used inside `unreg_lin_pairing_le`.
Regime: one retained moment and one time of `[0,T]`. -/
theorem unregDiffRhs_meas_fin
    (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U')
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (hgrad : ShearSummable t (bareFieldCoeff W ((U.a t - U'.a t) 0) t)
      (gradVCoeff U.f0 alpha))
    (hmom : ShearSummable t (bareFieldCoeff W ((U.a t - U'.a t) 0) t)
      (dtMoment t (U.a t) alpha))
    (htail : ShearSummable t (bareFieldCoeff W (U'.a t 0) t)
      (dtMoment t (U.a t - U'.a t) alpha)) :
    AEStronglyMeasurable
      (mixedCoeffUncurry (unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha))
      (coeffMeasure d d) ∧
    weightedCoeffSq (sobolevWeight q0)
      (mixedCoeffUncurry (unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha)) ≠ ⊤ := by
  have hdmeas := fun beta => diff_meas t beta U U'
  have hdfib := fun beta k => diff_measFibre t beta k U U'
  have hdfin0 := diff_fin0 CU CU' t
  have hdfin1 := diff_fin1 CU CU' t
  have hmodeD := fun j => bareField_modeSums P CU.hq CU.hq0 CU.hCW CU.hgam W CU.hW
    (U.a t - U'.a t) (diff_isVelocityMomentFamilyOn CU CU' t) (diff_S3RegX CU CU' t)
    (diff_integrable CU CU' t) hdfin0 t j
  have hmodeU' := fun j => bareField_modeSums P CU'.hq CU'.hq0 CU'.hCW CU'.hgam W CU'.hW
    (U'.a t) (isVelocityMomentFamilyOn_of_full _ (U'.hvel t)) (CU'.hS3 t)
    (CU'.hL2low t) (CU'.hfin0 t) t j
  have hgradfib := fun j k => aestronglyMeasurable_gradVCoeff_fibre U.f0 alpha j k
    (CU.hf0measFibre alpha k) (CU.hf0measFibre _ k)
  have hmomfib := fun j k => aestronglyMeasurable_dtMoment_fibre t (U.a t) alpha j k
    (U.measFibre t alpha k) (U.measFibre t _ k)
  have htailfib := fun j k => aestronglyMeasurable_dtMoment_fibre t (U.a t - U'.a t)
    alpha j k (hdfib alpha k) (hdfib _ k)
  have hgradfin := fun j => (sobolevNormQ_gradVCoeff_le q0 U.f0 alpha j
    (CU.hf0meas alpha) (CU.hf0meas _) (CU.hf0fin1 alpha halpha)
    (CU.hf0fin0 _ (mem_multiIndexLeDeg_sub_single halpha j))).1
  have hmomfin := fun j => (sobolevNormQ_dtMoment_le q0 t (U.a t) alpha j
    (U.hmeas t alpha) (U.hmeas t _) (CU.hfin1 t alpha halpha)
    (CU.hfin0 t _ (mem_multiIndexLeDeg_sub_single halpha j))).1
  have htailfin := fun j => (sobolevNormQ_dtMoment_le q0 t (U.a t - U'.a t) alpha j
    (hdmeas alpha) (hdmeas _) (hdfin1 alpha halpha)
    (hdfin0 _ (mem_multiIndexLeDeg_sub_single halpha j))).1
  have hmA := aestronglyMeasurable_shearDot_coeffMeasure t _ _ hgradfib hgrad
  have hmB := aestronglyMeasurable_shearDot_coeffMeasure t _ _ hmomfib hmom
  have hmC := aestronglyMeasurable_shearDot_coeffMeasure t _ _ htailfib htail
  have hfA := weightedCoeffSq_shearDot_vector_ne_top P CU.hq0 ht.1 _ _
    (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1) hgradfib hgradfin hgrad
  have hfB := weightedCoeffSq_shearDot_vector_ne_top P CU.hq0 ht.1 _ _
    (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1) hmomfib hmomfin hmom
  have hfC := weightedCoeffSq_shearDot_vector_ne_top P CU.hq0 ht.1 _ _
    (fun j => (hmodeU' j).1) (fun j => (hmodeU' j).2.2.1) htailfib htailfin htail
  constructor
  · exact (hmA.neg.sub hmB).sub hmC
  · apply weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q0) (hmA.neg.sub hmB) hmC
    · apply weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q0) hmA.neg hmB
      · simpa only [mixedCoeffUncurry_neg, weightedCoeffSq_neg] using hfA
      · exact hfB
    · exact hfC

/-- The `GATE-H1` energy identity is a consequence of two class memberships and a common
equilibrium. It holds on `(0,T)` at the reduced moment range `n + q ≤ ⌊P.m⌋`.
No pair-level analytic license or dominating function remains as a hypothesis. -/
theorem unreg_energy_hasDerivAt_of_classes
    (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U')
    (hf0 : U.f0 = U'.f0) {n q : ℕ} (hq : d < 2 * q)
    (hbudget : n + q ≤ Nat.floor P.m) (hn : (d : ℝ) / 2 < (n : ℝ))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d n) :
    HasDerivAt
      (fun s => sobolevNormQ q0 (mixedCoeffUncurry ((U.a s - U'.a s) alpha)) ^ 2)
      (2 * (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) alpha))
        (sobolevMulCoeff q0 (unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha))).re) t := by
  have hT0 : 0 ≤ T := le_trans ht.1.le ht.2.le
  have htcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have hdeg : (∑ i, alpha i) ≤ n := mem_multiIndexLeDeg.mp halpha
  have habudget : (∑ i, alpha i) + q ≤ Nat.floor P.m := by omega
  have haP : alpha ∈ multiIndexLeDeg d (Nat.floor P.m) :=
    mem_multiIndexLeDeg.mpr (by omega)
  have haR : alpha ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m) := by
    simpa only [floor_momentOrderParameters_m] using halpha
  let L := unregDiffLicense_of_classes CU CU' hq hbudget hn
  obtain ⟨G, hG, hdom⟩ := exists_integrable_bound_unreg_energyDeriv CU CU' hq hT0
  let r : ℝ := min t (T - t)
  have hr : 0 < r := lt_min ht.1 (sub_pos.mpr ht.2)
  have hwin : ∀ s ∈ Set.Ioo (t - r) (t + r), s ∈ Set.Icc (0 : ℝ) T := by
    intro s hs
    have hrt : r ≤ t := min_le_left _ _
    have hrT : r ≤ T - t := min_le_right _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hF := unregDiffRhs_meas_fin CU CU' htcc haP
    (L.hgradDiff t htcc alpha haR) (L.hmomDiff t htcc alpha haR)
    (L.hmomTail t htcc alpha haR)
  have hderiv : ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun z => (U.a z - U'.a z) alpha k eta)
        (unregDiffRhs W s (U.a s) (U'.a s) U.f0 alpha k eta) s := by
    intro s hs k eta
    have hscc := hwin s hs
    exact unreg_diff_hasDerivAt U U' hf0 hscc.1 alpha k eta
      ((L.hgradU s hscc alpha haR).summable_shearTerm k eta)
      ((L.hgradU' s hscc alpha haR).summable_shearTerm k eta)
      ((L.hmomUU s hscc alpha haR).summable_shearTerm k eta)
      ((L.hmomU'U s hscc alpha haR).summable_shearTerm k eta)
      ((L.hmomU'U' s hscc alpha haR).summable_shearTerm k eta)
  exact sq_sobolevNormQ_hasDerivAt q0 (fun s => (U.a s - U'.a s) alpha)
    (unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha)
    (fun s => unregDiffRhs W s (U.a s) (U'.a s) U.f0 alpha) hr rfl
    (fun s => diff_meas s alpha U U') hF.1 (diff_fin0 CU CU' t alpha haP) hF.2
    hderiv G hG (fun s hs p => hdom s (hwin s hs) alpha habudget p)

end
end Limit
end LandauDamping
