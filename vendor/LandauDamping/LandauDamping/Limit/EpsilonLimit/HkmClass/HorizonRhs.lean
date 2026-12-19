import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOnData
import LandauDamping.Limit.EpsilonLimit.HkmClass.EnergyIdentity

/-!
# The horizon difference equation has finite energy

Port of the existing product-estimate consumer to retained moments on the closed horizon.
The three explicit shear summability hypotheses must still be derived in the license assembly.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal
noncomputable section

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
  {q0 T M C_W gamma : ℝ} {N : ℕ} {U U' : UnregProfileSolutionOn P W T}

/-- Right-hand-side measurability and finite weighted square require only the retained moment
and its lower moments. The hypotheses do not ask for coefficients outside that range. -/
theorem unregOnDiffRhs_meas_fin
    (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U')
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
  have hlower := fun j => mem_multiIndexLeDeg_sub_single halpha j
  have hdfin0 := CU.diff_fin0 CU' t ht
  have hdfin1 := CU.diff_fin1 CU' t ht
  have hmodeD := fun j => bareField_modeSums P CU.hq CU.hq0 CU.hCW CU.hgam W CU.hW
    (U.a t - U'.a t) (CU.diff_isVelocityMomentFamilyOn CU' t ht)
    (CU.diff_S3RegX CU' t ht) (CU.diff_integrable CU' t ht) hdfin0 t j
  have hmodeU' := fun j => bareField_modeSums P CU'.hq CU'.hq0 CU'.hCW CU'.hgam W CU'.hW
    (U'.a t) (U'.hvel t ht) (CU'.hS3 t ht) (CU'.hL2low t ht) (CU'.hfin0 t ht) t j
  have hgradfib := fun j k => aestronglyMeasurable_gradVCoeff_fibre U.f0 alpha j k
    (CU.hf0measFibre alpha k) (CU.hf0measFibre _ k)
  have hmomfib := fun j k => aestronglyMeasurable_dtMoment_fibre t (U.a t) alpha j k
    (U.measFibre t ht alpha halpha k) (U.measFibre t ht _ (hlower j) k)
  have htailfib := fun j k => aestronglyMeasurable_dtMoment_fibre t (U.a t - U'.a t)
    alpha j k (UnregClassOn.diff_measFibre t ht alpha halpha k U U')
      (UnregClassOn.diff_measFibre t ht _ (hlower j) k U U')
  have hgradfin := fun j => (sobolevNormQ_gradVCoeff_le q0 U.f0 alpha j
    (CU.hf0meas alpha) (CU.hf0meas _) (CU.hf0fin1 alpha halpha)
    (CU.hf0fin0 _ (hlower j))).1
  have hmomfin := fun j => (sobolevNormQ_dtMoment_le q0 t (U.a t) alpha j
    (U.hmeas t ht alpha halpha) (U.hmeas t ht _ (hlower j))
    (CU.hfin1 t ht alpha halpha) (CU.hfin0 t ht _ (hlower j))).1
  have htailfin := fun j => (sobolevNormQ_dtMoment_le q0 t (U.a t - U'.a t) alpha j
    (UnregClassOn.diff_meas t ht alpha halpha U U')
    (UnregClassOn.diff_meas t ht _ (hlower j) U U')
    (hdfin1 alpha halpha) (hdfin0 _ (hlower j))).1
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

end
end Limit
end LandauDamping
