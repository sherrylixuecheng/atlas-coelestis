import Coelestis.QuantumFieldTheory.WeinbergWittenMasslessOrbitParent
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# QF-22 · Local finiteness of the three-dimensional massless measure

The Cartesian spectral density is the reciprocal of twice the
spatial norm. Its singularity at the origin is locally integrable
in dimension three. Every nonempty open set has positive measure,
and the coordinate origin carries no atom.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- The massless spectral density in spatial coordinates, with any
nonnegative value at the Lebesgue-null origin giving the same measure. -/
noncomputable def weinbergWittenMasslessDensity (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * ‖k‖)⁻¹

/-- The three-dimensional massless spectral measure d³k/(2|k|). -/
noncomputable def weinbergWittenMasslessMeasure : Measure (EuclideanSpace ℝ (Fin 3)) :=
  volume.withDensity (fun k => ENNReal.ofReal (weinbergWittenMasslessDensity k))

private theorem masslessDensity_measurable : Measurable weinbergWittenMasslessDensity := by
  unfold weinbergWittenMasslessDensity
  fun_prop

private theorem masslessDensity_nonneg (k : V3) : 0 ≤ weinbergWittenMasslessDensity k := by
  unfold weinbergWittenMasslessDensity
  positivity

private theorem masslessDensity_locallyIntegrable :
    LocallyIntegrable weinbergWittenMasslessDensity (volume : Measure V3) := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_ ?_
    masslessDensity_measurable.aestronglyMeasurable
  · norm_num [finrank_euclideanSpace]
  · norm_num [finrank_euclideanSpace]
  · apply ae_of_all
    intro k
    have hn : 0 ≤ (‖k‖ : ℝ)⁻¹ := inv_nonneg.mpr (norm_nonneg k)
    rw [Real.norm_of_nonneg (masslessDensity_nonneg k), show -(1 : ℝ) = -1 from rfl,
      Real.rpow_neg_one, one_mul, weinbergWittenMasslessDensity, mul_inv]
    nlinarith

/-- The massless spectral density defines a locally finite and
s-finite measure with full support and no mass at the origin. -/
theorem weinberg_witten_massless_measure_regular :
    IsLocallyFiniteMeasure weinbergWittenMasslessMeasure ∧
    SFinite weinbergWittenMasslessMeasure ∧
    weinbergWittenMasslessMeasure.IsOpenPosMeasure ∧
    weinbergWittenMasslessMeasure ({0} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
  have hCompact : IsFiniteMeasureOnCompacts weinbergWittenMasslessMeasure := by
    constructor
    intro K hK
    have hInt := masslessDensity_locallyIntegrable.integrableOn_isCompact hK
    rw [weinbergWittenMasslessMeasure, withDensity_apply _ hK.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ masslessDensity_nonneg)]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasureOnCompacts weinbergWittenMasslessMeasure := hCompact
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · constructor
    intro U hU hNonempty hZero
    have hSupportZero := (withDensity_apply_eq_zero
      masslessDensity_measurable.ennreal_ofReal).mp hZero
    have hSet : {k : V3 | ENNReal.ofReal (weinbergWittenMasslessDensity k) ≠ 0} ∩ U =
        U \ {0} := by
      ext k
      have hPos : 0 < weinbergWittenMasslessDensity k ↔ k ≠ 0 := by
        rw [weinbergWittenMasslessDensity, inv_pos, mul_pos_iff_of_pos_left (by norm_num)]
        exact norm_pos_iff
      have hSupport : ENNReal.ofReal (weinbergWittenMasslessDensity k) ≠ 0 ↔ k ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, hPos]
      simp only [mem_inter_iff, mem_ofPred_eq, hSupport, mem_sdiff, mem_singleton_iff, and_comm]
    rw [hSet, measure_sdiff_null (measure_singleton (0 : V3))] at hSupportZero
    exact hU.measure_ne_zero volume hNonempty hSupportZero
  · exact (withDensity_absolutelyContinuous _ _) (measure_singleton (0 : V3))

end Coelestis.QuantumFieldTheory
