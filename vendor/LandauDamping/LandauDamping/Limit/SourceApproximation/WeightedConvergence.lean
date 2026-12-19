import LandauDamping.Limit.Existence.Gevrey.WeightedAbstract
import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.Interp

/-!
# Weighted convergence from one uniform Gevrey radius

Interpolation between unweighted coefficient mass and a uniformly bounded positive-radius
Gevrey mass gives convergence at every fixed polynomial order.  The argument spends radius, not
an additional moment index.
-/

namespace LandauDamping.Limit

open CylinderFourier MeasureTheory Filter
open scoped ENNReal Topology

variable {d n : ℕ}

/-- A fixed polynomial weight is bounded by the half-radius Gevrey weight. -/
theorem sobolevWeight_le_polyGevAbsorbConst_mul_halfRadius {q mu s : ℝ}
    (hq : 0 ≤ q) (hmu : 0 < mu) (hs : 0 < s) (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin n)) :
    sobolevWeight q k eta ≤
      polyGevAbsorbConst q (mu / 2) s * sobolevGevreyWeight 0 (mu / 2) s k eta := by
  have hx : 0 ≤ mixedBracket k eta := mixedBracket_nonneg k eta
  have hhalf : 0 < mu / 2 := by linarith
  have hsharp := Analysis.rpow_mul_exp_neg_rpow_le
    (p := q) (lam := mu / 2) (s := s) (u := mixedBracket k eta) hq hhalf hs hx
  have hepos : 0 < Real.exp (mu / 2 * mixedBracket k eta ^ s) := Real.exp_pos _
  have hexpcancel : Real.exp (-(mu / 2 * mixedBracket k eta ^ s)) *
      Real.exp (mu / 2 * mixedBracket k eta ^ s) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [sobolevWeight_apply, sobolevGevreyWeight, Real.rpow_zero, one_mul]
  calc
    mixedBracket k eta ^ q =
        (mixedBracket k eta ^ q * Real.exp (-(mu / 2 * mixedBracket k eta ^ s))) *
          Real.exp (mu / 2 * mixedBracket k eta ^ s) := by
            rw [mul_assoc, hexpcancel, mul_one]
    _ ≤ polyGevAbsorbConst q (mu / 2) s *
          Real.exp (mu / 2 * mixedBracket k eta ^ s) :=
      mul_le_mul_of_nonneg_right hsharp hepos.le

/-- Quantitative interpolation bound.  Both dominating masses are explicitly finite before
`toReal` is used. -/
theorem weightedCoeffSq_sobolev_le_geometricMean {q mu s : ℝ}
    (hq : 0 ≤ q) (hmu : 0 < mu) (hs : 0 < s)
    {a : CoeffIndex d n → ℂ} (ha : AEStronglyMeasurable a (coeffMeasure d n))
    (hfin0 : weightedCoeffSq (sobolevWeight 0) a ≠ ⊤)
    (hfinG : weightedCoeffSq (sobolevGevreyWeight 0 mu s) a ≠ ⊤) :
    (weightedCoeffSq (sobolevWeight q) a).toReal ≤
      polyGevAbsorbConst q (mu / 2) s ^ 2 *
        ((weightedCoeffSq (sobolevWeight 0) a).toReal ^ (1 / 2 : ℝ) *
          (weightedCoeffSq (sobolevGevreyWeight 0 mu s) a).toReal ^ (1 / 2 : ℝ)) := by
  let Wmid : MixedWeight d n := sobolevGevreyWeight 0 (mu / 2) s
  have hmul : ∀ k eta, Wmid k eta =
      sobolevWeight 0 k eta ^ (1 - (1 / 2 : ℝ)) *
        sobolevGevreyWeight 0 mu s k eta ^ (1 / 2 : ℝ) := by
    intro k eta
    have hx : 0 < mixedBracket k eta := mixedBracket_pos k eta
    dsimp [Wmid]
    rw [Real.rpow_zero, one_mul, Real.one_rpow]
    simp only [one_mul]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hinterp : weightedCoeffSq Wmid a ≤
      weightedCoeffSq (sobolevWeight 0) a ^ (1 / 2 : ℝ) *
        weightedCoeffSq (sobolevGevreyWeight 0 mu s) a ^ (1 / 2 : ℝ) := by
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    simpa only [hhalf] using
      weightedCoeffSq_interp_of_mul (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (measurable_sobolevWeight 0) (measurable_sobolevGevreyWeight 0 mu s)
      (fun k eta => (sobolevWeight_pos 0 k eta).le)
      (fun k eta => (sobolevGevreyWeight_pos 0 mu s k eta).le) hmul ha
  let K := polyGevAbsorbConst q (mu / 2) s
  have hK : 0 ≤ K := polyGevAbsorbConst_nonneg hq (by linarith) hs.le
  have hmain : weightedCoeffSq (sobolevWeight q) a ≤ ENNReal.ofReal K ^ 2 *
      (weightedCoeffSq (sobolevWeight 0) a ^ (1 / 2 : ℝ) *
        weightedCoeffSq (sobolevGevreyWeight 0 mu s) a ^ (1 / 2 : ℝ)) := by
    refine (weightedCoeffSq_le_of_le_mul hK
      (sobolevWeight_le_polyGevAbsorbConst_mul_halfRadius hq hmu hs) a).trans ?_
    gcongr
  have hright : ENNReal.ofReal K ^ 2 *
      (weightedCoeffSq (sobolevWeight 0) a ^ (1 / 2 : ℝ) *
        weightedCoeffSq (sobolevGevreyWeight 0 mu s) a ^ (1 / 2 : ℝ)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top ?_ ?_)
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin0
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfinG
  refine (ENNReal.toReal_mono hright hmain).trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hK]
  rfl

/-- Unweighted convergence plus a uniform positive-radius Gevrey bound implies convergence in
every fixed polynomially weighted coefficient square. -/
theorem tendsto_weightedCoeffSq_sobolev_of_uniform_gevrey
    {E : Type*} {l : Filter E} {a : E → CoeffIndex d n → ℂ}
    {q mu s B : ℝ} (hq : 0 ≤ q) (hmu : 0 < mu) (hs : 0 < s)
    (hmeas : ∀ i, AEStronglyMeasurable (a i) (coeffMeasure d n))
    (hfin0 : ∀ i, weightedCoeffSq (sobolevWeight 0) (a i) ≠ ⊤)
    (hfinG : ∀ i, weightedCoeffSq (sobolevGevreyWeight 0 mu s) (a i) ≠ ⊤)
    (hzero : Tendsto (fun i => (weightedCoeffSq (sobolevWeight 0) (a i)).toReal) l (nhds 0))
    (hbound : ∀ᶠ i in l, (weightedCoeffSq (sobolevGevreyWeight 0 mu s) (a i)).toReal ≤ B) :
    Tendsto (fun i => (weightedCoeffSq (sobolevWeight q) (a i)).toReal) l (nhds 0) := by
  have hsqrt : Tendsto (fun i =>
      polyGevAbsorbConst q (mu / 2) s ^ 2 *
        ((weightedCoeffSq (sobolevWeight 0) (a i)).toReal ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)))
      l (nhds 0) := by
    convert ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ)
      (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).tendsto.comp
      hzero).const_mul (polyGevAbsorbConst q (mu / 2) s ^ 2 * B ^ (1 / 2 : ℝ)) using 1 <;>
      simp [mul_assoc, mul_left_comm, mul_comm]
  apply squeeze_zero' (Filter.Eventually.of_forall fun i => ENNReal.toReal_nonneg) ?_ hsqrt
  filter_upwards [hbound] with i hi
  refine (weightedCoeffSq_sobolev_le_geometricMean hq hmu hs (hmeas i) (hfin0 i) (hfinG i)).trans ?_
  gcongr

end LandauDamping.Limit
