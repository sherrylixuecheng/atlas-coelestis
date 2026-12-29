import Coelestis.ContinuumMechanics.CauchyTetrahedralTraction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# FL-67 · The local traction couple from angular balance on a shrinking cube

Coordinates are centred at the test point. The six reference faces are specified by
continuous parametrizations with normalized area and centroids at the signed coordinate
unit vectors. Surface area scales as ε² and the lever arm contributes ε. We assume
angular balance with an order-four body and inertia moment about the centre, plus
action and reaction at the point. In the limit the normalized moments become the
moments of the face centroids. The opposed pairs then give twice the Cauchy couple.
The face geometry and the angular balance are inputs.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Matrix Topology

namespace Coelestis.ContinuumMechanics

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K]

/-- The moment on a shrinking face, divided by its area and the scale of the
lever arm, tends to the centroid crossed with the local traction. -/
theorem cauchy_shrinking_face_moment (μ : Measure K) [IsProbabilityMeasure μ]
    (x : Fin 3 → ℝ) (q : K → (Fin 3 → ℝ)) (hq : Continuous q)
    (T : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hT : Continuous T) :
    Tendsto (fun ε : ℝ => ∫ y, q y ⨯₃ T (x + ε • q y) ∂μ)
      (𝓝[>] 0) (𝓝 ((∫ y, q y ∂μ) ⨯₃ T x)) := by
  let F (ε : ℝ) (y : K) := q y ⨯₃ T (x + ε • q y)
  have hArg : Continuous (fun p : ℝ × K => T (x + p.1 • q p.2)) :=
    hT.comp (continuous_const.add (continuous_fst.smul (hq.comp continuous_snd)))
  have hContinuous : Continuous (Function.uncurry F) := by
    have hq' := hq.comp (continuous_snd : Continuous (Prod.snd : ℝ × K → K))
    change Continuous (fun p : ℝ × K => q p.2 ⨯₃ T (x + p.1 • q p.2))
    simp only [cross_apply]
    fun_prop
  have hIntegral := continuous_parametric_integral_of_continuous (μ := μ) hContinuous isCompact_univ
  simp only [setIntegral_univ] at hIntegral
  have hLimit : Tendsto (fun ε => ∫ y, F ε y ∂μ) (𝓝[>] 0) (𝓝 (∫ y, F 0 y ∂μ)) :=
    hIntegral.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hCenter : (∫ y, F 0 y ∂μ) = (∫ y, q y ∂μ) ⨯₃ T x := by
    let L := ((crossProduct (R := ℝ)).flip (T x)).toContinuousLinearMap
    have hqInt : Integrable q μ :=
      hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa [L, F] using L.integral_comp_comm hqInt
  rw [hCenter] at hLimit
  exact hLimit

/-- Angular balance on homothetic centred cubes with the stated centroid and
body/inertia bounds gives the vanishing local couple of the tetrahedral stress theorem. -/
theorem cauchy_local_couple_from_shrinking_cube (μ : Measure K) [IsProbabilityMeasure μ]
    (x : Fin 3 → ℝ) (qPos qNeg : Fin 3 → K → (Fin 3 → ℝ))
    (hqPos : ∀ i, Continuous (qPos i)) (hqNeg : ∀ i, Continuous (qNeg i))
    (hPos : ∀ i, (∫ y, qPos i y ∂μ) = cauchyAxis i)
    (hNeg : ∀ i, (∫ y, qNeg i y ∂μ) = -cauchyAxis i)
    (traction : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hCont : ∀ n, Continuous (traction n))
    (hOpp : ∀ i, traction (-cauchyAxis i) x = -traction (cauchyAxis i) x)
    (bodyMoment : ℝ → (Fin 3 → ℝ)) (M : ℝ)
    (hBody : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖bodyMoment ε‖ ≤ M * ε ^ 4)
    (hBalance : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (4 * ε ^ 3) • (∑ i, (
        (∫ y, qPos i y ⨯₃ traction (cauchyAxis i) (x + ε • qPos i y) ∂μ) +
        (∫ y, qNeg i y ⨯₃ traction (-cauchyAxis i) (x + ε • qNeg i y) ∂μ))) +
        bodyMoment ε = 0) :
    cauchyTractionCouple (fun n => traction n x) = 0 := by
  let S (ε : ℝ) : Fin 3 → ℝ := ∑ i, (
    (∫ y, qPos i y ⨯₃ traction (cauchyAxis i) (x + ε • qPos i y) ∂μ) +
    (∫ y, qNeg i y ⨯₃ traction (-cauchyAxis i) (x + ε • qNeg i y) ∂μ))
  let couple := cauchyTractionCouple (fun n => traction n x)
  have hLimit : Tendsto S (𝓝[>] 0)
      (𝓝 (∑ i, (cauchyAxis i ⨯₃ traction (cauchyAxis i) x +
        (-cauchyAxis i) ⨯₃ traction (-cauchyAxis i) x))) := by
    apply tendsto_finsetSum
    intro i _
    have hp := cauchy_shrinking_face_moment μ x (qPos i) (hqPos i)
      (traction (cauchyAxis i)) (hCont _)
    have hn := cauchy_shrinking_face_moment μ x (qNeg i) (hqNeg i)
      (traction (-cauchyAxis i)) (hCont _)
    rw [hPos] at hp
    rw [hNeg] at hn
    exact hp.add hn
  have hPairs : (∑ i, (cauchyAxis i ⨯₃ traction (cauchyAxis i) x +
        (-cauchyAxis i) ⨯₃ traction (-cauchyAxis i) x)) = (2 : ℝ) • couple := by
    simp_rw [hOpp]
    funext j
    fin_cases j <;>
      norm_num [couple, cauchyTractionCouple, cauchyAxis, Fin.sum_univ_three, cross_apply,
        Pi.single_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  rw [hPairs] at hLimit
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖S ε‖ ≤ (M / 4) * ε := by
    filter_upwards [self_mem_nhdsWithin, hBody, hBalance] with ε (hε : 0 < ε) hb hbal
    have hScale : 0 < 4 * ε ^ 3 := by positivity
    have hEq : (4 * ε ^ 3) • S ε = -bodyMoment ε := eq_neg_of_add_eq_zero_left hbal
    apply (mul_le_mul_iff_right₀ hScale).mp
    calc
      (4 * ε ^ 3) * ‖S ε‖ = ‖(4 * ε ^ 3) • S ε‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hScale]
      _ = ‖bodyMoment ε‖ := by rw [hEq, norm_neg]
      _ ≤ (4 * ε ^ 3) * ((M / 4) * ε) := hb.trans_eq (by ring)
  have hLinear : Tendsto (fun ε : ℝ => (M / 4) * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul
      (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun ε : ℝ => (M / 4) * ε) (𝓝[>] 0) (𝓝 ((M / 4) * 0)))
  have hZero := tendsto_nhds_unique hLimit (squeeze_zero_norm' hSmall hLinear)
  exact (smul_eq_zero.mp hZero).resolve_left (by norm_num)

end Coelestis.ContinuumMechanics
