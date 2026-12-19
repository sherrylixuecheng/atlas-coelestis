import Mathlib
import Coelestis.QuantumFieldTheory.GellMannLowAdiabaticEstimate
import Coelestis.QuantumFieldTheory.GellMannLowIncomingComparison

/-!
# QF-31 · Gapped two-band comparison on the infinite incoming interval

The bands have constant separation. For supplied bounded physical and
inverse comparison evolutions, exponential decay of the first two
projection derivatives gives both the vanishing boundary term and the
integrable differentiated remainder. The commutator primitive is
obtained from the inverse gap. This applies to noncommuting moving
projections, with evolution existence and projection regularity assumed.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The inverse gap controls the improper comparison for this two-band path. -/
theorem gellMannLow_twoBand_incoming {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (U Y P dP ddP : ℝ → B) (a b ε C D : ℝ)
    (hGap : a < b) (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hU : ∀ t, ‖U t‖ ≤ 1) (hY : ∀ t, ‖Y t‖ ≤ 1)
    (hP : ∀ t, ‖P t‖ ≤ C)
    (hdP : ∀ t, HasDerivAt P (dP t) t)
    (hddP : ∀ t, HasDerivAt dP (ddP t) t)
    (hddCont : Continuous ddP)
    (hdBound : ∀ t ∈ Ici 0, ‖dP t‖ ≤ D * Real.exp (-t))
    (hddBound : ∀ t ∈ Ici 0, ‖ddP t‖ ≤ D * Real.exp (-t))
    (hStart : Y 0 * U 0 = 1)
    (hUderiv : ∀ t ∈ Ici 0, HasDerivAt U
      ((ε⁻¹ • (a • P t + b • (1 - P t))) * U t) t)
    (hYderiv : ∀ t ∈ Ici 0, HasDerivAt Y
      (-(Y t * (ε⁻¹ • (a • P t + b • (1 - P t)) + (dP t * P t - P t * dP t)))) t) :
    ∃ L : B, Tendsto (fun t => Y t * U t) atTop (𝓝 L) ∧
      ‖L - 1‖ ≤ ε * (‖Y 0 * ((b - a)⁻¹ • dP 0) * U 0‖ +
        ∫ t in Ioi (0 : ℝ), ‖Y t * ((b - a)⁻¹ • ddP t -
          (dP t * P t - P t * dP t) * ((b - a)⁻¹ • dP t)) * U t‖) := by
  let g : ℝ := (b - a)⁻¹
  let H t := a • P t + b • (1 - P t)
  let K t := dP t * P t - P t * dP t
  let X t := g • dP t
  let dX t := g • ddP t
  have hg : 0 ≤ g := inv_nonneg.mpr (sub_nonneg.mpr hGap.le)
  have hSand (t : ℝ) (A : B) : ‖Y t * A * U t‖ ≤ ‖A‖ := by
    calc
      _ ≤ ‖Y t * A‖ * ‖U t‖ := norm_mul_le _ _
      _ ≤ (‖Y t‖ * ‖A‖) * 1 :=
        mul_le_mul (norm_mul_le _ _) (hU t) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (hY t) (norm_nonneg A)
  have hK (t : ℝ) : ‖K t‖ ≤ 2 * C * ‖dP t‖ := by
    calc
      _ ≤ ‖dP t * P t‖ + ‖P t * dP t‖ := norm_sub_le _ _
      _ ≤ ‖dP t‖ * ‖P t‖ + ‖P t‖ * ‖dP t‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right (hP t) (norm_nonneg (dP t))]
  have hX (t : ℝ) : ‖X t‖ = g * ‖dP t‖ := by
    rw [show X t = g • dP t from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hg]
  have hdX (t : ℝ) : ‖dX t‖ = g * ‖ddP t‖ := by
    rw [show dX t = g • ddP t from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hg]
  have hInt : IntegrableOn (fun t => Y t * (dX t - K t * X t) * U t) (Ioi 0) := by
    have hEnv := (integrableOn_exp_neg_Ioi 0).const_mul (g * D + 2 * C * D * (g * D))
    have hYc : ContinuousOn Y (Ioi 0) := fun t ht =>
      (hYderiv t (mem_Ici.mpr (mem_Ioi.mp ht).le)).continuousAt.continuousWithinAt
    have hUc : ContinuousOn U (Ioi 0) := fun t ht =>
      (hUderiv t (mem_Ici.mpr (mem_Ioi.mp ht).le)).continuousAt.continuousWithinAt
    have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
    have hdPc : Continuous dP := continuous_iff_continuousAt.mpr fun t => (hddP t).continuousAt
    have hCont : ContinuousOn (fun t => Y t * (dX t - K t * X t) * U t) (Ioi 0) := by
      dsimp only [dX, K, X]
      exact (hYc.mul ((continuous_const.smul hddCont).continuousOn.sub
        (((hdPc.mul hPc).sub (hPc.mul hdPc)).mul (continuous_const.smul hdPc)).continuousOn)).mul hUc
    refine hEnv.mono' (hCont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : t ∈ Ici (0 : ℝ) := mem_Ici.mpr (mem_Ioi.mp ht).le
    have hDP : ‖dP t‖ ≤ D := (hdBound t ht0).trans
      (mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0)))
    have hXb : ‖X t‖ ≤ g * (D * Real.exp (-t)) := by
      rw [hX]
      exact mul_le_mul_of_nonneg_left (hdBound t ht0) hg
    have hKb : ‖K t‖ ≤ 2 * C * D :=
      (hK t).trans (mul_le_mul_of_nonneg_left hDP (by positivity))
    calc
      _ ≤ ‖dX t - K t * X t‖ := hSand _ _
      _ ≤ ‖dX t‖ + ‖K t‖ * ‖X t‖ :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_mul_le _ _) _)
      _ ≤ g * (D * Real.exp (-t)) + (2 * C * D) * (g * (D * Real.exp (-t))) := by
        rw [hdX]
        exact add_le_add (mul_le_mul_of_nonneg_left (hddBound t ht0) hg)
          (mul_le_mul hKb hXb (norm_nonneg _) (by positivity))
      _ = (g * D + 2 * C * D * (g * D)) * Real.exp (-t) := by ring
  have hEnd : Tendsto (fun t => Y t * X t * U t) atTop (𝓝 0) := by
    have hDecay : Tendsto (fun t : ℝ => g * (D * Real.exp (-t))) atTop (𝓝 0) := by
      have hExp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using (hExp.const_mul D).const_mul g
    refine squeeze_zero_norm' ?_ hDecay
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hSand t _).trans (by
      rw [hX]
      exact mul_le_mul_of_nonneg_left (hdBound t ht) hg)
  exact gellMannLow_incoming_comparison U Y H K X dX ε hε hUderiv hYderiv
    (fun t _ => (hddP t).const_smul g)
    (fun t _ => gellMannLow_twoBand_primitive (P t) (dP t) a b (sub_ne_zero.mpr hGap.ne'))
    hStart hInt hEnd

end Coelestis.QuantumFieldTheory
