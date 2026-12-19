import Coelestis.QuantumFieldTheory.GellMannLowAdiabaticEstimate
import Coelestis.QuantumFieldTheory.GellMannLowIncomingComparison

/-!
# QF-31 · Gapped two-band comparison with variable band energies

The positive separation of the bands can vary in time. The inverse gap
appears in the primitive and its derivative gives one additional term
in the improper integral. Exponential decay of the projection
derivatives and a bounded gap derivative control that term.
The two evolutions are supplied as bounded differentiable paths.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- A uniform lower gap and a bounded derivative of the gap suffice for
the incoming two-band comparison with a changing upper band energy. -/
theorem gellMannLow_variableGap_incoming {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (U Y P dP ddP : ℝ → B) (a g dg : ℝ → ℝ) (δ ε C D M : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hGap : ∀ t, δ ≤ g t) (hGapDiff : ∀ t, HasDerivAt g (dg t) t)
    (hGapCont : Continuous dg) (hGapBound : ∀ t, |dg t| ≤ M)
    (hU : ∀ t, ‖U t‖ ≤ 1) (hY : ∀ t, ‖Y t‖ ≤ 1)
    (hP : ∀ t, ‖P t‖ ≤ C)
    (hdP : ∀ t, HasDerivAt P (dP t) t)
    (hddP : ∀ t, HasDerivAt dP (ddP t) t) (hddCont : Continuous ddP)
    (hdBound : ∀ t ∈ Ici 0, ‖dP t‖ ≤ D * Real.exp (-t))
    (hddBound : ∀ t ∈ Ici 0, ‖ddP t‖ ≤ D * Real.exp (-t))
    (hStart : Y 0 * U 0 = 1) :
    let H t := a t • P t + (a t + g t) • (1 - P t)
    let K t := dP t * P t - P t * dP t
    let X t := (g t)⁻¹ • dP t
    let dX t := (-(dg t) / (g t)^2) • dP t + (g t)⁻¹ • ddP t
    (∀ t ∈ Ici 0, HasDerivAt U ((ε⁻¹ • H t) * U t) t) →
    (∀ t ∈ Ici 0, HasDerivAt Y (-(Y t * (ε⁻¹ • H t + K t))) t) →
    ∃ L : B, Tendsto (fun t => Y t * U t) atTop (𝓝 L) ∧
      ‖L - 1‖ ≤ ε * (‖Y 0 * X 0 * U 0‖ +
        ∫ t in Ioi (0 : ℝ), ‖Y t * (dX t - K t * X t) * U t‖) := by
  intro H K X dX hUd hYd
  have hg (t : ℝ) : 0 < g t := hδ.trans_le (hGap t)
  have hInv (t : ℝ) : (g t)⁻¹ ≤ δ⁻¹ := (inv_le_inv₀ (hg t) hδ).2 (hGap t)
  have hDiff (t : ℝ) : HasDerivAt X (dX t) t := by
    have hd := ((hGapDiff t).inv (hg t).ne').fun_smul (hddP t)
    dsimp only [X, dX]
    exact hd.congr_deriv (add_comm _ _)
  have hSand (t : ℝ) (A : B) : ‖Y t * A * U t‖ ≤ ‖A‖ := by
    calc
      _ ≤ ‖Y t * A‖ * ‖U t‖ := norm_mul_le _ _
      _ ≤ (‖Y t‖ * ‖A‖) * 1 :=
        mul_le_mul (norm_mul_le _ _) (hU t) (norm_nonneg _) (by positivity)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (hY t) (norm_nonneg A)
  have hXB (t : ℝ) (ht : t ∈ Ici 0) : ‖X t‖ ≤ δ⁻¹ * (D * Real.exp (-t)) := by
    dsimp [X]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hg t).le)]
    exact mul_le_mul (hInv t) (hdBound t ht) (norm_nonneg _) (by positivity)
  have hKB (t : ℝ) (ht : t ∈ Ici 0) : ‖K t‖ ≤ 2 * C * D := by
    have hd : ‖dP t‖ ≤ D := (hdBound t ht).trans
      (mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
    calc
      _ ≤ ‖dP t * P t‖ + ‖P t * dP t‖ := norm_sub_le _ _
      _ ≤ ‖dP t‖ * ‖P t‖ + ‖P t‖ * ‖dP t‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ _ := by nlinarith only [mul_le_mul hd (hP t) (norm_nonneg (P t)) hD]
  have hdXB (t : ℝ) (ht : t ∈ Ici 0) :
      ‖dX t‖ ≤ (M / δ^2 + δ⁻¹) * (D * Real.exp (-t)) := by
    have hsquare : δ ^ 2 ≤ g t ^ 2 := by
      exact pow_le_pow_left₀ hδ.le (hGap t) _
    have hRatio : |-(dg t) / (g t)^2| ≤ M / δ^2 := by
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (g t))]
      exact (div_le_div_of_nonneg_right (hGapBound t) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hM (by positivity) hsquare)
    dsimp [dX]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (hg t).le), add_mul]
    exact add_le_add
      (mul_le_mul hRatio (hdBound t ht) (norm_nonneg _) (by positivity))
      (mul_le_mul (hInv t) (hddBound t ht) (norm_nonneg _) (by positivity))
  have hInt : IntegrableOn (fun t => Y t * (dX t - K t * X t) * U t) (Ioi 0) := by
    have hYc : ContinuousOn Y (Ioi 0) := fun t ht =>
      (hYd t (mem_Ici.mpr (mem_Ioi.mp ht).le)).continuousAt.continuousWithinAt
    have hUc : ContinuousOn U (Ioi 0) := fun t ht =>
      (hUd t (mem_Ici.mpr (mem_Ioi.mp ht).le)).continuousAt.continuousWithinAt
    have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
    have hdPc : Continuous dP := continuous_iff_continuousAt.mpr fun t => (hddP t).continuousAt
    have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hGapDiff t).continuousAt
    have hKc : Continuous K := (hdPc.mul hPc).sub (hPc.mul hdPc)
    have hXc : Continuous X := (hgc.inv₀ fun t => (hg t).ne').smul hdPc
    have hdXc : Continuous dX :=
      ((hGapCont.neg.div (hgc.pow 2) (fun t => pow_ne_zero _ (hg t).ne')).smul hdPc).add
        ((hgc.inv₀ fun t => (hg t).ne').smul hddCont)
    have hc := (hYc.mul (hdXc.sub (hKc.mul hXc)).continuousOn).mul hUc
    let E := (M / δ^2 + δ⁻¹) * D + (2 * C * D) * (δ⁻¹ * D)
    refine ((integrableOn_exp_neg_Ioi 0).const_mul E).mono'
      (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : t ∈ Ici (0 : ℝ) := mem_Ici.mpr (mem_Ioi.mp ht).le
    calc
      _ ≤ ‖dX t - K t * X t‖ := hSand _ _
      _ ≤ ‖dX t‖ + ‖K t‖ * ‖X t‖ :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_mul_le _ _) _)
      _ ≤ (M / δ^2 + δ⁻¹) * (D * Real.exp (-t)) +
          (2 * C * D) * (δ⁻¹ * (D * Real.exp (-t))) :=
        add_le_add (hdXB t ht0) (mul_le_mul (hKB t ht0) (hXB t ht0) (norm_nonneg _) (by positivity))
      _ = E * Real.exp (-t) := by dsimp [E]; ring
  have hEnd : Tendsto (fun t => Y t * X t * U t) atTop (𝓝 0) := by
    have hExp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    refine squeeze_zero_norm' ?_ (show Tendsto (fun t => δ⁻¹ * (D * Real.exp (-t))) atTop (𝓝 0)
      from by simpa using (hExp.const_mul D).const_mul δ⁻¹)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hSand t _).trans (hXB t ht)
  apply gellMannLow_incoming_comparison U Y H K X dX ε hε hUd hYd (fun t _ => hDiff t) _
    hStart hInt hEnd
  intro t _
  have he : a t + g t - a t = g t := by ring
  simpa [H, X, K, he] using gellMannLow_twoBand_primitive (P t) (dP t) (a t) (a t + g t)
    (by rw [he]; exact (hg t).ne')

end Coelestis.QuantumFieldTheory
