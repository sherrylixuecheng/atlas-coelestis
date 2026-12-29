import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PL-12 · A Schur bound for a vector integral operator

A strongly measurable linear kernel dominated by a nonnegative scalar
function with uniformly bounded row and column integrals acts on real
vector-valued (L^2). Weighted Cauchy–Schwarz followed by Tonelli bounds
the operator by the common row and column bound. The resulting operator
agrees almost everywhere with the Bochner integral, whose row integrands
are integrable almost everywhere.

Reference: Cantarella, DeTurck and Gluck, J. Math. Phys. 42, 876–905 (2001),
§VII, doi:10.1063/1.1329659. Catalogue parent: PL-12.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace Coelestis.Plasma

private theorem square_half_power (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]

private theorem weighted_cauchy_schwarz {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {w v : X → ℝ≥0∞} (hw : AEMeasurable w μ) (hv : AEMeasurable v μ) :
    (∫⁻ x, w x * v x ∂μ) ≤
      (∫⁻ x, w x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, w x * (v x) ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  let ν := μ.withDensity w
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := v) aemeasurable_const
    (hv.mono_ac (withDensity_absolutelyContinuous μ w))
  have hCS : (∫⁻ x, v x ∂ν) ≤
      (∫⁻ _ : X, 1 ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, (v x) ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ) := by
    simpa only [Pi.mul_apply, one_mul, ENNReal.one_rpow, ENNReal.rpow_two, one_pow] using h
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw hv,
    lintegral_withDensity_eq_lintegral_mul₀ hw aemeasurable_const,
    lintegral_withDensity_eq_lintegral_mul₀ hw (hv.pow_const 2)] at hCS
  simpa only [Pi.mul_apply, mul_one] using hCS

/-- The vector-valued Schur bound with the same row and column constants. -/
theorem woltjer_schur_integral_operator {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [SigmaFinite μ]
    (K : X × X → E →L[ℝ] E) (hK : StronglyMeasurable K)
    (w : X × X → ℝ≥0∞) (hw : Measurable w) (M : ℝ≥0)
    (hBound : ∀ p v, ‖K p v‖ₑ ≤ w p * ‖v‖ₑ)
    (hRow : ∀ᵐ x ∂μ, (∫⁻ y, w (x, y) ∂μ) ≤ M)
    (hCol : ∀ᵐ y ∂μ, (∫⁻ x, w (x, y) ∂μ) ≤ M) :
    ∃ T : Lp E 2 μ →L[ℝ] Lp E 2 μ, ‖T‖ ≤ (M : ℝ) ∧
      ∀ f : Lp E 2 μ,
        (∀ᵐ x ∂μ, Integrable (fun y => K (x, y) (f y)) μ) ∧
        (T f : X → E) =ᵐ[μ] fun x => ∫ y, K (x, y) (f y) ∂μ := by
  let A (f : Lp E 2 μ) (x : X) := ∫ y, K (x, y) (f y) ∂μ
  have hAction (f : Lp E 2 μ) : ∃ hL2 : MemLp (A f) 2 μ,
      ‖hL2.toLp (A f)‖ ≤ (M : ℝ) * ‖f‖ ∧
      (∀ᵐ x ∂μ, Integrable (fun y => K (x, y) (f y)) μ) := by
    let m : ℝ≥0∞ := M
    let V (y : X) := ‖f y‖ₑ
    let Q (x : X) := ∫⁻ y, w (x, y) * (V y) ^ (2 : ℕ) ∂μ
    have hV : AEMeasurable V μ := (Lp.aestronglyMeasurable f).eNorm
    have hVSnd : AEMeasurable (fun p : X × X => V p.2) (μ.prod μ) :=
      (Lp.aestronglyMeasurable f).comp_snd.eNorm
    have hVSq (F : X → E) (hF : AEStronglyMeasurable F μ) :
        eLpNorm F 2 μ = (∫⁻ y, ‖F y‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hF]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    have hVFin : (∫⁻ y, (V y) ^ (2 : ℕ) ∂μ) < ∞ := by
      have hI := (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by simp) (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
      simpa only [V, ENNReal.toReal_ofNat, ENNReal.rpow_two] using hI
    have hProd : AEMeasurable (fun p : X × X => w p * (V p.2) ^ (2 : ℕ)) (μ.prod μ) :=
      hw.aemeasurable.mul (hVSnd.pow_const 2)
    have hQMeas : AEMeasurable Q μ := hProd.lintegral_prod_right'
    have hQBound : (∫⁻ x, Q x ∂μ) ≤ m * ∫⁻ y, (V y) ^ (2 : ℕ) ∂μ := by
      calc
        _ = ∫⁻ y, ∫⁻ x, w (x, y) * (V y) ^ (2 : ℕ) ∂μ ∂μ := lintegral_lintegral_swap hProd
        _ ≤ ∫⁻ y, m * (V y) ^ (2 : ℕ) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hCol] with y hy
          rw [lintegral_mul_const _ (show Measurable (fun x => w (x, y)) from hw.comp measurable_prodMk_right)]
          gcongr
        _ = _ := lintegral_const_mul'' _ (hV.pow_const 2)
    have hQFinite : ∀ᵐ x ∂μ, Q x < ∞ :=
      ae_lt_top' hQMeas (hQBound.trans_lt
        (ENNReal.mul_lt_top (show m < ∞ from ENNReal.coe_lt_top) hVFin)).ne
    have hRowCS (x : X) :
        (∫⁻ y, w (x, y) * V y ∂μ) ≤
          (∫⁻ y, w (x, y) ∂μ) ^ (1 / 2 : ℝ) * (Q x) ^ (1 / 2 : ℝ) :=
      weighted_cauchy_schwarz μ (hw.comp measurable_prodMk_left).aemeasurable hV
    have hEval :
        AEStronglyMeasurable (fun p : X × X => K p (f p.2)) (μ.prod μ) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        hK.aestronglyMeasurable (Lp.aestronglyMeasurable f).comp_snd
    have hA : AEStronglyMeasurable (A f) μ := hEval.integral_prod_right'
    have hInt : ∀ᵐ x ∂μ, Integrable (fun y => K (x, y) (f y)) μ := by
      filter_upwards [hRow, hQFinite, hEval.prodMk_left] with x hRowx hQx hMeasx
      refine ⟨hMeasx, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      calc
        (∫⁻ y, ‖K (x, y) (f y)‖ₑ ∂μ) ≤ ∫⁻ y, w (x, y) * V y ∂μ :=
          lintegral_mono (fun y => hBound (x, y) (f y))
        _ < ∞ := by
          apply (hRowCS x).trans_lt
          have hMass := hRowx.trans_lt (show m < ∞ from ENNReal.coe_lt_top)
          exact ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hMass.ne)
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hQx.ne)
    have hASq : (∫⁻ x, ‖A f x‖ₑ ^ (2 : ℕ) ∂μ) ≤ m ^ (2 : ℕ) * ∫⁻ y, (V y) ^ (2 : ℕ) ∂μ := by
      calc
        _ ≤ ∫⁻ x, m * Q x ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hRow] with x hx
          have hAnorm : ‖A f x‖ₑ ≤
              (∫⁻ y, w (x, y) ∂μ) ^ (1 / 2 : ℝ) * (Q x) ^ (1 / 2 : ℝ) :=
            (eNorm_integral_le_lintegral_eNorm _).trans
              ((lintegral_mono fun y => hBound (x, y) (f y)).trans (hRowCS x))
          calc
            _ ≤ ((∫⁻ y, w (x, y) ∂μ) ^ (1 / 2 : ℝ) * (Q x) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
              pow_le_pow_left' hAnorm 2
            _ = (∫⁻ y, w (x, y) ∂μ) * Q x := by rw [mul_pow, square_half_power, square_half_power]
            _ ≤ _ := by gcongr
        _ = m * ∫⁻ x, Q x ∂μ := lintegral_const_mul'' _ hQMeas
        _ ≤ _ := by
          rw [pow_two, mul_assoc]
          gcongr
    have hAMem : MemLp (A f) 2 μ := by
      apply (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by simp) hA).2
      have hm : m < ∞ := ENNReal.coe_lt_top
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
        hASq.trans_lt (ENNReal.mul_lt_top (by rw [pow_two]; exact ENNReal.mul_lt_top hm hm) hVFin)
    refine ⟨hAMem, ?_, hInt⟩
    have hLp : eLpNorm (A f) 2 μ ≤ m * eLpNorm (f : X → E) 2 μ := by
      rw [hVSq _ hA, hVSq _ (Lp.aestronglyMeasurable f)]
      refine (ENNReal.rpow_le_rpow hASq (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      simp [V, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    rw [Lp.norm_toLp, Lp.norm_def]
    have hFinite : (m * eLpNorm (f : X → E) 2 μ) ≠ ∞ :=
      (ENNReal.mul_lt_top (show m < ∞ from ENNReal.coe_lt_top) (Lp.memLp f).eLpNorm_lt_top).ne
    simpa [m, ENNReal.toReal_mul] using ENNReal.toReal_mono hFinite hLp
  choose hMem hNorm hRows using hAction
  let U (f : Lp E 2 μ) := (hMem f).toLp (A f)
  have hRep (f : Lp E 2 μ) : (U f : X → E) =ᵐ[μ] A f := (hMem f).coeFn_toLp
  let Uₗ : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ := {
    toFun := U
    map_add' := fun f g => by
      apply Lp.ext
      filter_upwards [hRep (f + g), Lp.coeFn_add (U f) (U g), hRep f, hRep g, hRows f, hRows g]
        with x hfg hAdd hf hg hIf hIg
      rw [hfg, hAdd, Pi.add_apply, hf, hg]
      change (∫ y, K (x, y) ((f + g) y) ∂μ) =
        (∫ y, K (x, y) (f y) ∂μ) + (∫ y, K (x, y) (g y) ∂μ)
      rw [← integral_add hIf hIg]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f g] with y hy
      rw [hy, Pi.add_apply, map_add]
    map_smul' := fun t f => by
      apply Lp.ext
      change (U (t • f) : X → E) =ᵐ[μ] (t • U f : Lp E 2 μ)
      filter_upwards [hRep (t • f), Lp.coeFn_smul t (U f), hRep f] with x htf hSmul hf
      rw [htf, hSmul, Pi.smul_apply, hf]
      change (∫ y, K (x, y) ((t • f) y) ∂μ) = t • ∫ y, K (x, y) (f y) ∂μ
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul t f] with y hy
      rw [hy, Pi.smul_apply, map_smul] }
  let T := Uₗ.mkContinuous (M : ℝ) hNorm
  exact ⟨T, ContinuousLinearMap.opNorm_le_bound T M.coe_nonneg hNorm, fun f => ⟨hRows f, hRep f⟩⟩

end Coelestis.Plasma
