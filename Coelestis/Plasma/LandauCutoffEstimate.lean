import Coelestis.Plasma.LandauCutoffEnergy

/-!
# Bounding the cutoff difference energy from the Vlasov equations (PL-16)

The force-difference term in the cutoff derivative is bounded by Cauchy–Schwarz in
phase space. The density-to-force estimate and the velocity derivative slice estimate
enter as squared integral bounds. The velocity cutoff term uses the gradient of the
cutoff weight. The resulting coefficient is uniform for a family of cutoff weights
with the same gradient bound.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory
open scoped ENNReal

/-- The cutoff estimate for two periodic Vlasov equations on a unit position cell.
The force-difference bound and velocity-slice bound are spatial and phase-space
estimates, while the differential inequality is the conclusion. -/
theorem landauCutoffDifference_derivative_le {d : ℕ}
    (f g : ℝ → VlasovPhaseSpace d → ℝ)
    (E F : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (w omega : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hE : ∀ s, Continuous (E s)) (hw : ContDiff ℝ 1 w)
    (hOmega : Continuous omega) (hOmegaNonneg : ∀ v, 0 ≤ omega v)
    (hPerF : ∀ s x v i, f s (x + Pi.single i 1, v) = f s (x, v))
    (hPerG : ∀ s x v i, g s (x + Pi.single i 1, v) = g s (x, v))
    (hSupp : ∃ R : ℝ, ∀ v, R < ‖v‖ → w v = 0) (t : ℝ)
    (hPdeF : ∀ z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hPdeG : ∀ z, fderiv ℝ (Function.uncurry g) (t, z) (1, (z.2, F t z.1)) = 0)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hCut : ∀ v, 0 ≤ w v ∧ w v ≤ omega v ^ 2)
    (hCutDeriv : ∀ x v, ‖fderiv ℝ w v (E t x)‖ ≤ A * omega v ^ 2)
    (hFieldCont : Continuous (F t)) :
    let energy := ∫ z, (omega z.2 * |g t z - f t z|) ^ 2 ∂(vlasovTorusMeasure d)
    Integrable (fun z => (omega z.2 * |g t z - f t z|) ^ 2) (vlasovTorusMeasure d) →
    (∫ x in vlasovCell d, ‖E t x - F t x‖ ^ 2) ≤ B * energy →
    (∀ x, Integrable (fun v => (omega v * ‖fderiv ℝ (fun v' => g t (x, v')) v‖) ^ 2) volume ∧
      (∫ v, (omega v * ‖fderiv ℝ (fun v' => g t (x, v')) v‖) ^ 2) ≤ D) →
    ∃ deriv : ℝ,
      HasDerivAt (fun s => ∫ z, w z.2 * (g s z - f s z) ^ 2 ∂(vlasovTorusMeasure d)) deriv t ∧
      deriv ≤ (A + 2 * Real.sqrt (D * B)) * energy := by
  intro Y hY hDelta hGrad
  let nu : Measure (Fin d → ℝ) := volume.restrict (vlasovCell d)
  let mu := vlasovTorusMeasure d
  let delta (x : Fin d → ℝ) := E t x - F t x
  let a (z : VlasovPhaseSpace d) := omega z.2 * |g t z - f t z|
  let grad (z : VlasovPhaseSpace d) := fderiv ℝ (fun v => g t (z.1, v)) z.2
  let b (z : VlasovPhaseSpace d) := (omega z.2 * ‖grad z‖) * ‖delta z.1‖
  have ha (z : VlasovPhaseSpace d) : 0 ≤ a z :=
    mul_nonneg (hOmegaNonneg z.2) (abs_nonneg _)
  have hb (z : VlasovPhaseSpace d) : 0 ≤ b z := by
    dsimp only [b]
    positivity [hOmegaNonneg z.2]
  have hgV (z : VlasovPhaseSpace d) (v : Fin d → ℝ) :
      grad z v = fderiv ℝ (Function.uncurry g) (t, z) (0, (0, v)) := by
    have hG := ((hg.differentiable one_ne_zero) (t, z)).hasFDerivAt
    have hP := (hasFDerivAt_const (𝕜 := ℝ) t z.2).prodMk
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    have hfd := (hG.comp z.2 hP).fderiv
    exact congrArg (fun L => L v) hfd
  have hGradCont : Continuous grad := by
    have heq : grad = fun z => (fderiv ℝ (Function.uncurry g) (t, z)).comp
      ((ContinuousLinearMap.inr ℝ ℝ (VlasovPhaseSpace d)).comp
        (ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ))) := by
      funext z
      ext v
      exact hgV z v
    rw [heq]
    exact ((hg.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right t)).clm_comp
      continuous_const
  have haCont : Continuous a :=
    (hOmega.comp continuous_snd).mul
      (((hg.continuous.comp (Continuous.prodMk_right t)).sub
        (hf.continuous.comp (Continuous.prodMk_right t))).abs)
  have hbCont : Continuous b :=
    ((hOmega.comp continuous_snd).mul hGradCont.norm).mul
      (((hE t).sub hFieldCont).norm.comp continuous_fst)
  have hDeltaI : Integrable (fun x => ‖delta x‖ ^ 2) nu :=
    (((hE t).sub hFieldCont).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hBSlice (x : Fin d → ℝ) : Integrable (fun v => b (x, v) ^ 2) volume ∧
      (∫ v, b (x, v) ^ 2) ≤ D * ‖delta x‖ ^ 2 := by
    have hbSq (v : Fin d → ℝ) :
        b (x, v) ^ 2 = (omega v * ‖grad (x, v)‖) ^ 2 * ‖delta x‖ ^ 2 := by
      rw [mul_pow]
    simp_rw [hbSq]
    refine ⟨(hGrad x).1.mul_const _, ?_⟩
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hGrad x).2 (sq_nonneg _)
  have hBmajor : Integrable (fun x => D * ‖delta x‖ ^ 2) nu := hDeltaI.const_mul D
  have hBinner : Integrable (fun x => ∫ v, b (x, v) ^ 2) nu := by
    have hMeas : AEStronglyMeasurable (fun z => b z ^ 2) mu :=
      (hbCont.pow 2).aestronglyMeasurable
    refine hBmajor.mono' hMeas.integral_prod_right' (ae_of_all _ fun x => ?_)
    change ‖∫ v, b (x, v) ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (hBSlice x).2
  have hBI : Integrable (fun z => b z ^ 2) mu := by
    apply (integrable_prod_iff (hbCont.pow 2).aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun x => (hBSlice x).1, ?_⟩
    have heq : (fun x => ∫ v, ‖(b ^ 2) (x, v)‖) = (fun x => ∫ v, b (x, v) ^ 2) := by
      funext x
      exact integral_congr_ae (ae_of_all _ fun v => Real.norm_of_nonneg (sq_nonneg (b (x, v))))
    rw [heq]
    exact hBinner
  have hBbound : (∫ z, b z ^ 2 ∂mu) ≤ (D * B) * Y := by
    rw [integral_prod _ hBI]
    refine (integral_mono hBinner hBmajor fun x => (hBSlice x).2).trans ?_
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hDelta hD
  have hAM : MemLp a 2 mu :=
    (memLp_two_iff_integrable_sq_norm haCont.aestronglyMeasurable).2
      (hY.congr (ae_of_all _ fun z => by change a z ^ 2 = ‖a z‖ ^ 2; rw [Real.norm_of_nonneg (ha z)]))
  have hBM : MemLp b 2 mu :=
    (memLp_two_iff_integrable_sq_norm hbCont.aestronglyMeasurable).2
      (hBI.congr (ae_of_all _ fun z => by change b z ^ 2 = ‖b z‖ ^ 2; rw [Real.norm_of_nonneg (hb z)]))
  have hTwo : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hYnonneg : 0 ≤ Y := integral_nonneg fun _ => sq_nonneg _
  have hCS : (∫ z, a z * b z ∂mu) ≤ Real.sqrt (D * B) * Y := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg hTwo (ae_of_all _ ha) (ae_of_all _ hb)
      (by simpa using hAM) (by simpa using hBM)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    refine h.trans ?_
    change Real.sqrt Y * Real.sqrt (∫ z, b z ^ 2 ∂mu) ≤ _
    calc
      _ ≤ Real.sqrt Y * Real.sqrt ((D * B) * Y) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBbound) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_mul (mul_nonneg hD hB), mul_left_comm, ← sq, Real.sq_sqrt hYnonneg]
  let R (z : VlasovPhaseSpace d) :=
    fderiv ℝ w z.2 (E t z.1) * (g t z - f t z) ^ 2
  let S (z : VlasovPhaseSpace d) :=
    2 * w z.2 * (g t z - f t z) * grad z (delta z.1)
  have hR (z : VlasovPhaseSpace d) : ‖R z‖ ≤ A * a z ^ 2 := by
    dsimp only [R, a]
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_pow, sq_abs]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hCutDeriv z.1 z.2) (sq_nonneg _)
  have hS (z : VlasovPhaseSpace d) : ‖S z‖ ≤ 2 * (a z * b z) := by
    have hL := (grad z).le_opNorm (delta z.1)
    calc
      _ = 2 * w z.2 * |g t z - f t z| * ‖grad z (delta z.1)‖ := by
        simp only [S, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hCut z.2).1,
          abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * omega z.2 ^ 2 * |g t z - f t z| * (‖grad z‖ * ‖delta z.1‖) := by
        gcongr
        exact (hCut z.2).2
      _ = _ := by dsimp only [a, b]; ring
  have hRcont : Continuous R := by
    have hC := (hw.continuous_fderiv one_ne_zero).comp
      (continuous_snd : Continuous fun z : VlasovPhaseSpace d => z.2)
    exact (hC.clm_apply ((hE t).comp continuous_fst)).mul
      (((hg.continuous.comp (Continuous.prodMk_right t)).sub
        (hf.continuous.comp (Continuous.prodMk_right t))).pow 2)
  have hScont : Continuous S :=
    ((continuous_const.mul (hw.continuous.comp continuous_snd)).mul
      ((hg.continuous.comp (Continuous.prodMk_right t)).sub
        (hf.continuous.comp (Continuous.prodMk_right t)))).mul
      (hGradCont.clm_apply (((hE t).sub hFieldCont).comp continuous_fst))
  have hAB : Integrable (fun z => a z * b z) mu := memLp_one_iff_integrable.mp (hAM.fun_mul hBM)
  have hRI : Integrable R mu := (hY.const_mul A).mono' hRcont.aestronglyMeasurable
    (ae_of_all _ hR)
  have hSI : Integrable S mu := (hAB.const_mul 2).mono' hScont.aestronglyMeasurable
    (ae_of_all _ hS)
  let deriv := ∫ z, R z + S z ∂mu
  have hDeriv := landauCutoffDifference_hasDerivAt f g E F w hf hg hE hw hPerF hPerG hSupp
    t hPdeF hPdeG
  refine ⟨deriv, hDeriv.congr_deriv ?_, ?_⟩
  · exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [R, S, delta]; rw [hgV])
  · have hRbound := integral_mono hRI (hY.const_mul A)
      (fun z => (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (hR z)))
    have hSbound := integral_mono hSI (hAB.const_mul 2)
      (fun z => (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (hS z)))
    rw [integral_const_mul] at hRbound hSbound
    change (∫ z, R z + S z ∂mu) ≤ _
    rw [integral_add hRI hSI, add_mul]
    exact add_le_add hRbound (hSbound.trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hCS zero_le_two))

end Coelestis.Plasma
