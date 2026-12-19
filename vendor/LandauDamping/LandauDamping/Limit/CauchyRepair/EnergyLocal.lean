import LandauDamping.Limit.CauchyRepair.Energy

/-!
# Local measurability for the differentiated energy integral

The dominated differentiation proof only reads coefficient measurability on its open time
window. Restricting that premise removes an unnecessary off-horizon demand. The integral
and squared norm agree eventually near the differentiation point, which is sufficient.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal Topology
noncomputable section
variable {d : ℕ}

/-- Local copy of the energy module's private weighted-square measurability helper. -/
private theorem aestronglyMeasurable_weight_mul_norm_sq (W : MixedWeight d d)
    (hW : ∀ k : LatticeVec d, Measurable (W k)) (a : MixedCoeffField d d)
    (hm : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d)) :
    AEStronglyMeasurable (fun p : CoeffIndex d d => (W p.1 p.2 * ‖a p.1 p.2‖) ^ 2)
      (coeffMeasure d d) :=
  ((measurable_weight_uncurry hW).aestronglyMeasurable.mul hm.norm).pow 2

/-- Local copy of the energy module's private weighted `MemLp` helper. -/
private theorem memLp_sobolevMulCoeff (q : ℝ) (a : MixedCoeffField d d)
    (hm : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a) ≠ ⊤) :
    MemLp (mixedCoeffUncurry (sobolevMulCoeff q a)) 2 (coeffMeasure d d) := by
  have hofReal : AEStronglyMeasurable
      (fun p : CoeffIndex d d => ((mixedBracket p.1 p.2 ^ q : ℝ) : ℂ)) (coeffMeasure d d) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (measurable_weight_uncurry (measurable_sobolevWeight q)).aestronglyMeasurable
  have hmul : AEStronglyMeasurable (mixedCoeffUncurry (sobolevMulCoeff q a))
      (coeffMeasure d d) := hofReal.mul hm
  refine memLp_coeffMeasure_of_tsum_lintegral_lt_top hmul ?_
  have heq : ∀ k : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖mixedCoeffUncurry (sobolevMulCoeff q a) (k, η)‖ₑ ^ 2)
        = ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (sobolevWeight q k η) ^ 2 * ‖mixedCoeffUncurry a (k, η)‖ₑ ^ 2 := by
    intro k
    refine lintegral_congr fun η => ?_
    rw [mixedCoeffUncurry_apply, sobolevMulCoeff_apply, enorm_mul,
      Nonlinear.enorm_ofReal_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k η) q),
      sobolevWeight_apply, mixedCoeffUncurry_apply, mul_pow]
  rw [tsum_congr heq]
  exact hfin

/-- The energy derivative theorem with measurability only on its differentiation window. -/
theorem sq_sobolevNormQ_hasDerivAt_local (q : ℝ) (h : ℝ → MixedCoeffField d d)
    (F : MixedCoeffField d d) (Fs : ℝ → MixedCoeffField d d) {t r : ℝ} (hr : 0 < r)
    (hFt : Fs t = F)
    (hmeas : ∀ s ∈ Set.Ioo (t - r) (t + r), AEStronglyMeasurable (mixedCoeffUncurry (h s)) (coeffMeasure d d))
    (hFmeas : AEStronglyMeasurable (mixedCoeffUncurry F) (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (h t)) ≠ ⊤)
    (hFfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry F) ≠ ⊤)
    (hderiv : ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)), HasDerivAt (fun σ => h σ k η) (Fs s k η) s)
    (G : CoeffIndex d d → ℝ) (hG : Integrable G (coeffMeasure d d))
    (hdom : ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ p : CoeffIndex d d,
      |energyDeriv q h (Fs s) s p.1 p.2| ≤ G p) :
    HasDerivAt (fun s => sobolevNormQ q (mixedCoeffUncurry (h s)) ^ 2)
      (2 * (coeffPairing (sobolevMulCoeff q (h t)) (sobolevMulCoeff q F)).re) t := by
  classical
  have ht0 : t ∈ Set.Ioo (t - r) (t + r) := ⟨by linarith, by linarith⟩
  -- Step 1 (item 35): the squared norm is a Bochner integral against `coeffMeasure d d`
  have hsq : ∀ σ ∈ Set.Ioo (t - r) (t + r), sobolevNormQ q (mixedCoeffUncurry (h σ)) ^ 2
      = ∫ p : CoeffIndex d d, (sobolevWeight q p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2
          ∂(coeffMeasure d d) := by
    intro σ hσ
    rw [sobolevNormQ, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact weightedCoeffSq_toReal_eq_integral_sqNorm (sobolevWeight q) (measurable_sobolevWeight q)
      (fun k η => (sobolevWeight_pos q k η).le) (h σ) (hmeas σ hσ)
  -- Step 2: the hypotheses of Mathlib's dominated differentiation
  have hFmeasEv : ∀ᶠ σ in nhds t, AEStronglyMeasurable
      (fun p : CoeffIndex d d => (sobolevWeight q p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2)
      (coeffMeasure d d) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht0] with σ hσ
    exact aestronglyMeasurable_weight_mul_norm_sq (sobolevWeight q) (measurable_sobolevWeight q)
      (h σ) (hmeas σ hσ)
  have hFI : Integrable
      (fun p : CoeffIndex d d => (sobolevWeight q p.1 p.2 * ‖h t p.1 p.2‖) ^ 2)
      (coeffMeasure d d) := by
    refine ⟨aestronglyMeasurable_weight_mul_norm_sq (sobolevWeight q)
      (measurable_sobolevWeight q) (h t) (hmeas t ht0), ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : ∀ p : CoeffIndex d d,
        ‖(sobolevWeight q p.1 p.2 * ‖h t p.1 p.2‖) ^ 2‖ₑ
          = ENNReal.ofReal (sobolevWeight q p.1 p.2) ^ 2
              * ‖mixedCoeffUncurry (h t) p‖ₑ ^ 2 := by
      intro p
      have hnorm : ENNReal.ofReal ‖h t p.1 p.2‖ = ‖mixedCoeffUncurry (h t) p‖ₑ :=
        ofReal_norm_eq_enorm _
      rw [Real.enorm_eq_ofReal (sq_nonneg _),
        ENNReal.ofReal_pow
          (mul_nonneg (sobolevWeight_pos q p.1 p.2).le (norm_nonneg _)),
        ENNReal.ofReal_mul (sobolevWeight_pos q p.1 p.2).le, hnorm, mul_pow]
    calc ∫⁻ p : CoeffIndex d d, ‖(sobolevWeight q p.1 p.2 * ‖h t p.1 p.2‖) ^ 2‖ₑ
            ∂(coeffMeasure d d)
        = ∫⁻ p : CoeffIndex d d, ENNReal.ofReal (sobolevWeight q p.1 p.2) ^ 2
            * ‖mixedCoeffUncurry (h t) p‖ₑ ^ 2 ∂(coeffMeasure d d) := lintegral_congr heq
      _ = weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (h t)) :=
          (weightedCoeffSq_eq_lintegral (measurable_sobolevWeight q) (hmeas t ht0)).symm
      _ < ⊤ := lt_top_iff_ne_top.mpr hfin
  have hF'meas : AEStronglyMeasurable
      (fun p : CoeffIndex d d => energyDeriv q h (Fs t) t p.1 p.2) (coeffMeasure d d) := by
    have hc : AEStronglyMeasurable (fun p : CoeffIndex d d =>
        (starRingEnd ℂ) (h t p.1 p.2) * F p.1 p.2) (coeffMeasure d d) :=
      (hmeas t ht0).star.mul hFmeas
    have hre : AEStronglyMeasurable (fun p : CoeffIndex d d =>
        ((starRingEnd ℂ) (h t p.1 p.2) * F p.1 p.2).re) (coeffMeasure d d) :=
      Complex.continuous_re.comp_aestronglyMeasurable hc
    have hw : AEStronglyMeasurable
        (fun p : CoeffIndex d d => 2 * sobolevWeight q p.1 p.2 ^ 2) (coeffMeasure d d) :=
      (((measurable_weight_uncurry (measurable_sobolevWeight q)).pow_const
        2).const_mul 2).aestronglyMeasurable
    have hfun : (fun p : CoeffIndex d d => energyDeriv q h (Fs t) t p.1 p.2)
        = fun p : CoeffIndex d d => (2 * sobolevWeight q p.1 p.2 ^ 2)
            * ((starRingEnd ℂ) (h t p.1 p.2) * F p.1 p.2).re := by
      funext p
      rw [hFt, energyDeriv]
    rw [hfun]
    exact hw.mul hre
  have hbound : ∀ᵐ p ∂(coeffMeasure d d), ∀ x ∈ Set.Ioo (t - r) (t + r),
      ‖energyDeriv q h (Fs x) x p.1 p.2‖ ≤ G p :=
    Filter.Eventually.of_forall fun p x hx => by
      rw [Real.norm_eq_abs]; exact hdom x hx p
  have hdiff : ∀ᵐ p ∂(coeffMeasure d d), ∀ x ∈ Set.Ioo (t - r) (t + r),
      HasDerivAt (fun σ => (sobolevWeight q p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2)
        (energyDeriv q h (Fs x) x p.1 p.2) x := by
    refine Filter.Eventually.of_forall fun p x hx => ?_
    have hd : HasDerivAt (fun σ => h σ p.1 p.2) (Fs x p.1 p.2) x := hderiv x hx p.1 p.2
    have hn : HasDerivAt (fun σ => ‖h σ p.1 p.2‖ ^ 2)
        (2 * RCLike.re (inner ℂ (h x p.1 p.2) (Fs x p.1 p.2))) x :=
      AbstractODE.normSq_hasDerivAt (𝕜 := ℂ) hd
    have hfun : (fun σ => (sobolevWeight q p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2)
        = fun σ => sobolevWeight q p.1 p.2 ^ 2 * ‖h σ p.1 p.2‖ ^ 2 := by
      funext σ; ring
    have hvaleq : sobolevWeight q p.1 p.2 ^ 2
          * (2 * RCLike.re (inner ℂ (h x p.1 p.2) (Fs x p.1 p.2)))
        = energyDeriv q h (Fs x) x p.1 p.2 := by
      simp only [energyDeriv, RCLike.inner_apply, RCLike.re_to_complex, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hfun, ← hvaleq]
    exact HasDerivAt.const_mul (sobolevWeight q p.1 p.2 ^ 2) hn
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (σ : ℝ) (p : CoeffIndex d d) => (sobolevWeight q p.1 p.2 * ‖h σ p.1 p.2‖) ^ 2)
    (F' := fun (σ : ℝ) (p : CoeffIndex d d) => energyDeriv q h (Fs σ) σ p.1 p.2)
    (bound := G) (x₀ := t) (s := Set.Ioo (t - r) (t + r)) (μ := coeffMeasure d d)
    (isOpen_Ioo.mem_nhds ht0) hFmeasEv hFI hF'meas hbound hG hdiff
  -- Step 3: the limit is twice the real part of the pairing
  have hA : MemLp (mixedCoeffUncurry (sobolevMulCoeff q (h t))) 2 (coeffMeasure d d) :=
    memLp_sobolevMulCoeff q (h t) (hmeas t ht0) hfin
  have hB : MemLp (mixedCoeffUncurry (sobolevMulCoeff q F)) 2 (coeffMeasure d d) :=
    memLp_sobolevMulCoeff q F hFmeas hFfin
  have hZint : Integrable (fun p : CoeffIndex d d =>
      (starRingEnd ℂ) (mixedCoeffUncurry (sobolevMulCoeff q (h t)) p)
        * mixedCoeffUncurry (sobolevMulCoeff q F) p) (coeffMeasure d d) :=
    MemLp.integrable_mul hA.star hB
  have hpairEq : (∫ p : CoeffIndex d d,
        (starRingEnd ℂ) (mixedCoeffUncurry (sobolevMulCoeff q (h t)) p)
          * mixedCoeffUncurry (sobolevMulCoeff q F) p ∂(coeffMeasure d d))
      = coeffPairing (sobolevMulCoeff q (h t)) (sobolevMulCoeff q F) :=
    integral_coeffMeasure_eq_tsum_integral _ hZint
  have hre : (∫ p : CoeffIndex d d,
        ((starRingEnd ℂ) (mixedCoeffUncurry (sobolevMulCoeff q (h t)) p)
          * mixedCoeffUncurry (sobolevMulCoeff q F) p).re ∂(coeffMeasure d d))
      = (coeffPairing (sobolevMulCoeff q (h t)) (sobolevMulCoeff q F)).re := by
    rw [← hpairEq]
    simpa using ContinuousLinearMap.integral_comp_comm Complex.reCLM hZint
  have hval : (∫ p : CoeffIndex d d, energyDeriv q h (Fs t) t p.1 p.2 ∂(coeffMeasure d d))
      = 2 * (coeffPairing (sobolevMulCoeff q (h t)) (sobolevMulCoeff q F)).re := by
    have hpt : ∀ p : CoeffIndex d d, energyDeriv q h (Fs t) t p.1 p.2
        = 2 * ((starRingEnd ℂ) (mixedCoeffUncurry (sobolevMulCoeff q (h t)) p)
            * mixedCoeffUncurry (sobolevMulCoeff q F) p).re := by
      intro p
      have h1 : mixedCoeffUncurry (sobolevMulCoeff q (h t)) p
          = ((mixedBracket p.1 p.2 ^ q : ℝ) : ℂ) * h t p.1 p.2 := rfl
      have h2 : mixedCoeffUncurry (sobolevMulCoeff q F) p
          = ((mixedBracket p.1 p.2 ^ q : ℝ) : ℂ) * F p.1 p.2 := rfl
      rw [hFt, energyDeriv, h1, h2, sobolevWeight_apply]
      simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, hre]
  have heq : (fun s => sobolevNormQ q (mixedCoeffUncurry (h s)) ^ 2)
      =ᶠ[nhds t] (fun s => ∫ p : CoeffIndex d d,
        (sobolevWeight q p.1 p.2 * ‖h s p.1 p.2‖) ^ 2 ∂(coeffMeasure d d)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht0] with s hs
    exact hsq s hs
  rw [← hval]
  exact hmain.2.congr_of_eventuallyEq heq

end
end Limit
end LandauDamping
