import Coelestis.Electromagnetism.KirchhoffCutoffRepresentation

/-!
# EL-45 · Weak Helmholtz equation for the axial current Green integral

A straight track along the third coordinate axis has time parameter
`s ∈ [-T,T]`, position `v s e₃`, and Fourier weight `exp(i ω s)`.
At fixed real wave number the outgoing three-dimensional fundamental
solution integrated along this segment gives the axial current potential,
before multiplying by the current and permeability constants.
Testing against a compactly supported C² function, translation and Fubini
give the negative of its Fourier-weighted track restriction.
The stationary endpoint charges, scalar potential, Lorenz gauge, Maxwell
system and Poynting flux are separate.

Catalogue parent EL-45. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Set
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Spatial location on the axial track at time `s`. -/
noncomputable def cherenkovAxialPosition (v s : ℝ) : E3 :=
  (v * s) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Outgoing Green integral of the Fourier-transformed axial current profile. -/
noncomputable def cherenkovTrackGreenPotential (T ω κ v : ℝ) (x : E3) : ℂ :=
  ∫ s in -T..T, Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) *
    helmholtzGreen3 κ (x - cherenkovAxialPosition v s)

set_option maxHeartbeats 600000 in
theorem cherenkov_track_green_weak_helmholtz (T ω κ v : ℝ) (φ : E3 → ℂ)
    (hSmooth : ContDiff ℝ 2 φ) (hSupport : HasCompactSupport φ) :
    (∫ x : E3, cherenkovTrackGreenPotential T ω κ v x *
      (coordLaplacian3 φ x + (κ : ℂ) ^ 2 * φ x)) =
      -(∫ s in -T..T, Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) *
        φ (cherenkovAxialPosition v s)) := by
  let γ := cherenkovAxialPosition v
  let Ψ : E3 → ℂ := fun x => coordLaplacian3 φ x + (κ : ℂ)^2 * φ x
  let w (t : ℝ) := Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)
  let G := helmholtzGreen3 κ
  let F (s : ℝ) (x : E3) := w s * G (x - γ s) * Ψ x
  let ν : Measure ℝ := volume.restrict (uIoc (-T) T)
  have : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  have hγ : Continuous γ := by unfold γ cherenkovAxialPosition; fun_prop
  have hw : Continuous w := by unfold w; fun_prop
  have hwNorm (s : ℝ) : ‖w s‖ = 1 := by simp [w, Complex.norm_exp, Complex.mul_re]
  obtain ⟨hΨc, hΨs⟩ := HelmholtzFundamental.helmholtz_testFunction_facts κ φ hSmooth hSupport
  have hG : Measurable G := by unfold G helmholtzGreen3; fun_prop
  have hFmeas : Measurable (Function.uncurry F) :=
    ((hw.measurable.comp measurable_fst).mul
      (hG.comp (measurable_snd.sub (hγ.measurable.comp measurable_fst)))).mul
      (hΨc.measurable.comp measurable_snd)
  obtain ⟨B, hB⟩ := hΨs.isBounded.exists_norm_le
  obtain ⟨A, hA⟩ := (isCompact_uIcc.image hγ).isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := hΨs.exists_bound_of_continuous hΨc
  have hC₀ : 0 ≤ C := (norm_nonneg (Ψ 0)).trans (hC 0)
  let R := max 1 (A+B)
  let χ : ContDiffBump (0 : E3) :=
    ⟨R, R+1, lt_of_lt_of_le zero_lt_one (le_max_left _ _), by linarith⟩
  let J (x : E3) := C * ‖G x * (χ x : ℂ)‖
  have hJ : Integrable J :=
    (integrable_helmholtzGreen3_mul κ (fun x => (χ x : ℂ))
      (Complex.continuous_ofReal.comp χ.continuous)
      (χ.hasCompactSupport.comp_left Complex.ofReal_zero)).norm.const_mul C
  have hDom (s : ℝ) (hs : s ∈ uIoc (-T) T) (x : E3) : ‖F s x‖ ≤ J (x - γ s) := by
    by_cases hx : x ∈ tsupport Ψ
    · have hγs : ‖γ s‖ ≤ A := hA _ ⟨s, uIoc_subset_uIcc hs, rfl⟩
      have hxb : ‖x - γ s‖ ≤ R := calc
        ‖x - γ s‖ ≤ ‖x‖ + ‖γ s‖ := norm_sub_le _ _
        _ ≤ B+A := add_le_add (hB _ hx) hγs
        _ = A+B := add_comm B A
        _ ≤ R := le_max_right _ _
      have hχ : χ (x - γ s) = 1 := χ.one_of_mem_closedBall (by
        simpa [Metric.mem_closedBall, dist_zero_right, χ] using hxb)
      simp only [F, J, norm_mul, hwNorm, one_mul, hχ, Complex.ofReal_one, norm_one, mul_one]
      simpa only [mul_comm C] using
        mul_le_mul_of_nonneg_left (hC x) (norm_nonneg (G (x - γ s)))
    · rw [show F s x = 0 by simp [F, image_eq_zero_of_notMem_tsupport hx], norm_zero]
      exact mul_nonneg hC₀ (norm_nonneg _)
  have hSlice (s : ℝ) (hs : s ∈ uIoc (-T) T) : Integrable (F s) := by
    have hInsert : Measurable (fun x : E3 => (s, x)) := measurable_const.prodMk measurable_id
    have hm : Measurable (F s) := by
      change Measurable (Function.uncurry F ∘ (fun x : E3 => (s, x)))
      exact hFmeas.comp hInsert
    have hShift : Integrable (fun x : E3 => J (x - γ s)) := hJ.comp_sub_right (γ s)
    exact hShift.mono' hm.aestronglyMeasurable
      (Eventually.of_forall (hDom s hs))
  have hsAe : ∀ᵐ s ∂ν, s ∈ uIoc (-T) T := ae_restrict_mem measurableSet_uIoc
  have hFInt : Integrable (Function.uncurry F) (ν.prod volume) := by
    have hFae : AEStronglyMeasurable (Function.uncurry F) (ν.prod volume) :=
      hFmeas.aestronglyMeasurable
    apply (integrable_prod_iff hFae).mpr
    refine ⟨hsAe.mono hSlice, ?_⟩
    refine (integrable_const (∫ x : E3, J x)).mono'
      hFae.norm.integral_prod_right' ?_
    filter_upwards [hsAe] with s hs
    change ‖∫ x : E3, ‖F s x‖‖ ≤ ∫ x : E3, J x
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      (∫ x : E3, ‖F s x‖) ≤ ∫ x : E3, J (x - γ s) :=
        integral_mono (hSlice s hs).norm (hJ.comp_sub_right _) (hDom s hs)
      _ = _ := integral_sub_right_eq_self _ _
  have hTranslated (s : ℝ) : (∫ x : E3, G (x - γ s) * Ψ x) = -φ (γ s) := by
    let φs (x : E3) := φ (γ s + x)
    have hφs : ContDiff ℝ 2 φs := hSmooth.comp (contDiff_const.add contDiff_id)
    have hφcs : HasCompactSupport φs := hSupport.comp_isClosedEmbedding
      (Homeomorph.addLeft (γ s)).isClosedEmbedding
    have hDelta (x : E3) : coordLaplacian3 φs x = coordLaplacian3 φ (γ s + x) :=
      kirchhoffLaplacian3_comp_add_left φ (γ s) x
    have hFund := helmholtzGreen3_fundamental_solution κ φs hφs hφcs
    simp only [hDelta, φs, add_zero] at hFund
    simpa only [G, Ψ, add_sub_cancel] using
      (integral_sub_right_eq_self (fun x : E3 => G x * Ψ (γ s + x)) (γ s)).trans hFund
  change (∫ x : E3, cherenkovTrackGreenPotential T ω κ v x * Ψ x) =
    -(∫ s in -T..T, w s * φ (γ s))
  calc
    _ = ∫ x : E3, ∫ s in -T..T, F s x := by
      simp only [cherenkovTrackGreenPotential, F, intervalIntegral.integral_mul_const, w, G, γ]
    _ = ∫ s in -T..T, ∫ x : E3, F s x :=
      (intervalIntegral_integral_swap (f := F) hFInt).symm
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s _
      simp_rw [F, mul_assoc, integral_const_mul, hTranslated, mul_neg]

end Coelestis.Electromagnetism
