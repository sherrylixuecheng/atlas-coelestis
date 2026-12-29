import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import LiebThirring.Electrostatics.CoulombPositivity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# EA-22 · Strict Coulomb work of planar pressure differences

For integrable, bounded nonnegative surface pressures on the Euclidean plane, the
Boussinesq inverse-distance kernel defines finite mixed work. Embed the plane isometrically
in the three-dimensional space of the vendored Coulomb energy. Push forward planar density
measures, keeping their reference measure on the plane, and identify their ambient mutual
energy with the planar integral. The diagonal has zero product measure. Positivity of the
ambient signed energy then gives nonnegative planar work, with no sign condition on the
pressure difference. The Gaussian feature representation gives an integral of a squared
transform difference. The planar Gaussian approximate identity separates continuous
integrable densities and gives strict positivity for distinct members of that class.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Real Set Metric Filter Topology Bornology
open scoped ENNReal

namespace Coelestis.Elasticity

/-- The work kernel on pairs of surface points, with the positive compliance omitted. -/
noncomputable def planarCoulombPair (f g : ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  f z.1 * g z.2 * ‖z.1 - z.2‖⁻¹

/-- Finite mixed work for an integrable first pressure and an integrable bounded second
pressure. The integrable kernel on the unit disk handles the diagonal singularity. -/
theorem planar_coulomb_pair_integrable {f g : ℂ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfInt : Integrable f) (hgInt : Integrable g)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ y, |g y| ≤ M) :
    Integrable (planarCoulombPair f g) ((volume : Measure ℂ).prod volume) := by
  let K : ℂ → ℝ := fun w => ‖w‖⁻¹
  let K₁ := (ball (0 : ℂ) 1).indicator K
  have hK : Measurable K := by unfold K; fun_prop
  have hK₁ : Integrable K₁ := by
    apply (integrable_indicator_iff measurableSet_ball).2
    have hDim : 1 ≤ Module.finrank ℝ ℂ := by norm_num [Complex.finrank_real_complex]
    refine integrableOn_ball_of_norm_le_rpow hDim (α := 1) (C := 1)
      (by norm_num [Complex.finrank_real_complex]) ?_ hK.aestronglyMeasurable
    exact ae_of_all _ fun w => by
      simp [K, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        Real.rpow_neg (norm_nonneg w)]
  have hNear : Integrable (fun z : ℂ × ℂ => |f z.1| * (M * K₁ (z.2 - z.1)))
      ((volume : Measure ℂ).prod volume) :=
    (measurePreserving_prod_sub (volume : Measure ℂ) volume).integrable_comp_of_integrable
      (hfInt.norm.mul_prod (hK₁.const_mul M))
  have hFar : Integrable (fun z : ℂ × ℂ => |f z.1| * |g z.2|)
      ((volume : Measure ℂ).prod volume) := hfInt.norm.mul_prod hgInt.norm
  apply (hNear.add hFar).mono'
  · unfold planarCoulombPair
    fun_prop
  · refine ae_of_all _ fun z => ?_
    have hKernel : ‖z.1 - z.2‖⁻¹ = K (z.2 - z.1) := by unfold K; rw [norm_sub_rev]
    have hKNonneg : 0 ≤ K (z.2 - z.1) := inv_nonneg.mpr (norm_nonneg _)
    rw [planarCoulombPair, hKernel, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hKNonneg]
    change _ ≤ |f z.1| * (M * K₁ (z.2 - z.1)) + |f z.1| * |g z.2|
    by_cases hNearPoint : z.2 - z.1 ∈ ball (0 : ℂ) 1
    · rw [show K₁ (z.2 - z.1) = K (z.2 - z.1) from indicator_of_mem hNearPoint _]
      calc
        |f z.1| * |g z.2| * K (z.2 - z.1) ≤
            |f z.1| * (M * K (z.2 - z.1)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hBound _) hKNonneg) (abs_nonneg _)
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · rw [show K₁ (z.2 - z.1) = 0 from indicator_of_notMem hNearPoint _, mul_zero, mul_zero, zero_add]
      have hDist : 1 ≤ ‖z.2 - z.1‖ := by
        simpa [Metric.mem_ball, dist_zero_right, not_lt] using hNearPoint
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (inv_le_one_of_one_le₀ hDist)

private noncomputable def planarCoulombEmbedding : ℂ →ₗᵢ[ℝ] LiebThirring.Position :=
  (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (by decide : 2 ≤ 3))).comp
    Complex.orthonormalBasisOneI.repr.toLinearIsometry

private noncomputable def planarCoulombMeasure (f : ℂ → ℝ) : Measure LiebThirring.Position :=
  Measure.map planarCoulombEmbedding ((volume : Measure ℂ).withDensity (fun x => ENNReal.ofReal (f x)))

private lemma lintegral_planarCoulombMeasure {f : ℂ → ℝ} (hf : Measurable f)
    {h : LiebThirring.Position → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ x, h x ∂planarCoulombMeasure f) =
      ∫⁻ x : ℂ, ENNReal.ofReal (f x) * h (planarCoulombEmbedding x) := by
  unfold planarCoulombMeasure
  rw [lintegral_map hh planarCoulombEmbedding.continuous.measurable]
  exact lintegral_withDensity_eq_lintegral_mul volume hf.ennreal_ofReal
    (show Measurable (fun x => h (planarCoulombEmbedding x)) from
      hh.comp planarCoulombEmbedding.continuous.measurable)

set_option maxHeartbeats 700000 in
private lemma planar_coulomb_measure_energy {f g : ℂ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfNonneg : ∀ x, 0 ≤ f x) (hgNonneg : ∀ x, 0 ≤ g x)
    (hPair : Integrable (planarCoulombPair f g) ((volume : Measure ℂ).prod volume)) :
    let I := LiebThirring.coulombEnergy (planarCoulombMeasure f) (planarCoulombMeasure g)
    I ≠ ⊤ ∧ I.toReal = ∫ z, planarCoulombPair f g z ∂((volume : Measure ℂ).prod volume) := by
  let I := LiebThirring.coulombEnergy (planarCoulombMeasure f) (planarCoulombMeasure g)
  letI : SFinite (planarCoulombMeasure g) := by unfold planarCoulombMeasure; infer_instance
  have hMeas : Measurable fun x => ∫⁻ y, LiebThirring.coulombKernel x y ∂planarCoulombMeasure g :=
    LiebThirring.measurable_coulombKernel.lintegral_prod_right
  have hDiagonal (x : ℂ) : ∀ᵐ y : ℂ ∂volume, y ≠ x := by
    have hNull : (volume : Measure ℂ) {x} = 0 := measure_singleton x
    simpa [ae_iff] using hNull
  have hPush : I =
      ∫⁻ z, ENNReal.ofReal (planarCoulombPair f g z) ∂((volume : Measure ℂ).prod volume) := by
    change LiebThirring.coulombEnergy (planarCoulombMeasure f) (planarCoulombMeasure g) = _
    rw [LiebThirring.coulombEnergy_eq_lintegral, lintegral_planarCoulombMeasure hf hMeas,
      lintegral_prod _ (by unfold planarCoulombPair; fun_prop)]
    apply lintegral_congr
    intro x
    have hMap : Measurable (fun y : LiebThirring.Position => (planarCoulombEmbedding x, y)) :=
      measurable_const.prodMk measurable_id
    have hSlice : Measurable (fun y => LiebThirring.coulombKernel (planarCoulombEmbedding x) y) :=
      (LiebThirring.measurable_coulombKernel.comp hMap : Measurable
        (Function.uncurry LiebThirring.coulombKernel ∘ fun y => (planarCoulombEmbedding x, y)))
    rw [lintegral_planarCoulombMeasure hg hSlice, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [hDiagonal x] with y hxy
    have hDist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    simp only [planarCoulombPair, LiebThirring.coulombKernel, ← map_sub,
      LinearIsometry.norm_map]
    rw [← ENNReal.ofReal_inv_of_pos hDist,
      ENNReal.ofReal_mul (mul_nonneg (hfNonneg x) (hgNonneg y)),
      ENNReal.ofReal_mul (hfNonneg x)]
    ac_rfl
  have hNonneg : 0 ≤ᵐ[((volume : Measure ℂ).prod volume)] planarCoulombPair f g :=
    ae_of_all _ fun z => mul_nonneg (mul_nonneg (hfNonneg z.1) (hgNonneg z.2))
      (inv_nonneg.mpr (norm_nonneg _))
  change I ≠ ⊤ ∧ I.toReal = _
  exact ⟨by rw [hPush]; exact ne_of_lt ((hasFiniteIntegral_iff_ofReal hNonneg).mp hPair.2),
    by rw [hPush, integral_eq_lintegral_of_nonneg_ae hNonneg hPair.1]⟩

/-- Work of the difference between two integrable, bounded nonnegative surface pressures. -/
theorem planar_coulomb_work_nonneg {f g : ℂ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfInt : Integrable f) (hgInt : Integrable g)
    (hfNonneg : ∀ x, 0 ≤ f x) (hgNonneg : ∀ x, 0 ≤ g x)
    {M : ℝ} (hM : 0 ≤ M) (hfBound : ∀ x, f x ≤ M) (hgBound : ∀ x, g x ≤ M) :
    0 ≤ ∫ z, planarCoulombPair (fun x => f x - g x) (fun x => f x - g x) z
      ∂((volume : Measure ℂ).prod volume) := by
  let μ := (volume : Measure ℂ).prod (volume : Measure ℂ)
  let α := planarCoulombMeasure f
  let β := planarCoulombMeasure g
  letI : SFinite α := by unfold α planarCoulombMeasure; infer_instance
  letI : SFinite β := by unfold β planarCoulombMeasure; infer_instance
  have hfb (x : ℂ) : |f x| ≤ M := (abs_of_nonneg (hfNonneg x)).symm ▸ hfBound x
  have hgb (x : ℂ) : |g x| ≤ M := (abs_of_nonneg (hgNonneg x)).symm ▸ hgBound x
  have hFFInt := planar_coulomb_pair_integrable hf hf hfInt hfInt hM hfb
  have hGGInt := planar_coulomb_pair_integrable hg hg hgInt hgInt hM hgb
  have hFGInt := planar_coulomb_pair_integrable hf hg hfInt hgInt hM hgb
  have hGFInt := planar_coulomb_pair_integrable hg hf hgInt hfInt hM hfb
  obtain ⟨hffFinite, hff⟩ := planar_coulomb_measure_energy hf hf hfNonneg hfNonneg hFFInt
  obtain ⟨hggFinite, hgg⟩ := planar_coulomb_measure_energy hg hg hgNonneg hgNonneg hGGInt
  obtain ⟨hfgFinite, hfg⟩ := planar_coulomb_measure_energy hf hg hfNonneg hgNonneg hFGInt
  obtain ⟨_, hgf⟩ := planar_coulomb_measure_energy hg hf hgNonneg hfNonneg hGFInt
  have hPos := LiebThirring.two_mul_coulombEnergy_le α β hffFinite hggFinite
  have hPosReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hffFinite, hggFinite⟩) hPos
  change (2 * LiebThirring.coulombEnergy α β).toReal ≤
    (LiebThirring.coulombEnergy α α + LiebThirring.coulombEnergy β β).toReal at hPosReal
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add hffFinite hggFinite, hfg,
    hff, hgg] at hPosReal
  rw [LiebThirring.coulombEnergy_symm β α, hfg] at hgf
  have hExpand : planarCoulombPair (fun x => f x - g x) (fun x => f x - g x) =
      fun z => (planarCoulombPair f f z + planarCoulombPair g g z) -
        (planarCoulombPair f g z + planarCoulombPair g f z) := by
    funext z
    unfold planarCoulombPair
    ring
  have hSum₁ : Integrable (fun z => planarCoulombPair f f z + planarCoulombPair g g z) μ :=
    hFFInt.add hGGInt
  have hSum₂ : Integrable (fun z => planarCoulombPair f g z + planarCoulombPair g f z) μ :=
    hFGInt.add hGFInt
  rw [hExpand, integral_sub hSum₁ hSum₂, integral_add hFFInt hGGInt,
    integral_add hFGInt hGFInt, ← hgf]
  linarith

/-- A continuous integrable density is determined by its integrals against arbitrarily
narrow Gaussians. Here the inverse widths tend to infinity along a cofinal set. -/
theorem planar_gaussian_zero_of_frequently_zero {f : ℂ → ℝ} (hInt : Integrable f)
    (hCont : Continuous f)
    (hZero : ∃ᶠ c : ℝ in atTop, ∀ x : ℂ,
      (∫ y : ℂ, Real.exp (-(c ^ 2) * ‖x - y‖ ^ 2) * f y) = 0) :
    f = 0 := by

  funext x
  let φ (z : ℂ) := Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)
  have hφ (z : ℂ) : 0 ≤ φ z := by unfold φ; positivity
  have hφMass : (∫ z : ℂ, φ z) = 1 := by
    unfold φ
    rw [integral_const_mul, show (fun z : ℂ => Real.exp (-‖z‖ ^ 2)) =
      (fun z : ℂ => Real.exp (-(1 : ℝ) * ‖z‖ ^ 2)) by simp,
      GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1),
      Complex.finrank_real_complex]
    norm_num [Real.pi_ne_zero]
  have hNorm : Tendsto (fun z : ℂ => ‖z‖ ^ 2) (cobounded ℂ) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
  have hφTail : Tendsto (fun z : ℂ => ‖z‖ ^ Module.finrank ℝ ℂ * φ z)
      (cobounded ℂ) (𝓝 0) := by
    have hTail := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hNorm).const_mul Real.pi⁻¹
    simpa [Function.comp_def, Complex.finrank_real_complex, φ, mul_left_comm] using hTail
  have hLimit := tendsto_integral_comp_smul_smul_of_integrable' hφ hφMass hφTail hInt
    (hCont.continuousAt (x := x))
  have hNormalize :
      ∃ᶠ c : ℝ in atTop,
        (∫ y : ℂ, (c ^ Module.finrank ℝ ℂ * φ (c • (x - y))) • f y) = 0 := by
    apply hZero.mono
    intro c hc
    have hSquare (y : ℂ) : ‖c • (x - y)‖ ^ 2 = c ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [smul_eq_mul, Complex.finrank_real_complex, φ, hSquare, ← neg_mul, ← mul_assoc]
    have hFactor :
        (fun y : ℂ => c ^ 2 * Real.pi⁻¹ * Real.exp (-c ^ 2 * ‖x - y‖ ^ 2) * f y) =
          fun y : ℂ => (c ^ 2 * Real.pi⁻¹) *
            (Real.exp (-(c ^ 2) * ‖x - y‖ ^ 2) * f y) := by
      funext y
      ring
    rw [hFactor, integral_const_mul, hc x, mul_zero]
  exact tendsto_nhds_unique_of_frequently_eq hLimit tendsto_const_nhds hNormalize


private noncomputable def planeGaussian (f : ℂ → ℝ) (u : ℝ × LiebThirring.Position) : ℝ :=
  ∫ y : ℂ, f y * Real.exp (-2 * u.1 ^ 2 * ‖planarCoulombEmbedding y - u.2‖ ^ 2)

private lemma planeGaussian_integrand_bound (f : ℂ → ℝ) (u : ℝ × LiebThirring.Position) (y : ℂ) :
    ‖f y * Real.exp (-2 * u.1 ^ 2 * ‖planarCoulombEmbedding y - u.2‖ ^ 2)‖ ≤ ‖f y‖ := by
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2 : ℝ) ≤ 0) (sq_nonneg _))
    (sq_nonneg _)

private lemma planeGaussian_integrable {f : ℂ → ℝ} (hf : Measurable f) (hInt : Integrable f)
    (u : ℝ × LiebThirring.Position) :
    Integrable (fun y : ℂ => f y * Real.exp (-2 * u.1 ^ 2 * ‖planarCoulombEmbedding y - u.2‖ ^ 2)) :=
  hInt.norm.mono' (by fun_prop) (ae_of_all _ (planeGaussian_integrand_bound f u))

private noncomputable def planarGaussianPrefactor (t : ℝ) : ℝ :=
  √((2 / √Real.pi) / LiebThirring.gaussianMass (t ^ 2))

private lemma planar_gaussian_prefactor_pos {t : ℝ} (ht : 0 < t) :
    0 < planarGaussianPrefactor t := by
  unfold planarGaussianPrefactor LiebThirring.gaussianMass
  positivity

private lemma planar_coulomb_transform_eq {f : ℂ → ℝ} (hf : Measurable f)
    (hInt : Integrable f) (hNonneg : ∀ x, 0 ≤ f x) (u : ℝ × LiebThirring.Position) :
    LiebThirring.coulombTransform (planarCoulombMeasure f) u =
      ENNReal.ofReal (planarGaussianPrefactor u.1 * planeGaussian f u) := by
  unfold LiebThirring.coulombTransform
  rw [lintegral_planarCoulombMeasure hf LiebThirring.measurable_coulombFeature.of_uncurry_right]
  let W (y : ℂ) := f y * Real.exp (-2 * u.1 ^ 2 * ‖planarCoulombEmbedding y - u.2‖ ^ 2)
  have hWI : Integrable W := planeGaussian_integrable hf hInt u
  have hWNonneg (y : ℂ) : 0 ≤ W y := mul_nonneg (hNonneg y) (Real.exp_pos _).le
  have hFactor : 0 ≤ planarGaussianPrefactor u.1 := sqrt_nonneg _
  change _ = ENNReal.ofReal (planarGaussianPrefactor u.1 * ∫ y : ℂ, W y)
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hWI.const_mul _)
    (ae_of_all _ fun y => mul_nonneg hFactor (hWNonneg y))]
  apply lintegral_congr
  intro y
  unfold LiebThirring.coulombFeature LiebThirring.gaussianFeature
  change ENNReal.ofReal (f y) * ENNReal.ofReal
      (planarGaussianPrefactor u.1 * Real.exp (-2 * u.1 ^ 2 * ‖planarCoulombEmbedding y - u.2‖ ^ 2)) =
    ENNReal.ofReal (planarGaussianPrefactor u.1 * W y)
  rw [← ENNReal.ofReal_mul (hNonneg y)]
  congr 1
  unfold W
  ring

private lemma coulomb_transform_product_real {α β : Measure LiebThirring.Position}
    [SFinite α] [SFinite β] (hα : ∀ u, LiebThirring.coulombTransform α u ≠ ⊤)
    (hβ : ∀ u, LiebThirring.coulombTransform β u ≠ ⊤)
    (hEnergy : LiebThirring.coulombEnergy α β ≠ ⊤) :
    let F := fun u => (LiebThirring.coulombTransform α u).toReal *
      (LiebThirring.coulombTransform β u).toReal
    Integrable F LiebThirring.coulombFeatureMeasure ∧
      (∫ u, F u ∂LiebThirring.coulombFeatureMeasure) = (LiebThirring.coulombEnergy α β).toReal := by
  let F := fun u => (LiebThirring.coulombTransform α u).toReal *
    (LiebThirring.coulombTransform β u).toReal
  have hFMeas : Measurable F :=
    LiebThirring.measurable_coulombTransform α |>.ennreal_toReal.mul
      (LiebThirring.measurable_coulombTransform β).ennreal_toReal
  have hNonneg : 0 ≤ᵐ[LiebThirring.coulombFeatureMeasure] F :=
    ae_of_all _ fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hGram : (∫⁻ u, ENNReal.ofReal (F u) ∂LiebThirring.coulombFeatureMeasure) =
      LiebThirring.coulombEnergy α β := by
    rw [LiebThirring.coulombEnergy_eq_lintegral_transform]
    apply lintegral_congr
    intro u
    simp [F, ← ENNReal.toReal_mul, ENNReal.ofReal_toReal (ENNReal.mul_ne_top (hα u) (hβ u))]
  exact ⟨⟨hFMeas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hNonneg).mpr (by rw [hGram]; exact lt_top_iff_ne_top.mpr hEnergy)⟩,
    by rw [integral_eq_lintegral_of_nonneg_ae hNonneg hFMeas.aestronglyMeasurable, hGram]⟩

private lemma plane_gaussian_zero_on_positive_widths {f : ℂ → ℝ} (hf : Measurable f)
    (hInt : Integrable f)
    (hZero : planeGaussian f =ᵐ[LiebThirring.coulombFeatureMeasure] 0) :
    ∀ {t : ℝ}, 0 < t → ∀ z : LiebThirring.Position, planeGaussian f (t, z) = 0 := by
  let U : Set (ℝ × LiebThirring.Position) := Ioi 0 ×ˢ univ
  have hOpen : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hCont : Continuous (planeGaussian f) := by
    unfold planeGaussian
    apply continuous_of_dominated (bound := fun y => ‖f y‖)
    · intro u
      fun_prop
    · exact fun u => ae_of_all _ (planeGaussian_integrand_bound f u)
    · exact hInt.norm
    · exact ae_of_all _ fun y => by fun_prop
  have hMeasure : LiebThirring.coulombFeatureMeasure =
      ((volume : Measure ℝ).prod (volume : Measure LiebThirring.Position)).restrict U := by
    unfold LiebThirring.coulombFeatureMeasure U
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hMeasure] at hZero
  have hEq := Measure.eqOn_open_of_ae_eq hZero hOpen hCont.continuousOn continuous_const.continuousOn
  exact fun t ht z => hEq ⟨ht, mem_univ z⟩

/-- Strict work for distinct continuous, integrable, bounded, nonnegative planar pressures.
In particular this includes continuous compactly supported pressures on the contact surface. -/
theorem planar_coulomb_work_pos {f g : ℂ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfInt : Integrable f) (hgInt : Integrable g)
    (hfNonneg : ∀ x, 0 ≤ f x) (hgNonneg : ∀ x, 0 ≤ g x)
    {M : ℝ} (hM : 0 ≤ M) (hfBound : ∀ x, f x ≤ M) (hgBound : ∀ x, g x ≤ M)
    (hDifferent : f ≠ g) :
    0 < ∫ z, planarCoulombPair (fun x => f x - g x) (fun x => f x - g x) z
      ∂((volume : Measure ℂ).prod volume) := by
  let α := planarCoulombMeasure f
  let β := planarCoulombMeasure g
  letI : SFinite α := by unfold α planarCoulombMeasure; infer_instance
  letI : SFinite β := by unfold β planarCoulombMeasure; infer_instance
  have hfB (x : ℂ) : |f x| ≤ M := by simpa only [abs_of_nonneg (hfNonneg x)] using hfBound x
  have hgB (x : ℂ) : |g x| ≤ M := by simpa only [abs_of_nonneg (hgNonneg x)] using hgBound x
  have hFF := planar_coulomb_pair_integrable hf.measurable hf.measurable hfInt hfInt hM hfB
  have hGG := planar_coulomb_pair_integrable hg.measurable hg.measurable hgInt hgInt hM hgB
  have hFG := planar_coulomb_pair_integrable hf.measurable hg.measurable hfInt hgInt hM hgB
  have hGF := planar_coulomb_pair_integrable hg.measurable hf.measurable hgInt hfInt hM hfB
  obtain ⟨hA, hFFEq⟩ :=
    planar_coulomb_measure_energy hf.measurable hf.measurable hfNonneg hfNonneg hFF
  obtain ⟨hB, hGGEq⟩ :=
    planar_coulomb_measure_energy hg.measurable hg.measurable hgNonneg hgNonneg hGG
  obtain ⟨hAB, hFGEq⟩ :=
    planar_coulomb_measure_energy hf.measurable hg.measurable hfNonneg hgNonneg hFG
  obtain ⟨_, hGFEq⟩ :=
    planar_coulomb_measure_energy hg.measurable hf.measurable hgNonneg hfNonneg hGF
  rw [LiebThirring.coulombEnergy_symm β α] at hGFEq
  have hAf (u : ℝ × LiebThirring.Position) : LiebThirring.coulombTransform α u ≠ ⊤ := by
    rw [planar_coulomb_transform_eq hf.measurable hfInt hfNonneg]
    exact ENNReal.ofReal_ne_top
  have hBg (u : ℝ × LiebThirring.Position) : LiebThirring.coulombTransform β u ≠ ⊤ := by
    rw [planar_coulomb_transform_eq hg.measurable hgInt hgNonneg]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hII, hIIEq⟩ := coulomb_transform_product_real hAf hAf hA
  obtain ⟨hJJ, hJJEq⟩ := coulomb_transform_product_real hBg hBg hB
  obtain ⟨hIJ, hIJEq⟩ := coulomb_transform_product_real hAf hBg hAB
  let A (u : ℝ × LiebThirring.Position) := (LiebThirring.coulombTransform α u).toReal
  let B (u : ℝ × LiebThirring.Position) := (LiebThirring.coulombTransform β u).toReal
  let ν := LiebThirring.coulombFeatureMeasure
  have hSquare : (fun u => (A u - B u) ^ 2) =
      fun u => (A u * A u + B u * B u) - 2 * (A u * B u) := by
    funext u
    ring
  have hSquareInt : Integrable (fun u => (A u - B u) ^ 2) ν := by
    rw [hSquare]
    exact (hII.add hJJ).sub (hIJ.const_mul 2)
  have hWorkEq :
      (∫ u, (A u - B u) ^ 2 ∂ν) =
        ∫ z, planarCoulombPair (fun x => f x - g x) (fun x => f x - g x) z
          ∂((volume : Measure ℂ).prod volume) := by
    have hExpand : planarCoulombPair (fun x => f x - g x) (fun x => f x - g x) =
        fun z => (planarCoulombPair f f z + planarCoulombPair g g z) -
          (planarCoulombPair f g z + planarCoulombPair g f z) := by
      funext z
      unfold planarCoulombPair
      ring
    have hAA : Integrable (fun u => A u * A u + B u * B u) ν := hII.add hJJ
    have hAB₂ : Integrable (fun u => 2 * (A u * B u)) ν := hIJ.const_mul 2
    have hFG₁ : Integrable (fun z => planarCoulombPair f f z + planarCoulombPair g g z)
        ((volume : Measure ℂ).prod volume) := hFF.add hGG
    have hFG₂ : Integrable (fun z => planarCoulombPair f g z + planarCoulombPair g f z)
        ((volume : Measure ℂ).prod volume) := hFG.add hGF
    rw [hSquare, integral_sub hAA hAB₂, integral_add hII hJJ, integral_const_mul,
      hIIEq, hJJEq, hIJEq, hExpand, integral_sub hFG₁ hFG₂,
      integral_add hFF hGG, integral_add hFG hGF, ← hFFEq, ← hGGEq, ← hFGEq, ← hGFEq]
    ring
  rw [← hWorkEq]
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) ?_
  intro hZero
  have hZeroAE :=
    (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg (A u - B u)) hSquareInt).mp hZero.symm
  have hWidthAE : ∀ᵐ u ∂ν, u ∈ Ioi (0 : ℝ) ×ˢ (univ : Set LiebThirring.Position) := by
    have hMeasure : ν = ((volume : Measure ℝ).prod (volume : Measure LiebThirring.Position)).restrict
        (Ioi (0 : ℝ) ×ˢ univ) := by
      unfold ν LiebThirring.coulombFeatureMeasure
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hMeasure]
    exact ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)
  have hGaussZero : planeGaussian (fun x => f x - g x) =ᵐ[ν] 0 := by
    filter_upwards [hZeroAE, hWidthAE] with u hu ht
    have htPos : 0 < u.1 := ht.1
    have hAfBg : A u = B u := sub_eq_zero.mp (sq_eq_zero_iff.mp hu)
    have hGaussNN (p : ℂ → ℝ) (hp : ∀ x, 0 ≤ p x) : 0 ≤ planeGaussian p u :=
      integral_nonneg fun y => mul_nonneg (hp y) (Real.exp_pos _).le
    dsimp only [A, B, α, β] at hAfBg
    rw [planar_coulomb_transform_eq hf.measurable hfInt hfNonneg,
      planar_coulomb_transform_eq hg.measurable hgInt hgNonneg,
      ENNReal.toReal_ofReal (mul_nonneg (planar_gaussian_prefactor_pos htPos).le (hGaussNN f hfNonneg)),
      ENNReal.toReal_ofReal (mul_nonneg (planar_gaussian_prefactor_pos htPos).le (hGaussNN g hgNonneg))] at hAfBg
    have hRaw := mul_left_cancel₀ (planar_gaussian_prefactor_pos htPos).ne' hAfBg
    unfold planeGaussian at hRaw ⊢
    simp_rw [sub_mul]
    rw [integral_sub (planeGaussian_integrable hf.measurable hfInt u)
      (planeGaussian_integrable hg.measurable hgInt u), hRaw, sub_self, Pi.zero_apply]
  have hPlaneZero {t : ℝ} (ht : 0 < t) (z : LiebThirring.Position) :
      planeGaussian (fun x => f x - g x) (t, z) = 0 :=
    plane_gaussian_zero_on_positive_widths (hf.measurable.sub hg.measurable)
      (hfInt.sub hgInt) hGaussZero ht z
  have hDensityZero : (fun x => f x - g x) = 0 := by
    apply planar_gaussian_zero_of_frequently_zero (hfInt.sub hgInt) (hf.sub hg)
    apply (eventually_gt_atTop (0 : ℝ)).frequently.mono
    intro c hc x
    have hSqrt : 0 < √(2 : ℝ) := sqrt_pos.2 (by norm_num)
    have hWidth : 2 * (c / √2) ^ 2 = c ^ 2 := by
      rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hAt := hPlaneZero (div_pos hc hSqrt) (planarCoulombEmbedding x)
    have hNorm (y : ℂ) : ‖planarCoulombEmbedding y - planarCoulombEmbedding x‖ = ‖x - y‖ := by
      rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev]
    unfold planeGaussian at hAt
    simp_rw [hNorm, show -2 * (c / √2) ^ 2 = -(c ^ 2) by linarith [hWidth]] at hAt
    simpa only [mul_comm, Pi.sub_apply] using hAt
  exact hDifferent (funext fun x => sub_eq_zero.mp (congrFun hDensityZero x))

end Coelestis.Elasticity
