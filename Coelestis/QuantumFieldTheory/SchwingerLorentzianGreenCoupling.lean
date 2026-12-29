import Coelestis.QuantumFieldTheory.SchwingerLorentzianGreenResolvent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local coupling dependence of the finite-time Dirac determinant

The prepared homogeneous solution satisfies a Cauchy Volterra identity
relative to any nearby parameter. On the finite interval the exact
normalized modes give a uniform bound on the inverse Cauchy integral.
The difference quotient therefore converges to the explicit forced
variation. The final spectral row stays fixed in this argument.

The resulting local determinant comparison concerns a fixed-boundary
finite-time Dirac block. The physical boundary-row change is a separate
finite-rank factor. Catalogue parent QF-25.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Interval Matrix Topology

namespace Coelestis.QuantumFieldTheory

/-- Exact negative-band preparation is compatible with one fixed
incoming vector for every real slope, including zero slope. -/
theorem schwinger_prepared_dirac_parameter_family (b k M : ℝ) (hM : 0 < M) :
    ∃ u v : ℝ → ℝ → ℂ,
      (∀ z, IsSchwingerDiracMode (b + z) k M (u z) (v z)) ∧
      (∀ z t, Complex.normSq (u z t) + Complex.normSq (v z t) = 1) ∧
      (∀ z, u z 0 = u 0 0 ∧ v z 0 = v 0 0) ∧
      (∀ z, schwingerPositiveEnergyWeight k M (u z 0) (v z 0) = 0) := by
  classical
  obtain ⟨g, h, hFree, hFreeNorm, hPrep, _, _, _⟩ :=
    schwinger_dirac_boundary_vacuum_normalization 0 k M 0 hM (fun _ => 0) (fun _ => 0)
  have hMode (z : ℝ) : ∃ u v : ℝ → ℂ, IsSchwingerDiracMode (b + z) k M u v ∧
      (∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1) ∧
        u 0 = g 0 ∧ v 0 = h 0 := by
    let d := b + z
    by_cases hd : d = 0
    · refine ⟨g, h, ?_, hFreeNorm, rfl, rfl⟩
      simpa only [show b + z = 0 from hd] using hFree
    obtain ⟨f₁, f₂, hSol, h₁, h₂⟩ :=
      Coelestis.ExcitedStates.landauZener_exists_solution (hbar := 1) (alpha := 2 * d) (V := M)
        one_ne_zero (mul_ne_zero two_ne_zero hd) (k / d) (g 0) (h 0)
    let u (t : ℝ) := f₁ (t + k / d)
    let v (t : ℝ) := f₂ (t + k / d)
    refine ⟨u, v, ?_, ?_, by simpa only [u, zero_add] using h₁,
      by simpa only [v, zero_add] using h₂⟩
    · intro t
      have hShift : HasDerivAt (fun s : ℝ => s + k / d) 1 t :=
        (hasDerivAt_id t).add_const (k / d)
      have hMoment : (↑(2 * d) : ℂ) * (↑(t + k / d) : ℂ) / 2 = ↑(k + d * t) := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div]
        congr 1
        field_simp [hd] <;> ring
      obtain ⟨hF, hG⟩ := hSol (t + k / d)
      simpa only [u, v, Function.comp_def, one_smul, Complex.ofReal_one, div_one, hMoment]
        using And.intro (hF.scomp t hShift) (hG.scomp t hShift)
    · intro t
      have hN := Coelestis.ExcitedStates.landauZener_norm_conserved hSol (k / d) (t + k / d)
      simpa only [u, v, Complex.sq_norm, h₁, h₂, hFreeNorm 0] using hN
  choose u v huv using hMode
  refine ⟨u, v, fun z => (huv z).1, fun z => (huv z).2.1, ?_, ?_⟩
  · exact fun z => ⟨(huv z).2.2.1.trans (huv 0).2.2.1.symm,
      (huv z).2.2.2.trans (huv 0).2.2.2.symm⟩
  · intro z
    rw [(huv z).2.2.1, (huv z).2.2.2]
    exact hPrep

/-- Differentiating a prepared terminal coefficient in the real
slope parameter gives the terminal coefficient of the Cauchy
solution of its forced variation. All modes share the initial data
and remain normalized. The outgoing spectral row stays fixed. -/
theorem schwinger_prepared_terminal_parameter_derivative
    (b k M p T z : ℝ) (hT : 0 ≤ T)
    (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ w, IsSchwingerDiracMode (b + w) k M (u w) (v w))
    (hNorm : ∀ w t, Complex.normSq (u w t) + Complex.normSq (v w t) = 1)
    (hInit : ∀ w, u w 0 = u z 0 ∧ v w 0 = v z 0) :
    ∃ f g : C(ℝ, ℂ),
      (∀ t, f t = -I * (t : ℂ) * u z t ∧ g t = I * (t : ℂ) * v z t) ∧
      let G := schwingerDiracCauchyGreen (u z) (v z) ((f, g), (0, 0))
      HasDerivAt (fun w : ℝ => schwingerNegativeBandAmplitude p M (u w T) (v w T))
        (schwingerNegativeBandAmplitude p M (G T).1 (G T).2) z := by
  classical
  have hu (w : ℝ) : Continuous (u w) :=
    continuous_iff_continuousAt.mpr fun t => (hMode w t).1.continuousAt
  have hv (w : ℝ) : Continuous (v w) :=
    continuous_iff_continuousAt.mpr fun t => (hMode w t).2.continuousAt
  let f (w : ℝ) : C(ℝ, ℂ) := ⟨fun t => -I * (t : ℂ) * u w t, by fun_prop⟩
  let g (w : ℝ) : C(ℝ, ℂ) := ⟨fun t => I * (t : ℂ) * v w t, by fun_prop⟩
  let G (w : ℝ) := schwingerDiracCauchyGreen (u z) (v z) ((f w, g w), (0, 0))
  let J (w : ℝ) : ℂ := ((w - z : ℝ) : ℂ)
  refine ⟨f z, g z, fun _ => ⟨rfl, rfl⟩, ?_⟩
  dsimp only
  have hVolterra (w t : ℝ) :
      (u w t, v w t) = (u z t + J w * (G w t).1, v z t + J w * (G w t).2) := by
    let d : SchwingerDiracBoundaryData := ((J w • f w, J w • g w),
      schwingerDiracFrameCoordinates (u z 0) (v z 0) (u z 0) (v z 0))
    let x (t : ℝ) := u z t + J w * (G w t).1
    let y (t : ℝ) := v z t + J w * (G w t).2
    have hForced₁ : IsSchwingerForcedDiracMode (b + z) k M d.1.1 d.1.2 (u w) (v w) := by
      intro r
      obtain ⟨hU, hV⟩ := hMode w r
      refine ⟨hU.congr_deriv ?_, hV.congr_deriv ?_⟩ <;>
        change _ = _ + J w * _ <;>
        simp only [J, f, g, ContinuousMap.coe_mk] <;> push_cast <;> ring
    have hSource := (schwinger_dirac_cauchy_green (b + z) k M (u z) (v z)
      (hMode z) (hNorm z) ((f w, g w), (0, 0))).1
    have hForced₂ : IsSchwingerForcedDiracMode (b + z) k M d.1.1 d.1.2 x y := by
      intro r
      obtain ⟨hU, hV⟩ := hMode z r
      obtain ⟨hX, hY⟩ := hSource r
      refine ⟨(hU.add (hX.const_mul (J w))).congr_deriv ?_,
        (hV.add (hY.const_mul (J w))).congr_deriv ?_⟩ <;>
        change _ = _ + J w * _ <;> simp only [x, y, G] <;> ring
    have hInit₁ : schwingerDiracFrameCoordinates (u z 0) (v z 0) (u w 0) (v w 0) = d.2 := by
      rw [(hInit w).1, (hInit w).2]
    have hInit₂ : schwingerDiracFrameCoordinates (u z 0) (v z 0) (x 0) (y 0) = d.2 := by
      simp [x, y, G, d, schwingerDiracCauchyGreen]
    have hUniq := (schwinger_dirac_cauchy_green (b + z) k M (u z) (v z)
      (hMode z) (hNorm z) d).2.2
    exact (hUniq (u w) (v w) hForced₁ hInit₁ t).trans (hUniq x y hForced₂ hInit₂ t).symm
  have hUn (w t : ℝ) : ‖u w t‖ ≤ 1 := by
    have h := hNorm w t
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith [sq_nonneg ‖v w t‖])
  have hVn (w t : ℝ) : ‖v w t‖ ≤ 1 := by
    have h := hNorm w t
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith [sq_nonneg ‖u w t‖])
  let F (w r : ℝ) := (schwingerDiracFrameCoordinates (u z r) (v z r) (f w r) (g w r)).1
  let H (w r : ℝ) := (schwingerDiracFrameCoordinates (u z r) (v z r) (f w r) (g w r)).2
  have hFB (w r : ℝ) (hr : r ∈ Set.Icc 0 T) : ‖F w r‖ ≤ 2 * T ∧ ‖H w r‖ ≤ 2 * T := by
    have hf : ‖f w r‖ ≤ T := by
      change ‖-I * (r : ℂ) * u w r‖ ≤ T
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_right hr.1 (hUn w r)).trans hr.2
    have hg : ‖g w r‖ ≤ T := by
      change ‖I * (r : ℂ) * v w r‖ ≤ T
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_right hr.1 (hVn w r)).trans hr.2
    constructor
    · change ‖star (u z r) * f w r + star (v z r) * g w r‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star, norm_star, two_mul]
      exact add_le_add
        ((mul_le_of_le_one_left (norm_nonneg _) (hUn z r)).trans hf)
        ((mul_le_of_le_one_left (norm_nonneg _) (hVn z r)).trans hg)
    · change ‖-v z r * f w r + u z r * g w r‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, two_mul]
      exact add_le_add
        ((mul_le_of_le_one_left (norm_nonneg _) (hVn z r)).trans hf)
        ((mul_le_of_le_one_left (norm_nonneg _) (hUn z r)).trans hg)
  have hIntBound (w t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖∫ r in 0..t, F w r‖ ≤ 2 * T ^ 2 ∧ ‖∫ r in 0..t, H w r‖ ≤ 2 * T ^ 2 := by
    have hBoth (r : ℝ) (hr : r ∈ Set.uIoc 0 t) : ‖F w r‖ ≤ 2 * T ∧ ‖H w r‖ ≤ 2 * T := by
      have hr' := Set.uIoc_subset_uIcc hr
      rw [Set.uIcc_of_le ht.1] at hr'
      exact hFB w r ⟨hr'.1, hr'.2.trans ht.2⟩
    have hF := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => (hBoth r hr).1
    have hH := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => (hBoth r hr).2
    rw [sub_zero, abs_of_nonneg ht.1] at hF hH
    exact ⟨hF.trans (by nlinarith only [mul_le_mul_of_nonneg_left ht.2 hT]),
      hH.trans (by nlinarith only [mul_le_mul_of_nonneg_left ht.2 hT])⟩
  have hGB (w t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖(G w t).1‖ ≤ 4 * T ^ 2 ∧ ‖(G w t).2‖ ≤ 4 * T ^ 2 := by
    have hIB := hIntBound w t ht
    change ‖u z t * (0 + ∫ r in 0..t, F w r) -
        star (v z t) * (0 + ∫ r in 0..t, H w r)‖ ≤ _ ∧
      ‖v z t * (0 + ∫ r in 0..t, F w r) +
        star (u z t) * (0 + ∫ r in 0..t, H w r)‖ ≤ _
    simp only [zero_add]
    constructor
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star]
      have h₁ := (mul_le_of_le_one_left (norm_nonneg (∫ r in 0..t, F w r)) (hUn z t)).trans hIB.1
      have h₂ := (mul_le_of_le_one_left (norm_nonneg (∫ r in 0..t, H w r)) (hVn z t)).trans hIB.2
      nlinarith only [h₁, h₂]
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star]
      have h₁ := (mul_le_of_le_one_left (norm_nonneg (∫ r in 0..t, F w r)) (hVn z t)).trans hIB.1
      have h₂ := (mul_le_of_le_one_left (norm_nonneg (∫ r in 0..t, H w r)) (hUn z t)).trans hIB.2
      nlinarith only [h₁, h₂]
  have hSmall : Tendsto (fun w : ℝ => ‖w - z‖ * (4 * T ^ 2)) (𝓝 z) (𝓝 0) := by
    have hc : Continuous (fun w : ℝ => ‖w - z‖ * (4 * T ^ 2)) :=
      ((continuous_id.sub continuous_const).norm).mul continuous_const
    simpa only [sub_self, norm_zero, zero_mul] using hc.tendsto z
  have hUc (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ContinuousAt (fun w => u w t) z := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_) hSmall
    have h := congrArg Prod.fst (hVolterra w t)
    change u w t = u z t + J w * (G w t).1 at h
    rw [h, add_sub_cancel_left, norm_mul]
    simpa only [J, Complex.norm_real] using
      mul_le_mul_of_nonneg_left (hGB w t ht).1 (norm_nonneg (J w))
  have hVc (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ContinuousAt (fun w => v w t) z := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_) hSmall
    have h := congrArg Prod.snd (hVolterra w t)
    change v w t = v z t + J w * (G w t).2 at h
    rw [h, add_sub_cancel_left, norm_mul]
    simpa only [J, Complex.norm_real] using
      mul_le_mul_of_nonneg_left (hGB w t ht).2 (norm_nonneg (J w))
  have hFT : Tendsto (fun w => ∫ r in 0..T, F w r) (𝓝 z)
      (𝓝 (∫ r in 0..T, F z r)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * T)
    · exact Eventually.of_forall fun w => by
        have h : Continuous (F w) :=
          ((hu z).star.mul (f w).continuous).add ((hv z).star.mul (g w).continuous)
        exact h.aestronglyMeasurable
    · exact Eventually.of_forall fun w => ae_of_all _ fun r hr => by
        have hr' := Set.uIoc_subset_uIcc hr
        rw [Set.uIcc_of_le hT] at hr'
        exact (hFB w r hr').1
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun r hr => by
        have hr' := Set.uIoc_subset_uIcc hr
        rw [Set.uIcc_of_le hT] at hr'
        exact ((continuousAt_const.mul (continuousAt_const.mul (hUc r hr'))).add
          (continuousAt_const.mul (continuousAt_const.mul (hVc r hr'))))
  have hHT : Tendsto (fun w => ∫ r in 0..T, H w r) (𝓝 z)
      (𝓝 (∫ r in 0..T, H z r)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * T)
    · exact Eventually.of_forall fun w => by
        have h : Continuous (H w) :=
          ((hv z).neg.mul (f w).continuous).add ((hu z).mul (g w).continuous)
        exact h.aestronglyMeasurable
    · exact Eventually.of_forall fun w => ae_of_all _ fun r hr => by
        have hr' := Set.uIoc_subset_uIcc hr
        rw [Set.uIcc_of_le hT] at hr'
        exact (hFB w r hr').2
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun r hr => by
        have hr' := Set.uIoc_subset_uIcc hr
        rw [Set.uIcc_of_le hT] at hr'
        exact ((continuousAt_const.mul (continuousAt_const.mul (hUc r hr'))).add
          (continuousAt_const.mul (continuousAt_const.mul (hVc r hr'))))
  have hG₁ : ContinuousAt (fun w => (G w T).1) z := by
    have h := (hFT.const_mul (u z T)).sub (hHT.const_mul (star (v z T)))
    simpa only [ContinuousAt, G, schwingerDiracCauchyGreen, F, H, zero_add] using h
  have hG₂ : ContinuousAt (fun w => (G w T).2) z := by
    have h := (hFT.const_mul (v z T)).add (hHT.const_mul (star (u z T)))
    simpa only [ContinuousAt, G, schwingerDiracCauchyGreen, F, H, zero_add] using h
  let a (w : ℝ) := schwingerNegativeBandAmplitude p M (u w T) (v w T)
  let a' (w : ℝ) := schwingerNegativeBandAmplitude p M (G w T).1 (G w T).2
  have ha' : ContinuousAt a' z := by
    unfold a' schwingerNegativeBandAmplitude
    exact (continuousAt_const.mul hG₁).add (continuousAt_const.mul hG₂)
  have hIdentity (w : ℝ) : a w - a z = J w * a' w := by
    have hx := congrArg Prod.fst (hVolterra w T)
    have hy := congrArg Prod.snd (hVolterra w T)
    unfold a a' schwingerNegativeBandAmplitude
    change u w T = _ at hx
    change v w T = _ at hy
    rw [hx, hy]
    ring
  change HasDerivAt a (a' z) z
  rw [hasDerivAt_iff_tendsto_slope]
  refine (ha'.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := z) (s := {z}ᶜ)] with w hw
  have hne : w ≠ z := hw
  rw [slope_def_module, hIdentity, Complex.real_smul, Complex.ofReal_inv]
  dsimp only [J]
  field_simp [Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)] <;> ring


/-- The physical outgoing overlap has the fixed-row Green-trace
logarithmic derivative, expressed without choosing a log branch. -/
theorem schwinger_prepared_fixed_row_overlap_derivative
    (b k M p T z : ℝ) (hT : 0 ≤ T) (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ w, IsSchwingerDiracMode (b + w) k M (u w) (v w))
    (hNorm : ∀ w t, Complex.normSq (u w t) + Complex.normSq (v w t) = 1)
    (hInit : ∀ w, u w 0 = u z 0 ∧ v w 0 = v z 0)
    (hα : schwingerNegativeBandAmplitude p M (u z T) (v z T) ≠ 0) :
    let a := fun w => schwingerNegativeBandAmplitude p M (u w T) (v w T)
    let β := schwingerNegativeBandAmplitude p M (-star (v z T)) (star (u z T))
    let c := -(∫ t in 0..T, Matrix.trace
      (schwingerDiracGreenCoincidence (u z) (v z) (a z) β t *
        schwingerDiracSlopePerturbation 1 t))
    HasDerivAt a (a z * c) z := by
  dsimp only
  obtain ⟨f, g, hFG, hDeriv⟩ :=
    schwinger_prepared_terminal_parameter_derivative b k M p T z hT u v hMode hNorm hInit
  let G := schwingerDiracCauchyGreen (u z) (v z) ((f, g), (0, 0))
  have hVar := (schwinger_dirac_cauchy_green (b + z) k M (u z) (v z)
    (hMode z) (hNorm z) ((f, g), (0, 0))).1
  have hTr (t : ℝ) : Matrix.trace (schwingerDiracSlopePerturbation 1 t) = 0 := by
    simp [Matrix.trace, Fin.sum_univ_two, schwingerDiracSlopePerturbation] <;> ring
  have hSource (t : ℝ) :
      f t = schwingerDiracSlopePerturbation 1 t 0 0 * u z t +
        schwingerDiracSlopePerturbation 1 t 0 1 * v z t ∧
      g t = schwingerDiracSlopePerturbation 1 t 1 0 * u z t +
        schwingerDiracSlopePerturbation 1 t 1 1 * v z t := by
    simpa [schwingerDiracSlopePerturbation] using hFG t
  have hx : (G 0).1 = 0 := by simp [G, schwingerDiracCauchyGreen]
  have hy : (G 0).2 = 0 := by simp [G, schwingerDiracCauchyGreen]
  have hVarEq := schwinger_dirac_fixed_row_green_trace_variation (b + z) k M p T
    (u z) (v z) (hMode z) (hNorm z) (schwingerDiracSlopePerturbation 1) hTr f g hSource
    (fun t => (G t).1) (fun t => (G t).2) hVar hx hy hα
  dsimp only at hVarEq
  refine hDeriv.congr_deriv ?_
  exact ((div_eq_iff hα).mp hVarEq).trans (mul_comm _ _)


/-- The fixed-row vacuum-normalized boundary determinant equals the
bulk regularized determinant on the invertible real segment inside
the Neumann disk. The hypothesis on the fixed-row coefficient keeps
the quotient continuous throughout the segment. -/
theorem schwinger_fixed_row_bulk_det_eq_boundary_ratio
    (b k M p T r : ℝ) (hT : 0 < T) (hr : 0 < r)
    (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ w, IsSchwingerDiracMode (b + w) k M (u w) (v w))
    (hNorm : ∀ w t, Complex.normSq (u w t) + Complex.normSq (v w t) = 1)
    (hInit : ∀ w, u w 0 = u 0 0 ∧ v w 0 = v 0 0)
    (A : Lp ℂ 2 (schwingerDiracTimeMeasure T) →L[ℂ] Lp ℂ 2 (schwingerDiracTimeMeasure T))
    (hSquare : (A * A).IsTraceClass) (hrA : r < 1 / (1 + ‖A‖)) :
    let μ := schwingerDiracTimeMeasure T
    let a := fun w => schwingerNegativeBandAmplitude p M (u w T) (v w T)
    let β := fun w => schwingerNegativeBandAmplitude p M (-star (v w T)) (star (u w T))
    let P := schwingerDiracSlopePerturbation 1
    let Q := fun t : ℝ => P (max 0 (min T t))
    let K := schwingerDiracMixedPerturbationKernel (u 0) (v 0) (a 0) (β 0) Q
    let c := -(∫ t in 0..T, Matrix.trace
      (schwingerDiracGreenCoincidence (u 0) (v 0) (a 0) (β 0) t * P t))
    (∀ w ∈ Set.Icc 0 r, a w ≠ 0) →
    (∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * f y ∂μ) →
    ∀ z ∈ Set.Icc 0 r,
      schwingerLocalRegularizedDet A hSquare c (z : ℂ) = a z / a 0 ∧
      schwingerLocalRegularizedDet A hSquare c (z : ℂ) =
        schwingerDiracBoundaryRatioDet p p M T (u z) (v z) (u 0) (v 0) := by
  classical
  dsimp only
  intro hInv hRep z hz
  let a (w : ℝ) := schwingerNegativeBandAmplitude p M (u w T) (v w T)
  let β (w : ℝ) := schwingerNegativeBandAmplitude p M (-star (v w T)) (star (u w T))
  let J (w : ℝ) := schwingerDiracGreenCoincidence (u w) (v w) (a w) (β w)
  let P := schwingerDiracSlopePerturbation 1
  let c (w : ℝ) := -(∫ t in 0..T, Matrix.trace (J w t * P t))
  let F (w : ℝ) := schwingerLocalRegularizedDet A hSquare (c 0) (w : ℂ)
  let R (w : ℝ) := F w / a w
  have hzero : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, hr.le⟩
  have hInit' (x w : ℝ) : u w 0 = u x 0 ∧ v w 0 = v x 0 :=
    ⟨(hInit w).1.trans (hInit x).1.symm, (hInit w).2.trans (hInit x).2.symm⟩
  have haDiff (w : ℝ) (hw : w ∈ Set.Icc 0 r) : HasDerivAt a (a w * c w) w :=
    schwinger_prepared_fixed_row_overlap_derivative b k M p T w hT.le u v hMode hNorm
      (hInit' w) (hInv w hw)
  have hFComplex (w : ℝ) (hw : w ∈ Set.Icc 0 r) (hw0 : w ≠ 0) :
      HasDerivAt (schwingerLocalRegularizedDet A hSquare (c 0))
        (F w * c w) (w : ℂ) := by
    have hRadius : ‖(w : ℂ)‖ < 1 / (1 + ‖A‖) := by
      rw [Complex.norm_of_nonneg hw.1]
      exact hw.2.trans_lt hrA
    have h := schwinger_fixed_row_bulk_log_derivative b k M p T w hT hw0
      (u 0) (v 0) (u w) (v w) (by simpa only [add_zero] using hMode 0) (hMode w)
      (hNorm 0) (hNorm w) (hInit w).1.symm (hInit w).2.symm
      (hInv 0 hzero) (hInv w hw) A hSquare hRadius hRep
    change HasDerivAt (fun z => Complex.exp (c 0 * z + schwingerLocalModifiedFredholmLog A hSquare z))
      (F w * c w) (w : ℂ)
    exact h.cexp
  have hF₀ : HasDerivAt F (c 0) 0 := by
    have h := (schwinger_local_regularized_det_derivative A hSquare (c 0)).2
    have hReal : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 0 :=
      Complex.ofRealCLM.hasDerivAt
    simpa only [Complex.ofReal_zero, F, Function.comp_def, one_smul] using
      h.scomp_of_eq 0 hReal Complex.ofReal_zero.symm
  have hF (w : ℝ) (hw : w ∈ Set.Icc 0 r) (hwn : w ≠ 0) :
      HasDerivAt F (F w * c w) w := by
    have hReal : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 w :=
      Complex.ofRealCLM.hasDerivAt
    simpa only [F, Function.comp_def, one_smul] using
      (hFComplex w hw hwn).scomp w hReal
  have hR (w : ℝ) (hw : w ∈ Set.Ioo 0 r) : HasDerivAt R 0 w := by
    have h := (hF w ⟨hw.1.le, hw.2.le⟩ hw.1.ne').div
      (haDiff w ⟨hw.1.le, hw.2.le⟩) (hInv w ⟨hw.1.le, hw.2.le⟩)
    convert h using 1
    ring
  have hRcont : ContinuousOn R (Set.Icc 0 r) := by
    have hFcont : ContinuousOn F (Set.Icc 0 r) := by
      intro w hw
      by_cases h : w = 0
      · subst w
        exact hF₀.continuousAt.continuousWithinAt
      · exact (hF w hw h).continuousAt.continuousWithinAt
    exact hFcont.div (fun w hw => (haDiff w hw).continuousAt.continuousWithinAt) hInv
  let mid := r / 2
  have hmid : mid ∈ Set.Ioo 0 r := ⟨half_pos hr, half_lt_self hr⟩
  have hConst : EqOn R (fun _ => R mid) (Set.Ioo 0 r) := by
    intro w hw
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) r).isPreconnected
      (fun w hw => (hR w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hR w hw).deriv) hw hmid
  have hClosed : EqOn R (fun _ => R mid) (Set.Icc 0 r) :=
    hConst.of_subset_closure hRcont continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hr.ne])
  have hRz : R z = R 0 := (hClosed hz).trans (hClosed hzero).symm
  have hValue₀ : F 0 = 1 := by
    change schwingerLocalRegularizedDet A hSquare (c 0) ((0 : ℝ) : ℂ) = 1
    rw [Complex.ofReal_zero]
    exact (schwinger_local_regularized_det_derivative A hSquare (c 0)).1
  have hRatio : F z = a z / a 0 := by
    change F z / a z = F 0 / a 0 at hRz
    rw [hValue₀] at hRz
    have h := (div_eq_div_iff (hInv z hz) (hInv 0 hzero)).mp hRz
    exact (eq_div_iff (hInv 0 hzero)).mpr (by simpa only [one_mul] using h)
  refine ⟨hRatio, ?_⟩
  rw [schwinger_dirac_boundary_ratio_det p p M T (u z) (v z) (u 0) (v 0) (hInv 0 hzero)]
  exact hRatio

/-- A nonzero baseline coefficient yields a genuine nonempty
coupling interval for the fixed-row equality. The Hilbert–Schmidt
baseline operator is constructed from the unit-slope Green kernel,
and continuity of the prepared coefficient supplies invertibility
on a sufficiently small closed interval. -/
theorem schwinger_fixed_row_bulk_det_exists_local_interval
    (b k M p T : ℝ) (hT : 0 < T) (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ w, IsSchwingerDiracMode (b + w) k M (u w) (v w))
    (hNorm : ∀ w t, Complex.normSq (u w t) + Complex.normSq (v w t) = 1)
    (hInit : ∀ w, u w 0 = u 0 0 ∧ v w 0 = v 0 0)
    (hα₀ : schwingerNegativeBandAmplitude p M (u 0 T) (v 0 T) ≠ 0) :
    let μ := schwingerDiracTimeMeasure T
    let a := fun w => schwingerNegativeBandAmplitude p M (u w T) (v w T)
    let β := schwingerNegativeBandAmplitude p M (-star (v 0 T)) (star (u 0 T))
    let P := schwingerDiracSlopePerturbation 1
    let Q := fun t : ℝ => P (max 0 (min T t))
    let K := schwingerDiracMixedPerturbationKernel (u 0) (v 0) (a 0) β Q
    let c := -(∫ t in 0..T, Matrix.trace
      (schwingerDiracGreenCoincidence (u 0) (v 0) (a 0) β t * P t))
    ∃ (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (_hA : A.IsHilbertSchmidt)
      (hSquare : (A * A).IsTraceClass) (r : ℝ),
      0 < r ∧ r < 1 / (1 + ‖A‖) ∧
      (∀ w ∈ Set.Icc 0 r, a w ≠ 0) ∧
      (∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
          fun x => ∫ y, K (x, y) * f y ∂μ) ∧
      ∀ z ∈ Set.Icc 0 r, schwingerLocalRegularizedDet A hSquare c (z : ℂ) =
        schwingerDiracBoundaryRatioDet p p M T (u z) (v z) (u 0) (v 0) := by

  classical
  dsimp only
  let ν := volume.restrict (Set.Ioc (0 : ℝ) T)
  let τ : Measure (Fin 2) := Measure.count
  let μ := ν.prod τ
  letI : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  letI : IsFiniteMeasure μ := Measure.prod.instIsFiniteMeasure ν τ
  let α (w : ℝ) := schwingerNegativeBandAmplitude p M (u w T) (v w T)
  let β := schwingerNegativeBandAmplitude p M (-star (v 0 T)) (star (u 0 T))
  let Q (r : ℝ) := schwingerDiracSlopePerturbation 1 (max 0 (min T r))
  let K := schwingerDiracMixedPerturbationKernel (u 0) (v 0) (α 0) β Q
  let C := 2 * (2 + (‖α 0‖ + ‖β‖) / ‖α 0‖) * T
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hQ (i j : Fin 2) : Measurable (fun r => Q r i j) := by
    have hcont : Continuous (fun r : ℝ => ((1 * max 0 (min T r) : ℝ) : ℂ)) := by fun_prop
    fin_cases i <;> fin_cases j
    · exact measurable_const.mul hcont.measurable
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const.mul hcont.measurable
  have hQB (r : ℝ) (i j : Fin 2) : ‖Q r i j‖ ≤ T := by
    have hm : 0 ≤ max 0 (min T r) := le_max_left _ _
    have hM : max 0 (min T r) ≤ T := max_le hT.le (min_le_left _ _)
    have hR : ‖((max 0 (min T r) : ℝ) : ℂ)‖ ≤ T := by
      rw [Complex.norm_of_nonneg hm]
      exact hM
    fin_cases i <;> fin_cases j
    · change ‖-I * ((1 * max 0 (min T r) : ℝ) : ℂ)‖ ≤ T
      simpa only [norm_mul, norm_neg, Complex.norm_I, one_mul] using hR
    · change ‖(0 : ℂ)‖ ≤ T
      simpa only [norm_zero] using hT.le
    · change ‖(0 : ℂ)‖ ≤ T
      simpa only [norm_zero] using hT.le
    · change ‖I * ((1 * max 0 (min T r) : ℝ) : ℂ)‖ ≤ T
      simpa only [norm_mul, Complex.norm_I, one_mul] using hR
  have hu := continuous_iff_continuousAt.mpr fun r => (hMode 0 r).1.continuousAt
  have hv := continuous_iff_continuousAt.mpr fun r => (hMode 0 r).2.continuousAt
  obtain ⟨hK, hKB⟩ := schwinger_fixed_row_green_kernel_bound (u 0) (v 0) hu hv
    (hNorm 0) (α 0) β Q hQ T hT.le hQB
  obtain ⟨A, hA, hRep, _⟩ := schwinger_bounded_kernel_hilbert_schmidt μ K hK C hC hKB
  let hSquare := schwinger_hilbert_schmidt_square_trace_class A hA
  obtain ⟨_, _, _, hDiff⟩ :=
    schwinger_prepared_terminal_parameter_derivative b k M p T 0 hT.le u v hMode hNorm hInit
  have hAc : ContinuousAt α 0 := hDiff.continuousAt
  have hAe : {z : ℝ | α z ≠ 0} ∈ 𝓝 (0 : ℝ) :=
    hAc (isOpen_compl_singleton.mem_nhds hα₀)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hAe
  let R := 1 / (1 + ‖A‖)
  let r := min (ε / 2) (R / 2)
  have hR : 0 < R := div_pos zero_lt_one (by positivity)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hR)
  have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hInv (w : ℝ) (hw : w ∈ Set.Icc 0 r) : α w ≠ 0 := by
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hw.1]
    exact (hw.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  refine ⟨A, hA, hSquare, r, hr, hrR, hInv, hRep, ?_⟩
  intro z hz
  exact (schwinger_fixed_row_bulk_det_eq_boundary_ratio b k M p T r hT hr
    u v hMode hNorm hInit A hSquare hrR hInv hRep z hz).2

end Coelestis.QuantumFieldTheory
