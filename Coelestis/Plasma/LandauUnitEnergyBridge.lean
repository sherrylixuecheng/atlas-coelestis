import Coelestis.Plasma.LandauPhaseScaling
import Coelestis.Plasma.LandauVelocityCutoffs
import Coelestis.Plasma.LandauPhysicalFieldDifference

/-!
# Passing physical energies to the unit Vlasov cell (PL-16)

In unit-period coordinates the velocity bracket is pulled back by the
velocity dilation. The phase-space difference energy acquires two Jacobian
factors, while the force-square integral acquires one Jacobian factor and
the square of the inverse force dilation.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory CylinderFourier LandauDamping.IndepMV
open CylinderFourier.Internal.TorusBox
open scoped ENNReal

theorem landauPhysicalPhase_continuous {d : ℕ} :
    Continuous (landauPhysicalPhase (d := d)) := by
  have hx : Continuous (fun p : VlasovPhaseSpace d => (2 * Real.pi) • p.1) :=
    ((continuous_const : Continuous fun _ : VlasovPhaseSpace d => 2 * Real.pi).smul continuous_fst)
  have hv : Continuous (fun p : VlasovPhaseSpace d => (2 * Real.pi) • p.2) :=
    ((continuous_const : Continuous fun _ : VlasovPhaseSpace d => 2 * Real.pi).smul continuous_snd)
  exact hx.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hv)

theorem landauUnitVelocityWeight_eq_bracket {d L : ℕ} (v : Fin d → ℝ) :
    landauUnitVelocityWeight (2 * Real.pi) L v =
      velocityBracket (landauPhysicalPhase (0, v)).2 ^ L := by
  rw [landauUnitVelocityWeight, velocityBracket_eq_sqrt, EuclideanSpace.norm_sq_eq]
  simp only [landauPhysicalPhase, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs]

theorem landauUnitDensity_contDiffOn {d K L : ℕ} {T : ℝ} {n0 : ℂ} {W : (Fin d → ℤ) → ℂ}
    {u : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {rhoHat : ℝ → (Fin d → ℤ) → ℂ} {Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ}
    (hu : IsPhysicalCompetitor W T K L n0 u rhoHat Ehat) :
    ContDiffOn ℝ 1 (Function.uncurry (landauUnitDensity u))
      (Set.Ioo 0 T ×ˢ (Set.univ : Set (VlasovPhaseSpace d))) := by
  let r : ℝ := 2 * Real.pi
  let X := Fin d → ℝ
  let V := EuclideanSpace ℝ (Fin d)
  let A : X →L[ℝ] V :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  let S : ℝ × VlasovPhaseSpace d → ℝ × X × V :=
    fun p => (p.1, r • p.2.1, A (r • p.2.2))
  have hS : ContDiff ℝ 1 S :=
    contDiff_fst.prodMk
      (((contDiff_fst.comp contDiff_snd).const_smul r).prodMk
        (A.contDiff.comp ((contDiff_snd.comp contDiff_snd).const_smul r)))
  exact Complex.reCLM.contDiff.comp_contDiffOn
    (hu.2.1.comp hS.contDiffOn fun p hp => ⟨⟨hp.1.1.le, hp.1.2⟩, Set.mem_univ _⟩)

theorem landauUnitDensity_periodic {d K L : ℕ} {T : ℝ} {n0 : ℂ} {W : (Fin d → ℤ) → ℂ}
    {u : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {rhoHat : ℝ → (Fin d → ℤ) → ℂ} {Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ}
    (hu : IsPhysicalCompetitor W T K L n0 u rhoHat Ehat)
    (t : ℝ) (x v : Fin d → ℝ) (i : Fin d) :
    landauUnitDensity u t (x + Pi.single i 1, v) = landauUnitDensity u t (x, v) := by
  have hX : (2 * Real.pi) • (x + Pi.single i 1) =
      Function.update ((2 * Real.pi) • x) i (((2 * Real.pi) • x) i + 2 * Real.pi) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    · simp [Pi.single_apply, Function.update_of_ne h, h]
  unfold landauUnitDensity landauPhysicalPhase
  rw [hX, hu.1]

private theorem norm_sub_re_eq_abs_of_star {z w : ℂ}
    (hz : starRingEnd ℂ z = z) (hw : starRingEnd ℂ w = w) :
    ‖z - w‖ = |z.re - w.re| := by
  have hIm (a : ℂ) (ha : starRingEnd ℂ a = a) : a.im = 0 := by
    have h := congrArg Complex.im ha
    change (star a).im = a.im at h
    rw [Complex.star_def, Complex.conj_im] at h
    linarith
  have hRe (a : ℂ) (ha : starRingEnd ℂ a = a) : ((a.re : ℝ) : ℂ) = a :=
    Complex.ext (by simp) (by simp [hIm a ha])
  rw [← hRe z hz, ← hRe w hw]
  simp only [Complex.ofReal_re, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The real unit-coordinate energy has the same integrability and strong
time continuity as the physical complex energy, with the exact Jacobian. -/
theorem landauUnitDifference_energy {d K L : ℕ} {T : ℝ} {n0 : ℂ}
    {W : (Fin d → ℤ) → ℂ}
    {f g : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {rhoHat sigmaHat : ℝ → (Fin d → ℤ) → ℂ}
    {Ehat Fhat : ℝ → (Fin d → ℤ) → Fin d → ℂ}
    (hf : IsPhysicalCompetitor W T K L n0 f rhoHat Ehat)
    (hg : IsPhysicalCompetitor W T K L n0 g sigmaHat Fhat) :
    let omega := landauUnitVelocityWeight (2 * Real.pi) L
    let Y (t : ℝ) := ∫ z, (omega z.2 * |landauUnitDensity g t z - landauUnitDensity f t z|) ^ 2
      ∂(vlasovTorusMeasure d)
    (∀ t ∈ Set.Icc 0 T, Integrable
      (fun z => (omega z.2 * |landauUnitDensity g t z - landauUnitDensity f t z|) ^ 2)
      (vlasovTorusMeasure d)) ∧
    ContinuousOn Y (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      Y t = (((2 * Real.pi) ^ d : ℝ)⁻¹) ^ 2 *
        ∫ p, ‖landauWeightedState L (fun x v => g t x v - f t x v) p‖ ^ 2 ∂(physicalMeasure d) := by
  intro omega Y
  obtain ⟨_, _, hRealF, hClassF, _⟩ := hf
  obtain ⟨_, _, hRealG, hClassG, _⟩ := hg
  obtain ⟨hInt, hC⟩ := landauWeightedDifference_energy_continuous hClassF hClassG
  let P := landauPhysicalPhase (d := d)
  let mu := vlasovTorusMeasure d
  let J : ℝ := (((2 * Real.pi) ^ d : ℝ)⁻¹)
  let H (t : ℝ) (p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) :=
    ‖landauWeightedState L (fun x v => g t x v - f t x v) p‖ ^ 2
  have hJ : 0 < J := inv_pos.mpr (pow_pos Real.two_pi_pos _)
  have hMap : Measure.map P mu = ENNReal.ofReal J ^ 2 • physicalMeasure d :=
    landauPhysicalPhase_map_measure d
  have hPoint (t : ℝ) (z : VlasovPhaseSpace d) :
      (omega z.2 * |landauUnitDensity g t z - landauUnitDensity f t z|) ^ 2 = H t (P z) := by
    rw [show omega z.2 = velocityBracket (P z).2 ^ L from landauUnitVelocityWeight_eq_bracket z.2]
    unfold H landauWeightedState landauUnitDensity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (velocityBracket_pos _).le _)]
    rw [norm_sub_re_eq_abs_of_star (hRealG t _ _) (hRealF t _ _)]
  have hMapInt (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Integrable (H t) (Measure.map P mu) := by
    rw [hMap]
    exact (hInt t ht).smul_measure (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hMeas : Measurable P := landauPhysicalPhase_continuous.measurable
  have hY (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Y t = J ^ 2 * ∫ p, H t p ∂(physicalMeasure d) := by
    calc
      _ = ∫ z, H t (P z) ∂mu := integral_congr_ae (ae_of_all _ (hPoint t))
      _ = ∫ p, H t p ∂Measure.map P mu :=
        (integral_map hMeas.aemeasurable (hMapInt t ht).aestronglyMeasurable).symm
      _ = _ := by
        rw [hMap, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal hJ.le, smul_eq_mul]
  refine ⟨?_, (continuousOn_const.mul hC).congr (fun t ht => hY t ht), hY⟩
  intro t ht
  exact ((hMapInt t ht).comp_aemeasurable hMeas.aemeasurable).congr
    (ae_of_all _ fun z => (hPoint t z).symm)

/-- A continuous field at a time of absolutely summable Fourier coefficients. -/
theorem landauUnitField_continuous {d : ℕ} {Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ}
    (t : ℝ) (hE : ∀ j, Summable fun k => ‖Ehat t k j‖) :
    Continuous (landauUnitField Ehat t) := by
  apply continuous_pi
  intro j
  have hC := (continuous_apply j).comp (landauElectricField_continuous hE)
  have hX : Continuous (fun x : Fin d → ℝ => (2 * Real.pi) • x) :=
    ((continuous_const : Continuous fun _ : Fin d → ℝ => 2 * Real.pi).smul continuous_id)
  exact (Complex.continuous_re.comp (hC.comp hX)).div_const (2 * Real.pi)

/-- The unit-coordinate force difference is controlled by the unit-coordinate difference
energy. The comparison constant is independent of the compared solutions. -/
theorem landauUnitForceDifference_sqIntegral_le {d K L : ℕ} {T : ℝ} {n0 : ℂ}
    {W : (Fin d → ℤ) → ℂ} {C_W : ℝ} (hCW : 0 ≤ C_W)
    (hW : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * freqNorm k ^ (-2 : ℝ)) (hL : d < 2 * L)
    {f g : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {rhoHat sigmaHat : ℝ → (Fin d → ℤ) → ℂ}
    {Ehat Fhat : ℝ → (Fin d → ℤ) → Fin d → ℂ}
    (hf : IsPhysicalCompetitor W T K L n0 f rhoHat Ehat)
    (hg : IsPhysicalCompetitor W T K L n0 g sigmaHat Fhat) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T,
      (∫ x in vlasovCell d, ‖landauUnitField Ehat t x - landauUnitField Fhat t x‖ ^ 2) ≤
        B * ∫ z, (landauUnitVelocityWeight (2 * Real.pi) L z.2 *
          |landauUnitDensity g t z - landauUnitDensity f t z|) ^ 2 ∂(vlasovTorusMeasure d) := by
  classical
  let r : ℝ := 2 * Real.pi
  let J : ℝ := (r ^ d)⁻¹
  let nu := (volume : Measure (Fin d → ℝ)).restrict (vlasovCell d)
  let U : ℝ := (d : ℝ) * C_W ^ 2 *
    ∫ v : EuclideanSpace ℝ (Fin d), ((velocityBracket v ^ L)⁻¹ : ℝ) ^ 2
  have hr : 0 < r := Real.two_pi_pos
  have hJ : 0 < J := inv_pos.mpr (pow_pos hr _)
  have hU : 0 ≤ U := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨r⁻¹ ^ 2 * J⁻¹ * U, by positivity, ?_⟩
  intro t ht
  have hE := hf.2.2.2.2.2.2.2.2.2.2.1 t ht
  have hF := hg.2.2.2.2.2.2.2.2.2.2.1 t ht
  let D (x : Fin d → ℝ) := landauElectricField (Ehat t) x - landauElectricField (Fhat t) x
  let D₁ (x : Fin d → ℝ) := landauUnitField Ehat t x - landauUnitField Fhat t x
  let Xs : (Fin d → ℝ) → (Fin d → ℝ) := fun x => r • x
  have hX : Continuous Xs :=
    ((continuous_const : Continuous fun _ : Fin d → ℝ => r).smul continuous_id)
  have hD : Continuous D := (landauElectricField_continuous hE).sub (landauElectricField_continuous hF)
  have hD₁ : Continuous D₁ := (landauUnitField_continuous t hE).sub (landauUnitField_continuous t hF)
  have hLe (x : Fin d → ℝ) : ‖D₁ x‖ ≤ r⁻¹ * ‖D (Xs x)‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _))).mpr
    intro j
    change |(landauElectricField (Ehat t) (Xs x) j).re / r -
        (landauElectricField (Fhat t) (Xs x) j).re / r| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hr, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((show |(D (Xs x) j).re| ≤ ‖D (Xs x) j‖ from Complex.abs_re_le_norm _).trans
        (norm_le_pi_norm (D (Xs x)) j)) (inv_nonneg.mpr hr.le)
  have hInt (u : (Fin d → ℝ) → ℝ) (hu : Continuous u) : Integrable u nu :=
    hu.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hIntLe : (∫ x, ‖D₁ x‖ ^ 2 ∂nu) ≤ ∫ x, r⁻¹ ^ 2 * ‖D (Xs x)‖ ^ 2 ∂nu := by
    refine integral_mono (hInt _ (hD₁.norm.pow 2))
      (hInt _ (continuous_const.mul ((hD.comp hX).norm.pow 2))) fun x => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hLe x) 2
  have hMap : Measure.map Xs nu = ENNReal.ofReal J • boxMeasure d :=
    (landauPhysicalPhase_map_marginals d).1
  have hTrans : (∫ x, r⁻¹ ^ 2 * ‖D (Xs x)‖ ^ 2 ∂nu) =
      r⁻¹ ^ 2 * (J * ∫ x, ‖D x‖ ^ 2 ∂boxMeasure d) := by
    rw [integral_const_mul]
    congr 1
    calc
      _ = ∫ x, ‖D x‖ ^ 2 ∂Measure.map Xs nu :=
        (integral_map (f := fun x => ‖D x‖ ^ 2) hX.measurable.aemeasurable
          (hD.norm.pow 2).aestronglyMeasurable).symm
      _ = _ := by
        rw [hMap, integral_smul_measure, ENNReal.toReal_ofReal hJ.le, smul_eq_mul]
  change (∫ x, ‖D₁ x‖ ^ 2 ∂nu) ≤ _
  rw [hTrans] at hIntLe
  refine hIntLe.trans ?_
  have hPhysical := landauPhysicalForceDifference_sqIntegral_le hCW hW hL hf hg t ht
  have hEnergy :
      (∫ z, (landauUnitVelocityWeight (2 * Real.pi) L z.2 *
        |landauUnitDensity g t z - landauUnitDensity f t z|) ^ 2 ∂(vlasovTorusMeasure d)) =
      J ^ 2 * ∫ p, ‖landauWeightedState L (fun x v => g t x v - f t x v) p‖ ^ 2
        ∂(physicalMeasure d) := (landauUnitDifference_energy hf hg).2.2 t ht
  rw [hEnergy]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hPhysical hJ.le) (sq_nonneg _)).trans_eq ?_
  change r⁻¹ ^ 2 * (J * (U * _)) = (r⁻¹ ^ 2 * J⁻¹ * U) * (J ^ 2 * _)
  field_simp [hJ.ne', hr.ne']
  <;> ring


end Coelestis.Plasma
