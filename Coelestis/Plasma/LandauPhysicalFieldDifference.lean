import Coelestis.Plasma.LandauWeightedDensity
import Coelestis.Plasma.LandauWeightedField
import Coelestis.Plasma.LandauWeightedEnergyContinuity
import Coelestis.Plasma.NonlinearLandauDampingParent

/-!
# The physical force difference controlled by weighted phase-space energy (PL-16)

Subtract the two velocity densities and their absolutely summable torus
syntheses. The constitutive law changes the force difference into the same
Fourier multiplier applied to the density difference. A weighted velocity
integral and the componentwise Fourier multiplier bound then give the
force estimate needed by the nonlinear Vlasov difference equation.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory CylinderFourier LandauDamping.IndepMV
open CylinderFourier.Internal.TorusBox

/-- Absolutely summable physical force coefficients synthesize a continuous field. -/
theorem landauElectricField_continuous {d : ℕ} {E : (Fin d → ℤ) → Fin d → ℂ}
    (hE : ∀ j, Summable fun k => ‖E k j‖) : Continuous (landauElectricField E) := by
  apply continuous_pi
  intro j
  refine continuous_tsum (u := fun k => ‖E k j‖) (fun k => ?_) (hE j) (fun k x => ?_)
  · unfold posChar
    fun_prop
  · rw [norm_mul, norm_posChar, mul_one]

private theorem force_vector_norm_sq_le_sum {d : ℕ} (v : Fin d → ℂ) :
    ‖v‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 := by
  let S : ℝ := ∑ j : Fin d, ‖v j‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hComponent (j : Fin d) : ‖v j‖ ^ 2 ≤ S :=
    Finset.single_le_sum (f := fun i : Fin d => ‖v i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hNorm : ‖v‖ ≤ Real.sqrt S :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).mpr fun j =>
      Real.le_sqrt_of_sq_le (hComponent j)
  calc
    ‖v‖ ^ 2 ≤ Real.sqrt S ^ 2 := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg S)).2 hNorm
    _ = S := Real.sq_sqrt hS

/-- The squared force-difference norm is controlled by the phase-space energy
at the printed velocity moment threshold. -/
theorem landauPhysicalForceDifference_sqIntegral_le {d K L : ℕ} {T : ℝ} {n0 : ℂ}
    {W : (Fin d → ℤ) → ℂ} {C_W : ℝ} (hCW : 0 ≤ C_W)
    (hW : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * freqNorm k ^ (-2 : ℝ)) (hL : d < 2 * L)
    {f g : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {rhoHat sigmaHat : ℝ → (Fin d → ℤ) → ℂ}
    {Ehat Fhat : ℝ → (Fin d → ℤ) → Fin d → ℂ}
    (hf : IsPhysicalCompetitor W T K L n0 f rhoHat Ehat)
    (hg : IsPhysicalCompetitor W T K L n0 g sigmaHat Fhat)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    (∫ x, ‖landauElectricField (Ehat t) x - landauElectricField (Fhat t) x‖ ^ 2 ∂boxMeasure d) ≤
      ((d : ℝ) * C_W ^ 2 *
        ∫ v : EuclideanSpace ℝ (Fin d), ((velocityBracket v ^ L)⁻¹ : ℝ) ^ 2) *
      ∫ p, ‖landauWeightedState L (fun x v => g t x v - f t x v) p‖ ^ 2 ∂(physicalMeasure d) := by
  classical
  obtain ⟨_, _, _, hClassF, _, hfV, _, hsynF, hsumF, hmulF, hE, _⟩ := hf
  obtain ⟨_, _, _, hClassG, _, hgV, _, hsynG, hsumG, hmulG, hF, _⟩ := hg
  let u : ((Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) → ℂ := fun p => g t p.1 p.2 - f t p.1 p.2
  let mu := boxMeasure d
  let Y := ∫ p, ‖landauWeightedState L (fun x v => g t x v - f t x v) p‖ ^ 2 ∂(physicalMeasure d)
  let A := ∫ v : EuclideanSpace ℝ (Fin d), ((velocityBracket v ^ L)⁻¹ : ℝ) ^ 2
  have hu : Continuous u := ((hClassG.1 t ht).1.continuous.sub (hClassF.1 t ht).1.continuous)
  have hw (p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) :
      ‖landauWeightedState L (fun x v => g t x v - f t x v) p‖ =
        velocityBracket p.2 ^ L * ‖u p‖ := by
    rw [landauWeightedState, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (velocityBracket_pos _).le _)]
  have hI := (landauWeightedDifference_energy_continuous hClassF hClassG).1 t ht
  have hMu : physicalMeasure d = mu.prod volume := by
    rw [physicalMeasure_eq_physProdMeasure, LandauDamping.Limit.physProdMeasure_def]
  rw [hMu] at hI
  simp_rw [hw] at hI
  have hwC : Continuous fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      velocityBracket p.2 ^ L * ‖u p‖ :=
    ((continuous_velocityBracket.pow L).comp continuous_snd).mul hu.norm
  have hM : MemLp (fun p => velocityBracket p.2 ^ L * ‖u p‖) 2 (mu.prod volume) := by
    refine (memLp_two_iff_integrable_sq_norm hwC.aestronglyMeasurable).2 ?_
    refine hI.congr (ae_of_all _ fun p => ?_)
    change (velocityBracket p.2 ^ L * ‖u p‖) ^ 2 =
      ‖velocityBracket p.2 ^ L * ‖u p‖‖ ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (velocityBracket_pos _).le _) (norm_nonneg _))]
  have hD := (landauDensity_sqIntegral_le hL mu hu.aestronglyMeasurable hM).2
  have hD' : (∫ x, ‖∫ v, u (x, v)‖ ^ 2 ∂mu) ≤ A * Y := by
    simpa only [Y, hMu, hw] using hD
  let c (k : Fin d → ℤ) := sigmaHat t k - rhoHat t k
  have hc : Summable fun k => ‖c k‖ :=
    (hsumG t ht |>.add (hsumF t ht)).of_nonneg_of_le (fun _ => norm_nonneg _) fun k =>
      norm_sub_le _ _
  have hSyn : IsTorusSynthesis c (fun x => ∫ v, u (x, v)) := by
    intro x
    change (∫ v, g t x v - f t x v) = _
    have hSG : Summable (fun k => sigmaHat t k * posChar k x) := by
      apply Summable.of_norm
      simpa only [norm_mul, norm_posChar, mul_one] using hsumG t ht
    have hSF : Summable (fun k => rhoHat t k * posChar k x) := by
      apply Summable.of_norm
      simpa only [norm_mul, norm_posChar, mul_one] using hsumF t ht
    have hSynG : (∫ v, g t x v) = ∑' k, sigmaHat t k * posChar k x := hsynG t x
    have hSynF : (∫ v, f t x v) = ∑' k, rhoHat t k * posChar k x := hsynF t x
    rw [integral_sub (hgV t ht x) (hfV t ht x), hSynG, hSynF, ← hSG.tsum_sub hSF]
    exact tsum_congr fun k => (sub_mul _ _ _).symm
  let delta (x : Fin d → ℝ) := landauElectricField (Ehat t) x - landauElectricField (Fhat t) x
  have hDeltaCont : Continuous delta :=
    (landauElectricField_continuous (hE t ht)).sub (landauElectricField_continuous (hF t ht))
  have hComp (j : Fin d) : (∫ x, ‖delta x j‖ ^ 2 ∂mu) ≤ C_W ^ 2 * (A * Y) := by
    have hEq (x : Fin d → ℝ) : -delta x j =
        ∑' k : Fin d → ℤ, Complex.I * ((k j : ℝ) : ℂ) * W k * c k * posChar k x := by
      change -(landauElectricField (Ehat t) x j - landauElectricField (Fhat t) x j) = _
      rw [neg_sub, landauElectricField, landauElectricField, ← Summable.tsum_sub]
      · refine tsum_congr fun k => ?_
        simp only [hmulF, hmulG, c, mul_sub, sub_mul]
      · apply Summable.of_norm
        simpa only [norm_mul, norm_posChar, mul_one] using hF t ht j
      · apply Summable.of_norm
        simpa only [norm_mul, norm_posChar, mul_one] using hE t ht j
    have hnorm (x : Fin d → ℝ) :
        ‖delta x j‖ = ‖∑' k : Fin d → ℤ, Complex.I * ((k j : ℝ) : ℂ) * W k * c k * posChar k x‖ :=
      (norm_neg _).symm.trans (congrArg norm (hEq x))
    simp_rw [hnorm]
    exact (landauField_sqIntegral_le hCW hW hSyn hc j).trans
      (mul_le_mul_of_nonneg_left hD' (sq_nonneg _))
  have hPoint (x : Fin d → ℝ) : ‖delta x‖ ^ 2 ≤ ∑ j, ‖delta x j‖ ^ 2 :=
    force_vector_norm_sq_le_sum (delta x)
  have hIntCont (U : (Fin d → ℝ) → ℝ) (hU : Continuous U) : Integrable U mu := by
    change Integrable U (boxMeasure d)
    rw [boxMeasure_eq_volume_restrict_periodicBox]
    exact hU.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hIntComp (j : Fin d) : Integrable (fun x => ‖delta x j‖ ^ 2) mu :=
    hIntCont _ (((continuous_apply j).comp hDeltaCont).norm.pow 2)
  have hInt : Integrable (fun x => ‖delta x‖ ^ 2) mu := hIntCont _ (hDeltaCont.norm.pow 2)
  calc
    _ ≤ ∫ x, ∑ j, ‖delta x j‖ ^ 2 ∂mu :=
      integral_mono hInt (integrable_finsetSum _ fun j _ => hIntComp j) hPoint
    _ = ∑ j, ∫ x, ‖delta x j‖ ^ 2 ∂mu :=
      integral_finsetSum _ fun j _ => hIntComp j
    _ ≤ ∑ _ : Fin d, C_W ^ 2 * (A * Y) :=
      Finset.sum_le_sum fun j _ => hComp j
    _ = _ := by simp [A, Y]; ring

end Coelestis.Plasma
