import Coelestis.Plasma.VlasovCoulombFarField
import Coelestis.Plasma.VlasovSpatialMomentInterpolation

/-!
# PL-111 · Whole-space Coulomb field from an integrable density in Lᵖ

For a signed density with finite absolute mass and real exponent p > 3,
Hölder on a near ball uses the exact q-power integral of the inverse-square
kernel. Outside the ball, the inverse-square bound uses only absolute mass.
Translation and reflection give absolute convergence and a uniform bound
at every center for the actual unnormalized Coulomb integral.

For a nonnegative bounded phase-space profile, a finite velocity moment of
integer order m > 6 gives p = (m+3)/3 for its spatial density. These are
fixed-time estimates. Kinetic time propagation and global existence
require further results. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Metric Set Filter

/-- The exact q-power integral of the Coulomb kernel norm on a three-dimensional ball. -/
theorem vlasov_coulomb_kernel_ball_rpow (R q : ℝ) (hR : 0 < R) (hq : q < 3 / 2) :
    IntegrableOn (fun v : VlasovVelocity3 => ‖vlasovCoulombKernel v‖ ^ q) (ball 0 R) ∧
      (∫ v : VlasovVelocity3 in ball 0 R, ‖vlasovCoulombKernel v‖ ^ q) =
        4 * Real.pi * (R ^ (3 - 2 * q) / (3 - 2 * q)) := by
  let f : ℝ → ℝ := fun s => s ^ (-(2 * q))
  have hKernel v : ‖vlasovCoulombKernel v‖ ^ q = f ‖v‖ := by
    rw [vlasov_coulomb_kernel_norm, Real.inv_rpow (by positivity)]
    dsimp [f]
    rw [Real.rpow_neg (norm_nonneg v), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg v)]
    norm_num
  simp_rw [hKernel]
  have hFin : Module.finrank ℝ VlasovVelocity3 = 3 := by simp [VlasovVelocity3]
  have hRadial (s : ℝ) (hs : 0 < s) : s ^ (3 - 1 : ℕ) * f s = s ^ (2 - 2 * q) := by
    dsimp [f]
    rw [← Real.rpow_ofNat, ← Real.rpow_add hs]
    congr 1
  have hExp : (-1 : ℝ) < 2 - 2 * q := by linarith
  constructor
  · apply (integrableOn_fun_norm_addHaar (volume : Measure VlasovVelocity3) (f := f)).mpr
    rw [hFin]
    refine (integrableOn_congr_fun (fun s hs => ?_) measurableSet_Ioo).mpr
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hExp))
    simpa [smul_eq_mul] using hRadial s hs.1
  · rw [← integral_indicator measurableSet_ball]
    have hIndicator : (ball (0 : VlasovVelocity3) R).indicator (fun v => f ‖v‖) =
        fun v => (Iio R).indicator f ‖v‖ := by
      funext v
      simp [indicator]
    rw [hIndicator, integral_fun_norm_addHaar (volume : Measure VlasovVelocity3), hFin]
    have hRadialIntegral :
        (∫ s in Ioi (0 : ℝ), s ^ (3 - 1) • (Iio R).indicator f s) =
          R ^ (3 - 2 * q) / (3 - 2 * q) := by
      calc
        _ = ∫ s in Ioi (0 : ℝ), (Ioo 0 R).indicator (fun s => s ^ (2 - 2 * q)) s := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro s hs
          by_cases hsr : s < R
          · simpa [indicator, hsr, show 0 < s from hs] using hRadial s hs
          · simp [indicator, hsr]
        _ = _ := by
          rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
            integral_rpow (Or.inl hExp)]
          rw [show 2 - 2 * q + 1 = 3 - 2 * q by ring, Real.zero_rpow (by linarith : 3 - 2 * q ≠ 0),
            sub_zero]
    rw [hRadialIntegral]
    norm_num [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 from by positivity), nsmul_eq_mul,
      smul_eq_mul] <;> ring

private theorem vlasov_coulomb_field_lp_centered (ρ : VlasovVelocity3 → ℝ) (p q R : ℝ)
    (hpq : p.HolderConjugate q) (hq : q < 3 / 2) (hR : 0 < R)
    (hMass : Integrable ρ) (hLp : MemLp ρ (ENNReal.ofReal p)) :
    Integrable (fun z => ρ z • vlasovCoulombKernel z) ∧
      ‖∫ z, ρ z • vlasovCoulombKernel z‖ ≤
        (∫ z, ‖ρ z‖ ^ p) ^ (1 / p) *
          (4 * Real.pi * (R ^ (3 - 2 * q) / (3 - 2 * q))) ^ (1 / q) +
        (∫ z, ‖ρ z‖) / R ^ 2 := by
  let S := ball (0 : VlasovVelocity3) R
  let w : VlasovVelocity3 → ℝ := fun z => ‖vlasovCoulombKernel z‖
  let g : VlasovVelocity3 → VlasovVelocity3 := fun z => ρ z • vlasovCoulombKernel z
  have hS : MeasurableSet S := measurableSet_ball
  have hKernel : Measurable vlasovCoulombKernel := by
    unfold vlasovCoulombKernel
    fun_prop
  have hMeas : AEStronglyMeasurable g volume :=
    (hMass.aestronglyMeasurable.aemeasurable.smul hKernel.aemeasurable).aestronglyMeasurable
  have hNorm (z : VlasovVelocity3) : ‖g z‖ = ‖ρ z‖ * w z := norm_smul _ _
  have hFar : ∀ z ∈ Sᶜ, w z ≤ (R ^ 2)⁻¹ := by
    intro z hz
    have hRadius : R ≤ ‖z‖ := le_of_not_gt (by simpa [S, mem_ball_zero_iff] using hz)
    exact (vlasov_coulomb_kernel_norm z).trans_le
      (inv_anti₀ (pow_pos hR _) (pow_le_pow_left₀ hR.le hRadius _))
  obtain ⟨hPower, hIntegral⟩ := vlasov_coulomb_kernel_ball_rpow R q hR hq
  have hW : MemLp w (ENNReal.ofReal q) (volume.restrict S) := by
    apply (integrable_norm_rpow_iff hKernel.norm.aestronglyMeasurable
      (by simp [hpq.symm.pos]) (by simp)).mp
    simpa only [IntegrableOn, S, ENNReal.toReal_ofReal hpq.symm.pos.le, w,
      Real.norm_of_nonneg (norm_nonneg _)]
      using hPower
  have hρS := hLp.mono_measure (ν := volume.restrict S) Measure.restrict_le_self
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  have hFieldNear : IntegrableOn g S := by
    apply (hρS.norm.integrable_mul hW).mono' (hMeas.mono_measure Measure.restrict_le_self)
    exact ae_of_all _ fun z => (hNorm z).le
  have hFieldFar : IntegrableOn g Sᶜ :=
    ((hMass.norm.mul_const ((R ^ 2)⁻¹)).integrableOn).mono'
      (hMeas.mono_measure Measure.restrict_le_self) (by
        filter_upwards [ae_restrict_mem (μ := volume) hS.compl] with z hz
        rw [hNorm]
        exact mul_le_mul_of_nonneg_left (hFar z hz) (norm_nonneg _))
  have hField : Integrable g := by
    rw [← integrableOn_univ, ← union_compl_self S, integrableOn_union]
    exact ⟨hFieldNear, hFieldFar⟩
  have hDensityPower : Integrable (fun z => ‖ρ z‖ ^ p) := by
    simpa [ENNReal.toReal_ofReal hpq.pos.le] using
      hLp.integrable_norm_rpow (by simp [hpq.pos]) (by simp)
  have hNearBound : (∫ z in S, ‖g z‖) ≤
      (∫ z, ‖ρ z‖ ^ p) ^ (1 / p) *
        (4 * Real.pi * (R ^ (3 - 2 * q) / (3 - 2 * q))) ^ (1 / q) := by
    calc
      _ ≤ (∫ z in S, ‖ρ z‖ ^ p) ^ (1 / p) * (∫ z in S, w z ^ q) ^ (1 / q) := by
        simp_rw [hNorm]
        exact integral_mul_le_Lp_mul_Lq_of_nonneg hpq
          (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) hρS.norm hW
      _ ≤ _ := by
        change (∫ z in S, w z ^ q) = 4 * Real.pi * (R ^ (3 - 2 * q) / (3 - 2 * q)) at hIntegral
        rw [hIntegral]
        have hExponent : 0 < 3 - 2 * q := by linarith
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _))
            (setIntegral_le_integral hDensityPower (ae_of_all _ fun _ => by positivity))
            (one_div_nonneg.mpr hpq.pos.le))
          (by positivity)
  have hFarBound : (∫ z in Sᶜ, ‖g z‖) ≤ (∫ z, ‖ρ z‖) / R ^ 2 := by
    calc
      _ ≤ ∫ z in Sᶜ, ‖ρ z‖ * (R ^ 2)⁻¹ :=
        setIntegral_mono_on hFieldFar.norm (hMass.norm.mul_const _).integrableOn hS.compl
          (fun z hz => (hNorm z).trans_le (mul_le_mul_of_nonneg_left (hFar z hz) (norm_nonneg _)))
      _ = (∫ z in Sᶜ, ‖ρ z‖) / R ^ 2 := by rw [integral_mul_const, div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right
        (setIntegral_le_integral hMass.norm (ae_of_all _ fun _ => norm_nonneg _)) (sq_nonneg R)
  refine ⟨hField, (norm_integral_le_integral_norm g).trans ?_⟩
  rw [← integral_add_compl hS hField.norm]
  exact add_le_add hNearBound hFarBound

/-- Finite absolute mass and a spatial Lᵖ norm, p > 3, bound the actual Coulomb field everywhere. -/
theorem vlasov_coulomb_field_lp (ρ : VlasovVelocity3 → ℝ) (x : VlasovVelocity3) (p R : ℝ)
    (hp : 3 < p) (hR : 0 < R) (hMass : Integrable ρ) (hLp : MemLp ρ (ENNReal.ofReal p)) :
    let q := Real.conjExponent p
    Integrable (fun y => ρ y • vlasovCoulombKernel (x - y)) ∧
      ‖vlasovCoulombFieldOfDensity ρ x‖ ≤
        (∫ y, ‖ρ y‖ ^ p) ^ (1 / p) *
          (4 * Real.pi * (R ^ (3 - 2 * q) / (3 - 2 * q))) ^ (1 / q) +
        (∫ y, ‖ρ y‖) / R ^ 2 := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  have hq : q < 3 / 2 := (div_lt_iff₀ (by linarith : 0 < p - 1)).mpr (by linarith)
  let ρ₀ : VlasovVelocity3 → ℝ := fun z => ρ (x - z)
  have hT := (volume : Measure VlasovVelocity3).measurePreserving_sub_left x
  obtain ⟨hInt, hBound⟩ := vlasov_coulomb_field_lp_centered ρ₀ p q R hpq hq hR
    (hT.integrable_comp_of_integrable hMass) (hLp.comp_measurePreserving hT)
  have hOriginal : Integrable (fun y => ρ y • vlasovCoulombKernel (x - y)) := by
    simpa [Function.comp_def, ρ₀, sub_sub_cancel] using hT.integrable_comp_of_integrable hInt
  have hField : (∫ z, ρ₀ z • vlasovCoulombKernel z) = vlasovCoulombFieldOfDensity ρ x := by
    unfold vlasovCoulombFieldOfDensity
    rw [← integral_sub_left_eq_self (fun y => ρ y • vlasovCoulombKernel (x - y)) volume x]
    simp [ρ₀, sub_sub_cancel]
  rw [hField] at hBound
  exact ⟨hOriginal, by
    simpa only [ρ₀, integral_sub_left_eq_self (fun y => ‖ρ y‖ ^ p) volume x,
      integral_sub_left_eq_self (fun y => ‖ρ y‖) volume x] using hBound⟩

/-- A bounded phase-space slice with finite mass and a velocity moment m > 6 yields a bounded force. -/
theorem vlasov_coulomb_field_of_velocity_moment
    (f : VlasovVelocity3 → VlasovVelocity3 → ℝ) (M : ℝ) (m : ℕ)
    (hM : 0 < M) (hm : 6 < m) (hf : ∀ x v, 0 ≤ f x v ∧ f x v ≤ M)
    (hMass : Integrable (fun z : VlasovVelocity3 × VlasovVelocity3 => f z.1 z.2)
      (volume.prod volume))
    (hMoment : Integrable (fun z : VlasovVelocity3 × VlasovVelocity3 => ‖z.2‖ ^ m * f z.1 z.2)
      (volume.prod volume)) (x : VlasovVelocity3) :
    let ρ : VlasovVelocity3 → ℝ := fun y => ∫ v, f y v
    let J : VlasovVelocity3 → ℝ := fun y => ∫ v, ‖v‖ ^ m * f y v
    let p := ((m : ℝ) + 3) / 3
    let q := Real.conjExponent p
    let A := (4 * Real.pi / 3) * M
    Integrable (fun y => ρ y • vlasovCoulombKernel (x - y)) ∧
      ‖vlasovCoulombFieldOfDensity ρ x‖ ≤
        (((2 * A) ^ p / A) * (∫ y, J y)) ^ (1 / p) *
          (4 * Real.pi / (3 - 2 * q)) ^ (1 / q) + ∫ y, ρ y := by
  let ρ : VlasovVelocity3 → ℝ := fun y => ∫ v, f y v
  let J : VlasovVelocity3 → ℝ := fun y => ∫ v, ‖v‖ ^ m * f y v
  let p := ((m : ℝ) + 3) / 3
  let q := Real.conjExponent p
  let A := (4 * Real.pi / 3) * M
  let C := (2 * A) ^ p / A
  change Integrable (fun y => ρ y • vlasovCoulombKernel (x - y)) ∧
    ‖vlasovCoulombFieldOfDensity ρ x‖ ≤
      (C * ∫ y, J y) ^ (1 / p) * (4 * Real.pi / (3 - 2 * q)) ^ (1 / q) + ∫ y, ρ y
  have hA : 0 < A := by dsimp [A]; positivity
  have hp : 3 < p := by
    have hmReal : (6 : ℝ) < m := by exact_mod_cast hm
    dsimp [p]
    linarith
  have hq : q < 3 / 2 := (div_lt_iff₀ (by linarith : 0 < p - 1)).mpr (by linarith)
  have hρ : Integrable ρ := hMass.integral_prod_left
  have hJ : Integrable J := hMoment.integral_prod_left
  have hρNonneg (y : VlasovVelocity3) : 0 ≤ ρ y := integral_nonneg (fun v => (hf y v).1)
  have hJNonneg (y : VlasovVelocity3) : 0 ≤ J y :=
    integral_nonneg (fun v => mul_nonneg (pow_nonneg (norm_nonneg _) _) (hf y v).1)
  have hBound : ∀ᵐ y ∂(volume : Measure VlasovVelocity3), ρ y ^ p ≤ C * J y := by
    filter_upwards [hMass.prod_right_ae, hMoment.prod_right_ae] with y hyMass hyMoment
    rcases (hJNonneg y).eq_or_lt with hZero | hPos
    · have hWeightedZero : (fun v => ‖v‖ ^ m * f y v) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun v =>
          mul_nonneg (pow_nonneg (norm_nonneg _) _) (hf y v).1) hyMoment).mp hZero.symm
      have hSliceZero : f y =ᵐ[volume] 0 := by
        filter_upwards [hWeightedZero, (volume : Measure VlasovVelocity3).ae_ne 0] with v hv hv0
        exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero m (norm_pos_iff.mpr hv0).ne')
      have hDensityZero : ρ y = 0 := by
        simpa [ρ] using integral_congr_ae hSliceZero
      simp only [← hZero, hDensityZero, Real.zero_rpow (by linarith : p ≠ 0), mul_zero, le_refl]
    · have hPoint := vlasov_density_power_le_local_moment (f y) M m hM
        (fun v => (hf y v).1) (fun v => (hf y v).2) hyMass hyMoment hPos
      rw [mul_assoc (2 : ℝ) (4 * Real.pi / 3) M] at hPoint
      change ρ y ^ p ≤ (2 * A) ^ p * (J y / A) at hPoint
      simpa only [C, div_mul_eq_mul_div, mul_div_assoc] using hPoint
  obtain ⟨hPower, hIntegral⟩ := vlasov_spatial_density_power_integral volume ρ J p C
    (by dsimp [C]; positivity) hJ (hρ.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
    (ae_of_all _ hρNonneg) hBound
  have hNorm (y : VlasovVelocity3) : ‖ρ y‖ = ρ y := Real.norm_of_nonneg (hρNonneg y)
  have hpPos : 0 < p := by linarith
  have hLp : MemLp ρ (ENNReal.ofReal p) := by
    apply (integrable_norm_rpow_iff hρ.aestronglyMeasurable
      (by simp [hpPos]) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hpPos.le, hNorm] using hPower
  obtain ⟨hField, hFieldBound⟩ := vlasov_coulomb_field_lp ρ x p 1 hp one_pos hρ hLp
  simp only [hNorm, Real.one_rpow, one_pow, div_one, mul_one_div] at hFieldBound
  have hExponent : 0 < 3 - 2 * q := by linarith
  have hPowerBound : (∫ y, ρ y ^ p) ^ (1 / p) ≤ (C * ∫ y, J y) ^ (1 / p) :=
    Real.rpow_le_rpow (integral_nonneg (fun y => Real.rpow_nonneg (hρNonneg y) _)) hIntegral
      (one_div_nonneg.mpr hpPos.le)
  have hCoefficient : 0 ≤ (4 * Real.pi / (3 - 2 * q)) ^ (1 / q) := by positivity
  exact ⟨hField, hFieldBound.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right hPowerBound hCoefficient) _)⟩

end Coelestis.Plasma
