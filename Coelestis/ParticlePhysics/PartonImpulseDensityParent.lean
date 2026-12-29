import Coelestis.ParticlePhysics.PartonSpinCompletenessParent
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Probability.Distributions.Cauchy

/-!
# PP-22.10 · Integrable momentum densities in the tagged impulse model

Take ordinary L¹ fraction densities, with local continuity on a closed
neighbourhood of the interior Bjorken shell and zero density at negative
fractions. A shell-normalized incoming massless spinor at fraction x
scales by the square root of ξ/x on the positive collinear ray. This gives
a continuation of the actual on-shell amplitude with fixed outgoing
spinors. Its product cancels the inverse fraction in the flux. The affine jump is a scaled Cauchy peak kernel. Its unit-mass
approximation property on the whole line gives the transverse response
for an L¹ density using continuity at the shell.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Bornology ProbabilityTheory
open scoped Topology BoundedContinuousFunction Lorentz.Vector
open Coelestis.QuantumFieldTheory

namespace Coelestis.ParticlePhysics

/-- Continue the on-shell amplitude by scaling the incoming spinor
along the positive collinear ray while holding the outgoing spinor fixed. -/
noncomputable def partonRayCurrent (x : ℝ) (U V : Matrix (Fin 4) (Fin 2) ℂ)
    (μ : Fin 1 ⊕ Fin 3) (ξ : ℝ) (s t : Fin 2) : ℂ :=
  (Real.sqrt (ξ / x) : ℂ) * partonMasslessCurrent U V μ s t

private theorem parton_spin_response_real_scale (a : ℝ) (J K : Fin 2 → Fin 2 → ℂ) :
    partonImpulseSpinResponse (fun s t => (a : ℂ) * J s t) (fun s t => (a : ℂ) * K s t) =
      (a * a) * partonImpulseSpinResponse J K := by
  have hTerm (s t : Fin 2) :
      star ((a : ℂ) * J s t) * ((a : ℂ) * K s t) =
        ((a * a : ℝ) : ℂ) * (star (J s t) * K s t) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  unfold partonImpulseSpinResponse
  simp_rw [hTerm, ← Finset.mul_sum]
  rw [mul_div_assoc, Complex.mul_re]
  simp

private theorem parton_integrable_continuous_at_shell (F : ℝ → ℝ)
    (x a : ℝ) (ha : 0 < a) (hF : Integrable F) (hLocal : ContinuousAt F x) :
    Tendsto (fun ε : ℝ => ∫ ξ, scalarPropagatorJump (a * (ξ - x)) ε * (F ξ : ℂ))
      (𝓝[>] 0) (𝓝 ((↑(-2 * Real.pi * F x / a) : ℂ) * Complex.I)) := by
  let φ := cauchyPDFReal 0 1
  have hφ (y : ℝ) : 0 ≤ φ y := (cauchyPDF_pos 0 one_ne_zero y).le
  have hMass : ∫ y, φ y = 1 := integral_cauchyPDFReal_eq_one 0 one_ne_zero
  have hDecay : Tendsto (fun y : ℝ => ‖y‖ ^ Module.finrank ℝ ℝ * φ y)
      (cobounded ℝ) (𝓝 0) := by
    have hInv : Tendsto (fun y : ℝ => Real.pi⁻¹ * ‖y‖⁻¹) (cobounded ℝ) (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp
        (tendsto_norm_cobounded_atTop (E := ℝ))).const_mul Real.pi⁻¹
    refine squeeze_zero' (Eventually.of_forall fun y => mul_nonneg (by positivity) (hφ y)) ?_ hInv
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with y hy
    have hY : 0 < ‖y‖ := zero_lt_one.trans_le hy
    simp only [Module.finrank_self, pow_one, φ, cauchyPDFReal_def, sub_zero, NNReal.coe_one,
      one_pow, mul_one]
    calc
      ‖y‖ * (Real.pi⁻¹ * (y ^ 2 + 1)⁻¹) = Real.pi⁻¹ * (‖y‖ / (y ^ 2 + 1)) := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ Real.pi⁻¹ * (‖y‖ / y ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← sq_abs y]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by simpa [Real.norm_eq_abs] using sq_pos_of_pos hY)
          (by rw [sq_abs]; linarith)
      _ = Real.pi⁻¹ * ‖y‖⁻¹ := by
        rw [← sq_abs y, ← Real.norm_eq_abs]
        field_simp
  have hScaled : Tendsto (fun ε : ℝ => a / ε) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ha
  have hPeak := (tendsto_integral_comp_smul_smul_of_integrable' hφ hMass hDecay hF hLocal).comp hScaled
  let B (y : ℝ) : ℂ := ((-2 * Real.pi / a * y : ℝ) : ℂ) * Complex.I
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hLimit := hB.continuousAt.tendsto.comp hPeak
  have hVal : B (F x) = (↑(-2 * Real.pi * F x / a) : ℂ) * Complex.I := by
    unfold B
    congr 2
    ring
  rw [hVal] at hLimit
  apply hLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp_apply, Module.finrank_self, pow_one, smul_eq_mul, B, ← integral_const_mul]
  let J (ξ : ℝ) := -2 * Real.pi / a * (a / ε * φ (a / ε * (x - ξ)) * F ξ)
  change Complex.ofReal (∫ ξ, J ξ) * Complex.I = _
  have hIntegral : (∫ ξ, (J ξ : ℂ)) = Complex.ofReal (∫ ξ, J ξ) :=
    integral_ofReal (𝕜 := ℂ) (μ := volume)
  rw [← hIntegral, ← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all volume fun ξ => by
    have hKernel : (-2 * Real.pi / a) * (a / ε * φ (a / ε * (x - ξ))) =
        -2 * ε / ((a * (ξ - x)) ^ 2 + ε ^ 2) := by
      simp only [φ, cauchyPDFReal_def, sub_zero, NNReal.coe_one, one_pow, mul_one]
      have hDen : 0 < (a / ε * (x - ξ)) ^ 2 + 1 := by positivity
      have hDen' : 0 < (a * (ξ - x)) ^ 2 + ε ^ 2 := by positivity
      field_simp [ha.ne', hε.ne', Real.pi_ne_zero, hDen.ne', hDen'.ne'] <;> ring
    have hPure (y : ℝ) : (scalarPropagatorJump y ε).re = 0 := by
      simp only [Complex.sub_re, scalarPropagatorJump, Complex.inv_re, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
        mul_one, add_zero, sub_zero, zero_add, zero_sub, neg_mul_neg, sub_self]
    apply Complex.ext
    · simp [hPure, Complex.mul_re]
    · simp only [J, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_mul, zero_add]
      rw [scalarPropagatorJump_im, ← mul_assoc, hKernel]

private theorem parton_density_current_response {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (f : ι → ℝ → ℝ) (x : ℝ) (hx : 0 < x)
    (hSupport : ∀ i ξ, ξ ≤ 0 → f i ξ = 0)
    (U V : Matrix (Fin 4) (Fin 2) ℂ) (μ ν : Fin 1 ⊕ Fin 3) (ξ : ℝ) :
    (∑ i, (f i ξ / ξ) *
      ((∑ s, ∑ t, star (partonImpulseTaggedCurrent e (partonRayCurrent x U V μ ξ s) i t) *
        partonImpulseTaggedCurrent e (partonRayCurrent x U V ν ξ s) i t) / 2).re) =
      (∑ i, e i ^ 2 * f i ξ) *
        (partonImpulseSpinResponse (partonMasslessCurrent U V μ) (partonMasslessCurrent U V ν) / x) := by
  rw [parton_impulse_tagged_spin_response]
  by_cases hξ : ξ ≤ 0
  · simp [hSupport, hξ]
  · have hξpos : 0 < ξ := lt_of_not_ge hξ
    have hSq := Real.mul_self_sqrt (div_nonneg hξpos.le hx.le)
    have hScale :
        partonImpulseSpinResponse (partonRayCurrent x U V μ ξ) (partonRayCurrent x U V ν ξ) =
          (ξ / x) * partonImpulseSpinResponse (partonMasslessCurrent U V μ)
            (partonMasslessCurrent U V ν) := by
      change partonImpulseSpinResponse
        (fun s t => (Real.sqrt (ξ / x) : ℂ) * partonMasslessCurrent U V μ s t)
        (fun s t => (Real.sqrt (ξ / x) : ℂ) * partonMasslessCurrent U V ν s t) = _
      rw [parton_spin_response_real_scale, hSq]
    simp only [hScale, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hx.ne', hξpos.ne']

open private parton_impulse_shell_normalization from
  Coelestis.ParticlePhysics.PartonImpulseScalingParent

/-- The tagged hadronic response with actual on-shell Dirac amplitudes
has Bjorken scaling and the Callan–Gross relation for integrable ordinary
densities that are continuous locally around the interior shell. -/
theorem parton_impulse_integrable_density_scaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (f : ι → ℝ → ℝ) (hf : ∀ i, Integrable (f i))
    (hSupport : ∀ i ξ, ξ ≤ 0 → f i ξ = 0)
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (hP : disDot P P = 0)
    (hPq : 0 < disDot P q) (hq : disDot q q < 0) (hEnergy : 0 < P (Sum.inl 0))
    (hExit : 0 < (-disDot q q / (2 * disDot P q)) * P (Sum.inl 0) + q (Sum.inl 0))
    (d : ℝ) (hd : 0 < d)
    (hLocal : let x := -disDot q q / (2 * disDot P q)
      ∀ i, ContinuousOn (f i) (Icc (x - 2 * d) (x + 2 * d))) :
    let x := -disDot q q / (2 * disDot P q)
    let p : Lorentz.Vector := (Lorentz.Vector.valLinearEquiv 3).symm (fun k => x * P k)
    let p' : Lorentz.Vector := (Lorentz.Vector.valLinearEquiv 3).symm (fun k => x * P k + q k)
    let ρ := fun ξ : ℝ => ∑ i, e i ^ 2 * f i ξ
    ∃ U V : Matrix (Fin 4) (Fin 2) ℂ,
      PartonMasslessSpinPair p U ∧ PartonMasslessSpinPair p' V ∧
      (∀ μ ν, Tendsto (partonImpulseHadronicResponse e
        (fun i ξ => f i ξ / ξ) (partonRayCurrent x U V μ) (partonRayCurrent x U V ν) P q)
        (𝓝[>] 0) (𝓝 ((transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν : ℝ) : ℂ))) ∧
      x * ρ x = 2 * x * (ρ x / 2) := by
  intro x p p' ρ
  have hx : 0 < x := div_pos (neg_pos.mpr hq) (by positivity)
  obtain ⟨U, V, hU, hV, _, _⟩ := parton_impulse_free_spin_hadronic_scaling e
    (fun _ _ => 0) 0 1 (fun _ => continuous_const) (fun _ _ _ => rfl) P q hP hPq hq hEnergy hExit
  refine ⟨U, V, hU, hV, ?_, by ring⟩
  intro μ ν
  let A := partonImpulseSpinResponse (partonMasslessCurrent U V μ) (partonMasslessCurrent U V ν)
  let F (ξ : ℝ) := ρ ξ * (A / x)
  have hρ : Integrable ρ := integrable_finsetSum _ (fun i _ => (hf i).const_mul (e i ^ 2))
  have hρCont : ContinuousOn ρ (Icc (x - 2 * d) (x + 2 * d)) :=
    continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (hLocal i))
  have hF : Integrable F := hρ.mul_const _
  have hFCont : ContinuousOn F (Icc (x - 2 * d) (x + 2 * d)) := hρCont.mul continuousOn_const
  have hOut : disDot (fun k => x * P k + q k) (fun k => x * P k + q k) = 0 := by
    rw [naive_parton_shell P q x hP hPq]
    change 2 * disDot P q * (x - x) = 0
    ring
  have hTensor := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ => M μ ν)
    (spin_half_parton_tensor_decomposition P q x ρ hP hPq hq hOut).1
  change (ρ x / (2 * x * disDot P q)) *
    spinHalfPartonNumerator (fun k => x * P k) (fun k => x * P k + q k) μ ν = _ at hTensor
  have hA : A = 2 * spinHalfPartonNumerator (fun k => x * P k) (fun k => x * P k + q k) μ ν :=
    parton_massless_spin_pair_current_response p p' U V hU hV μ ν
  have hVal : (Complex.I / (4 * Real.pi)) *
      ((↑(-2 * Real.pi * F x / (2 * disDot P q)) : ℂ) * Complex.I) =
      (transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν : ℂ) := by
    rw [parton_impulse_shell_normalization (F x) (disDot P q) hPq, ← hTensor]
    apply congrArg Complex.ofReal
    dsimp only [F]
    rw [hA]
    field_simp [hx.ne', hPq.ne'] <;> ring
  have hFAt : ContinuousAt F x := (hFCont x ⟨by linarith, by linarith⟩).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))
  have hLimit := (parton_integrable_continuous_at_shell F x (2 * disDot P q)
    (by positivity) hF hFAt).const_mul (Complex.I / (4 * Real.pi))
  rw [hVal] at hLimit
  apply hLimit.congr
  intro ε
  unfold partonImpulseHadronicResponse
  apply congrArg (fun z : ℂ => (Complex.I / (4 * Real.pi)) * z)
  apply integral_congr_ae
  exact ae_of_all volume fun ξ => by
    dsimp only
    rw [naive_parton_shell P q ξ hP hPq, parton_density_current_response e f x hx hSupport U V μ ν ξ]

end Coelestis.ParticlePhysics
