import Coelestis.SoftMatter.PercusYevickBaxterFactorization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# PS-82 · Continuous extension of the hard-sphere Baxter factorization

Use the unit-core Wertheim–Thiele polynomial and the Baxter factor determined by the
two supplied moment equations. Writing the radial transform with the continuous
unnormalized sinc removes its wavevector-zero singularity and preserves all nonzero
values. The Baxter identity then holds also at zero by continuity. The resulting
structure factor near zero tends to the compressibility value given by the core moment.
Solving the closure and identifying the radial kernel with a spatial Fourier integral
are separate steps.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.SoftMatter

/-- The radial direct-correlation transform in a form continuous across zero wavevector. -/
noncomputable def percusYevickContinuousDirectTransform (η k : ℝ) : ℝ :=
  4 * Real.pi * ∫ r in (0 : ℝ)..1, r ^ 2 * percusYevickCore η r * Real.sinc (k * r)

private theorem continuous_parametric_unit_interval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → ℝ → E}
    (hf : Continuous f.uncurry) :
    Continuous (fun k => ∫ r in (0 : ℝ)..1, f k r) := by
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc] using
    (continuous_parametric_integral_of_continuous (μ := volume) hf (isCompact_Icc
      (a := (0 : ℝ)) (b := 1)))

/-- The sinc form continuously extends the nonzero-wavevector transform
and takes the radial core moment at zero. -/
theorem percusYevick_continuous_direct_transform (η : ℝ) :
    Continuous (percusYevickContinuousDirectTransform η) ∧
      (∀ k : ℝ, k ≠ 0 → percusYevickContinuousDirectTransform η k =
        percusYevickDirectTransform η k) ∧
      percusYevickContinuousDirectTransform η 0 =
        4 * Real.pi * ∫ r in (0 : ℝ)..1, r ^ 2 * percusYevickCore η r := by
  refine ⟨?_, ?_, ?_⟩
  · unfold percusYevickContinuousDirectTransform
    apply continuous_const.mul
    apply continuous_parametric_unit_interval
    unfold percusYevickCore
    have hSinc : Continuous (fun p : ℝ × ℝ => Real.sinc (p.1 * p.2)) :=
      Real.continuous_sinc.comp (continuous_fst.mul continuous_snd)
    change Continuous (fun p : ℝ × ℝ =>
      p.2 ^ 2 * _ * Real.sinc (p.1 * p.2))
    fun_prop
  · intro k hk
    have hIntegrand (r : ℝ) :
        r ^ 2 * percusYevickCore η r * Real.sinc (k * r) =
          (1 / k) * (r * percusYevickCore η r * Real.sin (k * r)) := by
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hk hr)]
        field_simp
    simp_rw [percusYevickContinuousDirectTransform, percusYevickDirectTransform, hIntegrand,
      intervalIntegral.integral_const_mul]
    ring
  · simp [percusYevickContinuousDirectTransform]

private theorem continuous_baxter_transform (η a b : ℝ) :
    Continuous (percusYevickBaxterTransform η a b) := by
  unfold percusYevickBaxterTransform
  apply continuous_const.sub
  apply continuous_const.mul
  apply continuous_parametric_unit_interval
  unfold percusYevickBaxterFactor
  change Continuous (fun p : ℝ × ℝ =>
    Complex.exp (Complex.I * ((p.1 * p.2 : ℝ) : ℂ)) * (_ : ℂ))
  fun_prop

/-- Baxter's factorization extends to all real wavevectors for the continuous radial transform. -/
theorem percusYevick_continuous_baxter_factorization (η a b : ℝ) (hη : η < 1)
    (ha : a = 1 - 12 * η * (∫ r in (0 : ℝ)..1, percusYevickBaxterFactor a b r))
    (hb : b = 12 * η * (∫ r in (0 : ℝ)..1, r * percusYevickBaxterFactor a b r))
    (k : ℝ) :
    ((1 - 6 * η / Real.pi * percusYevickContinuousDirectTransform η k : ℝ) : ℂ) =
      percusYevickBaxterTransform η a b k * percusYevickBaxterTransform η a b (-k) := by
  obtain ⟨hCont, hAgree, _⟩ := percusYevick_continuous_direct_transform η
  have hNonzero (q : ℝ) (hq : q ≠ 0) :
      ((1 - 6 * η / Real.pi * percusYevickContinuousDirectTransform η q : ℝ) : ℂ) =
        percusYevickBaxterTransform η a b q * percusYevickBaxterTransform η a b (-q) := by
    rw [hAgree q hq]
    exact percusYevick_baxter_factorization η a b q hη hq ha hb
  rcases eq_or_ne k 0 with rfl | hk
  · have hLeft : Continuous (fun q : ℝ =>
        ((1 - 6 * η / Real.pi * percusYevickContinuousDirectTransform η q : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul hCont))
    have hRight : Continuous (fun q : ℝ =>
        percusYevickBaxterTransform η a b q * percusYevickBaxterTransform η a b (-q)) := by
      have hB := continuous_baxter_transform η a b
      exact hB.mul (hB.comp continuous_neg)
    apply tendsto_nhds_unique_of_eventuallyEq
      (hLeft.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (hRight.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    exact hNonzero q (ne_of_gt hq)
  · exact hNonzero k hk

/-- The reciprocal Baxter product approaches the hard-sphere compressibility
structure factor as the wavevector tends to zero. -/
theorem percusYevick_baxter_structure_factor_limit (η a b : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (ha : a = 1 - 12 * η * (∫ r in (0 : ℝ)..1, percusYevickBaxterFactor a b r))
    (hb : b = 12 * η * (∫ r in (0 : ℝ)..1, r * percusYevickBaxterFactor a b r)) :
    Tendsto (fun k : ℝ =>
      (percusYevickBaxterTransform η a b k * percusYevickBaxterTransform η a b (-k))⁻¹)
      (𝓝 0) (𝓝 (((1 - η) ^ 4 / (1 + 2 * η) ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨hCont, _, hAtZero⟩ := percusYevick_continuous_direct_transform η
  let d (k : ℝ) := 1 - 6 * η / Real.pi * percusYevickContinuousDirectTransform η k
  have hDen : d 0 = (1 + 2 * η) ^ 2 / (1 - η) ^ 4 := by
    dsimp [d]
    rw [hAtZero, ← percusYevick_inverse_compressibility η hη₁]
    field_simp [Real.pi_ne_zero]
    ring
  have hNonzero : (d 0 : ℂ) ≠ 0 := by
    have hPos : 0 < d 0 := by rw [hDen]; positivity
    exact_mod_cast hPos.ne'
  have hd : Continuous (fun k => (d k : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul hCont))
  have hS := (hd.continuousAt.inv₀ hNonzero).tendsto
  have hdEq (k : ℝ) :
      (d k : ℂ) = percusYevickBaxterTransform η a b k *
        percusYevickBaxterTransform η a b (-k) :=
    percusYevick_continuous_baxter_factorization η a b hη₁ ha hb k
  have hValue : (d 0 : ℂ)⁻¹ = (((1 - η) ^ 4 / (1 + 2 * η) ^ 2 : ℝ) : ℂ) := by
    rw [hDen, ← Complex.ofReal_inv, inv_div]
  change Tendsto (fun k => (d k : ℂ)⁻¹) (𝓝 0) (𝓝 ((d 0 : ℂ)⁻¹)) at hS
  rw [hValue] at hS
  exact hS.congr' (Eventually.of_forall fun k => congrArg Inv.inv (hdEq k))

end Coelestis.SoftMatter
