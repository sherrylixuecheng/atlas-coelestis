import Mathlib

/-!
# PS-13 · A global dilute-regime bound for the centered Onsager energy

For normalized orientational densities the relative entropy controls the
square of the L¹ distance to isotropy. The centered interaction of a
bounded kernel is bounded in absolute value by that same squared
distance times the kernel bound. Thus at sufficiently small concentration
the isotropic density globally minimizes the centered functional. For a rotationally
invariant excluded-volume kernel the cross terms vanish by its constant
isotropic row and column averages. The ordered branch and coexistence
among all orientations are separate questions.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory Filter

/-- A pointwise lower bound on the normalized relative entropy density. -/
theorem onsager_entropy_hellinger_le (t : ℝ) (ht : 0 ≤ t) :
    (Real.sqrt t - 1) ^ 2 ≤ t * Real.log t - t + 1 := by
  rcases eq_or_lt_of_le ht with ht0 | htPos
  · simp [← ht0]
  have hs := Real.sqrt_pos.2 htPos
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hs) hs.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hs.ne', Real.log_sqrt ht] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.sqrt t by positivity)
  have hLog := congrArg (fun x => x * Real.log t) (Real.sq_sqrt ht)
  nlinarith only [h', Real.sq_sqrt ht, hLog]

/-- Entropy of any normalized density controls its squared L¹ distance to one. -/
theorem onsager_entropy_controls_l1 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf : Integrable f μ) (hNorm : ∫ x, f x ∂μ = 1)
    (hEnt : Integrable (fun x => f x * Real.log (f x) - f x + 1) μ) :
    (∫ x, |f x - 1| ∂μ) ^ 2 ≤ 4 * ∫ x, (f x * Real.log (f x) - f x + 1) ∂μ := by
  let a : X → ℝ := fun x => |Real.sqrt (f x) - 1|
  let b : X → ℝ := fun x => Real.sqrt (f x) + 1
  have ha0 (x : X) : 0 ≤ a x := abs_nonneg _
  have hb0 (x : X) : 0 ≤ b x := by dsimp [b]; positivity
  have hSqrt : AEStronglyMeasurable (fun x => Real.sqrt (f x)) μ :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  have haM : AEStronglyMeasurable a μ := by
    simpa only [a, Real.norm_eq_abs, Pi.sub_apply] using
      (hSqrt.sub (aestronglyMeasurable_const (b := (1 : ℝ)))).norm
  have hbM : AEStronglyMeasurable b μ := hSqrt.add aestronglyMeasurable_const
  have haB (x : X) : a x ^ 2 ≤ f x * Real.log (f x) - f x + 1 := by
    simpa [a, sq_abs] using onsager_entropy_hellinger_le (f x) (hf0 x)
  have hbB (x : X) : b x ^ 2 ≤ 2 * (f x + 1) := by
    dsimp only [b]
    nlinarith only [Real.sq_sqrt (hf0 x), sq_nonneg (Real.sqrt (f x) - 1)]
  have haI : Integrable (fun x => a x ^ 2) μ := hEnt.mono' (haM.pow 2)
    (Eventually.of_forall fun x => by simpa [Real.norm_of_nonneg (sq_nonneg (a x))] using haB x)
  have hbI' : Integrable (fun x => 2 * (f x + 1)) μ :=
    (hf.add (integrable_const 1)).const_mul 2
  have hbI : Integrable (fun x => b x ^ 2) μ := hbI'.mono' (hbM.pow 2)
    (Eventually.of_forall fun x => by simpa [Real.norm_of_nonneg (sq_nonneg (b x))] using hbB x)
  have haLp : MemLp a (ENNReal.ofReal 2) μ := by
    simpa using (memLp_two_iff_integrable_sq haM).mpr haI
  have hbLp : MemLp b (ENNReal.ofReal 2) μ := by
    simpa using (memLp_two_iff_integrable_sq hbM).mpr hbI
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall ha0) (Eventually.of_forall hb0) haLp hbLp
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  have heq (x : X) : a x * b x = |f x - 1| := by
    have hAbs : |Real.sqrt (f x) + 1| = Real.sqrt (f x) + 1 := abs_of_nonneg (hb0 x)
    dsimp only [a, b]
    rw [← hAbs, ← abs_mul]
    congr 1
    nlinarith only [Real.sq_sqrt (hf0 x)]
  simp only [heq] at hCS
  have hA0 : 0 ≤ ∫ x, a x ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hB0 : 0 ≤ ∫ x, b x ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hAI := integral_mono haI hEnt haB
  have hBI : (∫ x, b x ^ 2 ∂μ) ≤ 4 := by
    have h := integral_mono hbI hbI' hbB
    rw [integral_const_mul, integral_add hf (integrable_const 1), hNorm] at h
    norm_num at h ⊢
    exact h
  calc
    _ ≤ (Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg (fun _ => abs_nonneg _)) hCS _
    _ = (∫ x, a x ^ 2 ∂μ) * (∫ x, b x ^ 2 ∂μ) := by
      rw [mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
    _ ≤ (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) * 4 :=
      mul_le_mul hAI hBI hB0 (hA0.trans hAI)
    _ = _ := mul_comm _ _

/-- Every admissible orientational density has nonnegative centered free energy at low coupling. -/
theorem onsager_dilute_global_minimum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (K : X × X → ℝ) (C B : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hNorm : ∫ x, f x ∂μ = 1)
    (hEnt : Integrable (fun x => f x * Real.log (f x) - f x + 1) μ)
    (hK : AEStronglyMeasurable K (μ.prod μ)) (hBound : ∀ z, |K z| ≤ B) :
    (1 - 4 * C * B) * (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) ≤
      (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) +
        C * (∫ z, K z * ((f z.1 - 1) * (f z.2 - 1)) ∂(μ.prod μ)) := by
  let d : X → ℝ := fun x => f x - 1
  have hd : Integrable d μ := hf.sub (integrable_const 1)
  let J : X × X → ℝ := fun z => K z * (d z.1 * d z.2)
  let P : X × X → ℝ := fun z => B * (|d z.1| * |d z.2|)
  have hP : Integrable P (μ.prod μ) := (hd.abs.mul_prod hd.abs).const_mul B
  have hPBound (z : X × X) : |J z| ≤ P z := by
    dsimp only [J, P]
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hBound z) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hJMeas : AEStronglyMeasurable J (μ.prod μ) :=
    hK.mul (hd.mul_prod hd).aestronglyMeasurable
  have hJ := hP.mono' hJMeas (Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs] using hPBound z))
  have hPair : -(B * (∫ x, |d x| ∂μ) ^ 2) ≤ ∫ z, J z ∂(μ.prod μ) := by
    have h := integral_mono hP.neg hJ (fun z => (neg_le_neg (hPBound z)).trans (neg_abs_le _))
    change (∫ z, -P z ∂(μ.prod μ)) ≤ _ at h
    rw [integral_neg] at h
    dsimp only [P] at h
    rwa [integral_const_mul,
      integral_prod_mul (fun x => |d x|) (fun x => |d x|), ← pow_two] at h
  have hL := onsager_entropy_controls_l1 μ f hf0 hf hNorm hEnt
  change (∫ x, |d x| ∂μ) ^ 2 ≤ _ at hL
  have hPair' := mul_le_mul_of_nonneg_left hPair hC
  have hL' := mul_le_mul_of_nonneg_left hL (show 0 ≤ C * B from mul_nonneg hC hB)
  change _ ≤ _ + C * ∫ z, J z ∂(μ.prod μ)
  nlinarith only [hPair', hL']

end Coelestis.SoftMatter
