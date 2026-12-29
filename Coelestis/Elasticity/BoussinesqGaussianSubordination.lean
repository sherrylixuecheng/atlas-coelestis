import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# EA-22 · Gaussian subordination for traction multipliers

A Gaussian mixture with reciprocal widths gives the exponential multiplier of
the planar Poisson kernel. The substitution t ↦ t − b/t and the symmetry under
t ↦ b/t evaluate the scalar integral. Differentiating the Gaussian coefficient
under the integral gives the second moment and hence the additional linear
factor of the normal traction multiplier.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set MeasureTheory Filter
open scoped Topology

namespace Coelestis.Elasticity

private lemma subordinating_involutions {b : ℝ} (hb : 0 < b) :
    (fun t : ℝ => b / t) '' Ioi 0 = Ioi 0 ∧
      (fun t : ℝ => t - b / t) '' Ioi 0 = univ := by
  constructor
  · ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact div_pos hb ht
    · intro hy
      have hy' : 0 < y := hy
      exact ⟨b / y, div_pos hb hy', by field_simp [hb.ne', hy'.ne']⟩
  · apply eq_univ_of_forall
    intro y
    let d := √(y ^ 2 + 4 * b)
    let t := (y + d) / 2
    have hdPos : 0 < d := sqrt_pos.mpr (by positivity)
    have hdSq : d ^ 2 = y ^ 2 + 4 * b := sq_sqrt (by positivity)
    have ht : 0 < t := by
      by_contra! hn
      have hle : d ≤ -y := by unfold t at hn; linarith
      have hs := (sq_le_sq₀ hdPos.le (hdPos.le.trans hle)).2 hle
      nlinarith only [hs, hdSq, hb]
    refine ⟨t, ht, ?_⟩
    have heq : t * t = y * t + b := by
      unfold t
      nlinarith only [hdSq]
    field_simp [ht.ne'] <;> nlinarith only [heq]

private lemma gaussian_subordination_unit {b : ℝ} (hb : 0 ≤ b) :
    (∫ t : ℝ in Ioi 0, exp (-t ^ 2 - b ^ 2 / t ^ 2)) = √π / 2 * exp (-(2 * b)) := by
  rcases hb.eq_or_lt with rfl | hb
  · simpa using integral_gaussian_Ioi (1 : ℝ)
  let f (t : ℝ) := exp (-t ^ 2 - b ^ 2 / t ^ 2)
  let g (t : ℝ) := exp (-(t ^ 2))
  let S : Set ℝ := Ioi 0
  have hf : IntegrableOn f S := by
    have hg : Integrable g := by
      simpa [g] using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))
    refine hg.integrableOn.mono' (by unfold f; fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (sub_le_self _ (by positivity))
  have hImage := subordinating_involutions hb
  have hInvDeriv (t : ℝ) (ht : t ∈ S) :
      HasDerivWithinAt (fun t : ℝ => b / t) (-(b / t ^ 2)) S t := by
    have ht0 : 0 < t := ht
    simpa [div_eq_mul_inv, mul_neg] using
      (((hasDerivAt_id t).inv ht0.ne').const_mul b).hasDerivWithinAt
  have hInvInj : InjOn (fun t : ℝ => b / t) S := by
    intro x hx y hy heq
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    field_simp [hx0.ne', hy0.ne'] at heq
    exact heq.symm
  have hfInv (t : ℝ) (ht : t ∈ S) : f (b / t) = f t := by
    have ht0 : 0 < t := ht
    unfold f
    congr 1
    field_simp [hb.ne', ht0.ne'] <;> ring
  have hInvI := integral_image_eq_integral_abs_deriv_smul
    (f := fun t : ℝ => b / t) (f' := fun t => -(b / t ^ 2)) measurableSet_Ioi hInvDeriv hInvInj f
  rw [hImage.1] at hInvI
  have hEqInv : (∫ t in S, f t) = ∫ t in S, (b / t ^ 2) * f t := by
    refine hInvI.trans (setIntegral_congr_fun measurableSet_Ioi ?_)
    intro t ht
    dsimp only
    rw [hfInv t ht, abs_neg, abs_of_nonneg (by positivity), smul_eq_mul]
  have hInvInt : IntegrableOn (fun t => (b / t ^ 2) * f t) S := by
    have hI := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hInvDeriv hInvInj f).mp (show IntegrableOn f ((fun t : ℝ => b / t) '' S) by rwa [hImage.1])
    exact hI.congr_fun (fun t ht => by
      dsimp only
      rw [hfInv t ht, abs_neg, abs_of_nonneg (by positivity), smul_eq_mul])
      measurableSet_Ioi
  have hDeriv (t : ℝ) (ht : t ∈ S) :
      HasDerivWithinAt (fun t : ℝ => t - b / t) (1 + b / t ^ 2) S t := by
    simpa only [sub_neg_eq_add, id_eq] using
      (hasDerivAt_id t).hasDerivWithinAt.fun_sub (hInvDeriv t ht)
  have hInj : InjOn (fun t : ℝ => t - b / t) S := by
    apply StrictMonoOn.injOn
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hRat : b / y ≤ b / x :=
      div_le_div_of_nonneg_left hb.le hx0 hxy.le
    linarith
  have hChange := integral_image_eq_integral_abs_deriv_smul
    (f := fun t : ℝ => t - b / t) (f' := fun t => 1 + b / t ^ 2) measurableSet_Ioi hDeriv hInj g
  rw [hImage.2, setIntegral_univ] at hChange
  have hRewrite :
      (∫ t in S, |1 + b / t ^ 2| • g (t - b / t)) =
        exp (2 * b) * ((∫ t in S, f t) + ∫ t in S, (b / t ^ 2) * f t) := by
    rw [← integral_add hf hInvInt, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only
    rw [abs_of_nonneg (by positivity), smul_eq_mul]
    unfold g f
    rw [show -((t - b / t) ^ 2) = 2 * b + (-t ^ 2 - b ^ 2 / t ^ 2) by
      field_simp [ht0.ne'] <;> ring, exp_add]
    ring
  rw [hRewrite, ← hEqInv] at hChange
  have hgMass : (∫ t : ℝ, g t) = √π := by
    simpa [g] using integral_gaussian (1 : ℝ)
  rw [hgMass] at hChange
  rw [exp_neg]
  change (∫ t in S, f t) = √π / 2 * (exp (2 * b))⁻¹
  field_simp [(exp_pos (2 * b)).ne'] <;> linarith only [hChange]

/-- The scalar Gaussian subordination identity for a positive quadratic coefficient. -/
theorem boussinesq_subordination_integral {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ t : ℝ in Ioi 0, exp (-a * t ^ 2 - b ^ 2 / t ^ 2)) =
      √π / (2 * √a) * exp (-(2 * √a * b)) := by
  let g (u : ℝ) := exp (-u ^ 2 - (√a * b) ^ 2 / u ^ 2)
  have hs : 0 < √a := sqrt_pos.mpr ha
  have hScale := integral_comp_mul_left_Ioi g 0 hs
  rw [mul_zero, smul_eq_mul] at hScale
  have hScaled :
      (∫ t : ℝ in Ioi 0, exp (-a * t ^ 2 - b ^ 2 / t ^ 2)) =
        ∫ t : ℝ in Ioi 0, g (√a * t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    change exp (-a * t ^ 2 - b ^ 2 / t ^ 2) =
      exp (-(√a * t) ^ 2 - (√a * b) ^ 2 / (√a * t) ^ 2)
    rw [show (√a * t) ^ 2 = a * t ^ 2 by rw [mul_pow, sq_sqrt ha.le],
      show (√a * b) ^ 2 = a * b ^ 2 by rw [mul_pow, sq_sqrt ha.le]]
    congr 1
    field_simp [ha.ne', ht0.ne'] <;> ring
  rw [hScaled, hScale, gaussian_subordination_unit (mul_nonneg hs.le hb)]
  field_simp [hs.ne'] <;> ring

/-- The second Gaussian moment gives the normal traction factor. -/
theorem boussinesq_subordination_second_moment {b : ℝ} (hb : 0 ≤ b) :
    (∫ t : ℝ in Ioi 0, t ^ 2 * exp (-t ^ 2 - b ^ 2 / t ^ 2)) =
      √π / 4 * (1 + 2 * b) * exp (-(2 * b)) := by
  let F (a t : ℝ) := exp (-a * t ^ 2 - b ^ 2 / t ^ 2)
  let D (a t : ℝ) := -t ^ 2 * F a t
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let major (t : ℝ) := t ^ 2 * exp (-(1 / 2 : ℝ) * t ^ 2)
  have hMajor : Integrable major ν := by
    simpa [major, ν, IntegrableOn, Real.rpow_ofNat] using
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num))
  have hF0 : Integrable (F 1) ν := by
    refine (integrable_exp_neg_mul_sq (b := 1) (by norm_num)).restrict.mono' (by unfold F; fun_prop)
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (sub_le_self _ (by positivity))
  have hBounds : ∀ᵐ t ∂ν, ∀ a ∈ Ioo (1 / 2 : ℝ) 2, ‖D a t‖ ≤ major t := by
    refine ae_of_all _ fun t a ha => ?_
    unfold D F major
    rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg t),
      Real.norm_of_nonneg (exp_pos _).le]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.1.le) (sq_nonneg t), show 0 ≤ b ^ 2 / t ^ 2 by positivity]
  have hD (t a : ℝ) : HasDerivAt (fun q => F q t) (D a t) a := by
    have hi : HasDerivAt (fun a : ℝ => -a * t ^ 2 - b ^ 2 / t ^ 2) (-t ^ 2) a := by
      convert ((hasDerivAt_id a).const_mul (-t ^ 2)).sub_const (b ^ 2 / t ^ 2) using 1
      · funext a; simp only [id_eq]; ring
      · simp
    have h := hi.exp
    convert h using 1 <;> unfold D F <;> ring
  have hIntegrated := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
    (Eventually.of_forall fun a => by unfold F; fun_prop) hF0
    (by unfold D F; fun_prop) hBounds hMajor
    (ae_of_all _ fun t a _ => hD t a)).2
  let G (a : ℝ) := √π / (2 * √a) * exp (-(2 * √a * b))
  have hRoot := hasDerivAt_sqrt (x := (1 : ℝ)) one_ne_zero
  have hPart := (hasDerivAt_const (1 : ℝ) √π).div (hRoot.const_mul 2) (by norm_num)
  have hExp := (hRoot.const_mul (-(2 * b))).exp
  have hG : HasDerivAt G (-(√π / 4 * (1 + 2 * b) * exp (-(2 * b)))) 1 := by
    convert hPart.mul hExp using 1
    · funext a
      unfold G
      change √π / (2 * √a) * exp (-(2 * √a * b)) = √π / (2 * √a) * exp (-(2 * b) * √a)
      congr 2
      ring
    · norm_num
      ring
  have hAgree : (fun a : ℝ => ∫ t, F a t ∂ν) =ᶠ[𝓝 1] G := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with a ha
    exact boussinesq_subordination_integral ha hb
  have hEq := hIntegrated.unique (hG.congr_of_eventuallyEq hAgree)
  have hNeg : (∫ t, D 1 t ∂ν) = -(∫ t in Ioi 0, t ^ 2 * exp (-t ^ 2 - b ^ 2 / t ^ 2)) := by
    simp only [D, F, ν, neg_mul, integral_neg, one_mul, neg_one_mul]
  rw [hNeg, neg_inj] at hEq
  exact hEq

end Coelestis.Elasticity
