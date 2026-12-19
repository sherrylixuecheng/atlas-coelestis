import Coelestis.QuantumFieldTheory.GoldstoneHessian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private abbrev Plane := ℝ × ℝ

private def quartic (x : Plane) : ℝ :=
  (x.1 ^ 2 + x.2 ^ 2 - 1) ^ 2

private noncomputable def rot (t : ℝ) : Plane →L[ℝ] Plane :=
  let p := ContinuousLinearMap.fst ℝ ℝ ℝ
  let q := ContinuousLinearMap.snd ℝ ℝ ℝ
  (Real.cos t • p - Real.sin t • q).prod (Real.sin t • p + Real.cos t • q)

private theorem rot_apply (t : ℝ) (x : Plane) :
    rot t x = (Real.cos t * x.1 - Real.sin t * x.2,
      Real.sin t * x.1 + Real.cos t * x.2) := by
  simp [rot, smul_eq_mul]

private theorem rot_surj (t : ℝ) : Function.Surjective (rot t) := by
  intro x
  refine ⟨rot (-t) x, ?_⟩
  rw [rot_apply, rot_apply]
  simp only [Real.cos_neg, Real.sin_neg]
  apply Prod.ext <;> dsimp <;> nlinarith [congrArg (· * x.1) (Real.sin_sq_add_cos_sq t),
    congrArg (· * x.2) (Real.sin_sq_add_cos_sq t)]

private theorem quartic_invariant (t : ℝ) (x : Plane) : quartic (rot t x) = quartic x := by
  unfold quartic
  rw [rot_apply]
  congr 1
  nlinarith [congrArg (· * (x.1 ^ 2 + x.2 ^ 2)) (Real.sin_sq_add_cos_sq t)]

private theorem quartic_smooth : ContDiff ℝ 2 quartic := by
  unfold quartic
  fun_prop

private theorem quartic_differential (x u : Plane) :
    fderiv ℝ quartic x u = 4 * (x.1 ^ 2 + x.2 ^ 2 - 1) * (x.1 * u.1 + x.2 * u.2) := by
  have hp : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have hq : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have h := (((hp.pow 2).add (hq.pow 2)).sub_const 1).pow 2
  change HasFDerivAt quartic _ x at h
  rw [h.fderiv]
  simp [smul_eq_mul]
  ring

/-- The selected point is a global minimum of the quartic potential. -/
example (x : Plane) : quartic (1, 0) ≤ quartic x := by
  have hmin : quartic (1, 0) = 0 := by norm_num [quartic]
  rw [hmin]
  exact sq_nonneg _

/-- The orbit has nonzero tangent at the global minimum (1, 0). The Hessian
computed by the theorem annihilates the angular direction. -/
example :
    ((0, 1) : Plane) ≠ (0 : Plane) ∧
      fderiv ℝ (fderiv ℝ quartic) (1, 0) (0, 1) = 0 := by
  have hs : ContDiff ℝ 1 (fderiv ℝ quartic) :=
    quartic_smooth.fderiv_right (by norm_num)
  apply goldstone_hessian_zero_mode quartic rot
  · exact quartic_smooth.differentiable (by norm_num)
  · exact hs.differentiable (by norm_num) _
  · apply ContinuousLinearMap.ext
    intro u
    rw [quartic_differential]
    norm_num
  · exact rot_surj
  · exact quartic_invariant
  · rw [rot_apply]
    norm_num
  · simp only [rot_apply, mul_one, mul_zero, sub_zero, add_zero]
    simpa using (Real.hasDerivAt_cos 0).prodMk (Real.hasDerivAt_sin 0)
  · intro h
    have hz := congrArg Prod.snd h
    norm_num at hz

/-- The radial Hessian entry at the same minimum is strictly positive. -/
example : fderiv ℝ (fderiv ℝ quartic) (1, 0) (1, 0) (1, 0) = 8 := by
  have hs : ContDiff ℝ 1 (fderiv ℝ quartic) :=
    quartic_smooth.fderiv_right (by norm_num)
  have hline : HasDerivAt (fun t : ℝ => ((t, 0) : Plane)) (1, 0) 1 :=
    (hasDerivAt_id 1).prodMk (hasDerivAt_const 1 0)
  have h := ((hs.differentiable (by norm_num) (1, 0)).hasFDerivAt)
    |>.comp_hasDerivAt_of_eq 1 hline rfl
  have hev := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : Plane)).hasFDerivAt
    |>.comp_hasDerivAt 1 h
  have heq : (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : Plane) ∘
      (fderiv ℝ quartic ∘ fun t : ℝ => ((t, 0) : Plane))) =
      (fun t : ℝ => 4 * (t ^ 2 - 1) * t) := by
    funext t
    change fderiv ℝ quartic (t, 0) (1, 0) = _
    rw [quartic_differential]
    simp
  rw [heq] at hev
  have hpoly : HasDerivAt (fun t : ℝ => 4 * (t ^ 2 - 1) * t) 8 1 := by
    convert ((((hasDerivAt_id (1 : ℝ)).pow 2).sub_const 1).const_mul 4).mul
      (hasDerivAt_id 1) using 1 <;> norm_num [Pi.mul_def]
  exact hev.unique hpoly

end Coelestis.QuantumFieldTheory
