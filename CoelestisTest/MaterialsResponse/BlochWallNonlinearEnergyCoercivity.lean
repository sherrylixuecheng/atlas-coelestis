import Coelestis.MaterialsResponse.BlochWallNonlinearEnergyCoercivity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# MR-22 · A nonzero nonlinear perturbation of the centered unit wall

The odd compact profile has amplitude at most one half and is orthogonal
to the exact wall speed. Its actual energy excess is positive and at
least nine sixteenths of its squared L² mass.
-/

set_option autoImplicit false
open Function MeasureTheory Set
open scoped Topology

namespace Coelestis.MaterialsResponse

private noncomputable def nonlinearBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

private noncomputable def nonlinearSample (x : ℝ) : ℝ :=
  (1 / 4) * (x * nonlinearBump x)

private lemma nonlinearSample_smooth : ContDiff ℝ (⊤ : ℕ∞) nonlinearSample := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (1 / 4 : ℝ) * (id x * nonlinearBump x))
  exact contDiff_const.mul (contDiff_id.mul nonlinearBump.contDiff)

private lemma nonlinearSample_support : HasCompactSupport nonlinearSample :=
  (nonlinearBump.hasCompactSupport.mul_left (f := id)).mul_left (f := fun _ => 1 / 4)

private lemma nonlinearSample_amplitude (x : ℝ) : |nonlinearSample x| ≤ 1 / 2 := by
  by_cases hx : |x| ≤ 2
  · have hb0 : 0 ≤ nonlinearBump x := nonlinearBump.nonneg
    have hb1 : nonlinearBump x ≤ 1 := nonlinearBump.le_one
    rw [nonlinearSample, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      abs_of_nonneg hb0]
    calc
      _ ≤ (1 / 4 : ℝ) * (|x| * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb1 (abs_nonneg x)) (by norm_num)
      _ ≤ (1 / 4 : ℝ) * (2 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (by norm_num)) (by norm_num)
      _ = 1 / 2 := by norm_num
  · have hb : nonlinearBump x = 0 := by
      apply nonlinearBump.zero_of_le_dist
      change (2 : ℝ) ≤ dist x 0
      rw [Real.dist_eq, sub_zero]
      exact (lt_of_not_ge hx).le
    norm_num [nonlinearSample, hb]

private noncomputable def nonlinearUnitWall (x : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp x)

private lemma nonlinearUnitWall_speed : deriv nonlinearUnitWall =
    fun x => Real.sin (nonlinearUnitWall x) := by
  funext x
  have h := (blochWall_minimizer 1 1 one_pos one_pos).2.2.1 x
  change deriv (fun y : ℝ => 2 * Real.arctan (Real.exp y)) x =
    Real.sin (2 * Real.arctan (Real.exp x))
  simpa only [div_self one_ne_zero, one_mul] using h.deriv

private lemma nonlinearUnitWall_speed_even (x : ℝ) :
    deriv nonlinearUnitWall (-x) = deriv nonlinearUnitWall x := by
  rw [nonlinearUnitWall_speed]
  change Real.sin (2 * Real.arctan (Real.exp (-x))) = Real.sin (2 * Real.arctan (Real.exp x))
  rw [Real.exp_neg, Real.arctan_inv_of_pos (Real.exp_pos x),
    show 2 * (Real.pi / 2 - Real.arctan (Real.exp x)) =
      Real.pi - 2 * Real.arctan (Real.exp x) by ring, Real.sin_pi_sub]

private lemma nonlinearSample_orth : (∫ x, nonlinearSample x * deriv nonlinearUnitWall x) = 0 := by
  let f (x : ℝ) := nonlinearSample x * deriv nonlinearUnitWall x
  have hOdd (x : ℝ) : f (-x) = -f x := by
    dsimp only [f, nonlinearSample]
    rw [nonlinearBump.neg, nonlinearUnitWall_speed_even]
    ring
  have hReflect := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding f
  have hNeg : (∫ x, f (-x)) = ∫ x, -f x :=
    integral_congr_ae (ae_of_all _ hOdd)
  change (∫ x, f (-x)) = ∫ x, f x at hReflect
  rw [hNeg, integral_neg] at hReflect
  linarith

private lemma nonlinearSample_mass_pos : 0 < ∫ x, nonlinearSample x ^ 2 := by
  have hBump : nonlinearBump 1 = 1 := by
    apply nonlinearBump.one_of_mem_closedBall
    norm_num [nonlinearBump, Metric.mem_closedBall, Real.dist_eq]
  have hPoint : nonlinearSample 1 ^ 2 ≠ 0 := by norm_num [nonlinearSample, hBump]
  have hs : HasCompactSupport (fun x => nonlinearSample x ^ 2) := by
    change HasCompactSupport (nonlinearSample ^ 2)
    rw [pow_two]
    exact nonlinearSample_support.mul_right
  exact (nonlinearSample_smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hs (fun _ => sq_nonneg _) hPoint

set_option maxHeartbeats 400000 in
example :
    let Δ (x : ℝ) := ((deriv nonlinearUnitWall x + deriv nonlinearSample x) ^ 2 +
      Real.sin (nonlinearUnitWall x + nonlinearSample x) ^ 2) -
        (deriv nonlinearUnitWall x ^ 2 + Real.sin (nonlinearUnitWall x) ^ 2)
    (9 / 16 : ℝ) * (∫ x, nonlinearSample x ^ 2) ≤ (∫ x, Δ x) ∧
      0 < ∫ x, Δ x := by
  intro Δ
  have hSmooth : ContDiff ℝ 1 nonlinearSample := nonlinearSample_smooth.of_le (by simp)
  have hd (x : ℝ) : HasDerivAt nonlinearSample (deriv nonlinearSample x) x :=
    (hSmooth.differentiable one_ne_zero x).hasDerivAt
  let θ (x : ℝ) := 2 * Real.arctan (Real.exp ((1 : ℝ) / 1 * (x - 0)))
  have hUnit : θ = nonlinearUnitWall := by
    funext x
    simp [θ, nonlinearUnitWall]
  have hOrth : (∫ x, nonlinearSample x * deriv θ x) = 0 := by
    rw [hUnit]
    exact nonlinearSample_orth
  obtain ⟨_, _, h⟩ := blochWall_nonlinear_energy_coercivity nonlinearSample
    (deriv nonlinearSample) 1 1 0 (1 / 2) one_pos one_pos (by norm_num) (by norm_num)
    hd hSmooth.continuous_deriv_one nonlinearSample_support nonlinearSample_amplitude hOrth
  have hCoeff : (1 : ℝ) ^ 2 * (1 - (1 / 2) / 2) ^ 2 = 9 / 16 := by norm_num
  change (1 : ℝ) ^ 2 * (1 - (1 / 2) / 2) ^ 2 * (∫ x, nonlinearSample x ^ 2) ≤
    ∫ x, ((1 : ℝ) ^ 2 * (deriv θ x + deriv nonlinearSample x) ^ 2 +
      (1 : ℝ) ^ 2 * Real.sin (θ x + nonlinearSample x) ^ 2) -
      ((1 : ℝ) ^ 2 * deriv θ x ^ 2 + (1 : ℝ) ^ 2 * Real.sin (θ x) ^ 2) at h
  rw [hCoeff, hUnit] at h
  simp only [one_pow, one_mul] at h
  have hBound : (9 / 16 : ℝ) * (∫ x, nonlinearSample x ^ 2) ≤ ∫ x, Δ x := h
  have hPositive : 0 < (9 / 16 : ℝ) * (∫ x, nonlinearSample x ^ 2) :=
    mul_pos (by norm_num) nonlinearSample_mass_pos
  exact ⟨hBound, hPositive.trans_le hBound⟩

end Coelestis.MaterialsResponse
