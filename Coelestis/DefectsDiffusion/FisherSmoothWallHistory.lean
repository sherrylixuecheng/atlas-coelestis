import Coelestis.DefectsDiffusion.FisherFrozenLeakage

/-!
# DD-09 · Wall concentration and flux for a smooth Fisher inlet history

Superpose the half-space step profiles for a wall history with continuous
derivative, keeping the possible initial step C(0). The elapsed-time
substitution s = t − y² removes the inverse-square-root singularity in the
wall gradient. The superposition attains the prescribed wall concentration
and its exact wall flux contains the Abel history term in the regular
y coordinate. The wall history is prescribed in this result. Solving the
coupled longitudinal evolution with this flux requires further work.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

open Set Filter MeasureTheory
open scoped Topology

/-- The step superposition after the square-root elapsed-time substitution. -/
noncomputable def fisherSmoothBulk (D t : ℝ) (C q : ℝ → ℝ) (x : ℝ) : ℝ :=
  fisherFrozenBulk D t (C 0) x +
    ∫ y in (0 : ℝ)..Real.sqrt t, (2 * y * q (t - y ^ 2)) * fisherFrozenBulk D (y ^ 2) 1 x

private theorem frozenBulk_at_wall (D t A : ℝ) : fisherFrozenBulk D t A 0 = A := by
  simp [fisherFrozenBulk, erf]

/-- The smooth-history construction attains the prescribed wall concentration. -/
theorem fisher_smooth_history_wall (D t : ℝ) (C q : ℝ → ℝ) (ht : 0 < t)
    (hq : Continuous q) (hC : ∀ s, HasDerivAt C (q s) s) :
    fisherSmoothBulk D t C q 0 = C t := by
  have hFTC (y : ℝ) : HasDerivAt (fun z => -(C (t - z ^ 2)))
      (2 * y * q (t - y ^ 2)) y := by
    have hy : HasDerivAt (fun z : ℝ => t - z ^ 2) (-(2 * y)) y := by
      simpa only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one, mul_one] using
        ((hasDerivAt_id' y).fun_pow 2).const_sub t
    have hComp : HasDerivAt (fun z => C (t - z ^ 2))
        (q (t - y ^ 2) * -(2 * y)) y :=
      (hC (t - y ^ 2)).comp y hy
    have hNeg : HasDerivAt (fun z => -(C (t - z ^ 2)))
        (-(q (t - y ^ 2) * -(2 * y))) y := hComp.neg
    exact hNeg.congr_deriv (by ring)
  have hInt : Continuous (fun y : ℝ => 2 * y * q (t - y ^ 2)) := by fun_prop
  unfold fisherSmoothBulk
  simp only [frozenBulk_at_wall, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hFTC y)
    (hInt.intervalIntegrable _ _), Real.sq_sqrt ht.le]
  simp

/-- The outward Fick flux retains the smooth wall history in an ordinary integral. -/
theorem fisher_smooth_history_flux (D t : ℝ) (C q : ℝ → ℝ) (hD : 0 < D) (ht : 0 < t)
    (hq : Continuous q) :
    -D * deriv (fisherSmoothBulk D t C q) 0 =
      D * C 0 / (Real.sqrt Real.pi * Real.sqrt (D * t)) +
      (2 * D / (Real.sqrt Real.pi * Real.sqrt D)) *
        (∫ y in (0 : ℝ)..Real.sqrt t, q (t - y ^ 2)) := by
  let B := Real.sqrt Real.pi * Real.sqrt D
  have hB : 0 < B := mul_pos (Real.sqrt_pos.2 Real.pi_pos) (Real.sqrt_pos.2 hD)
  let F : ℝ → ℝ → ℝ := fun x y =>
    (2 * y * q (t - y ^ 2)) * fisherFrozenBulk D (y ^ 2) 1 x
  let F' : ℝ → ℝ → ℝ := fun x y =>
    -(2 / B) * q (t - y ^ 2) * Real.exp (-x ^ 2 / (4 * D * y ^ 2))
  have hdiff (x y : ℝ) (hy : 0 < y) : HasDerivAt (fun s => F s y) (F' x y) x := by
    have hd := (diffusionCoupleProfile_hasDerivAt_x (c₁ := 2) (c₂ := 0) hD
      (sq_pos_of_pos hy) x).const_mul (2 * y * q (t - y ^ 2))
    have hEq : diffusionCoupleProfile 2 0 D (y ^ 2) = fisherFrozenBulk D (y ^ 2) 1 := by
      funext z
      unfold diffusionCoupleProfile fisherFrozenBulk
      ring
    rw [hEq] at hd
    apply hd.congr_deriv
    dsimp [F', thinFilmProfile, B]
    rw [sqrt_pi_mul, Real.sqrt_mul hD.le, Real.sqrt_sq hy.le]
    field_simp [hy.ne', (Real.sqrt_pos.2 Real.pi_pos).ne', (Real.sqrt_pos.2 hD).ne'] <;> ring
  have hErf : Continuous erf := continuous_iff_continuousAt.mpr
    fun z => (erf_hasDerivAt z).continuousAt
  have hMeas (x : ℝ) : Measurable (F x) := by
    have hErfMeas : Measurable erf := hErf.measurable
    unfold F fisherFrozenBulk
    fun_prop
  have hBase : Continuous (F 0) := by
    have h : F 0 = fun y => 2 * y * q (t - y ^ 2) := by
      funext y
      simp only [F, frozenBulk_at_wall, mul_one]
    rw [h]
    fun_prop
  have hF0' : F' 0 = fun y => -(2 / B) * q (t - y ^ 2) := by
    funext y
    simp [F']
  have hCont : Continuous (fun y : ℝ => -(2 / B) * q (t - y ^ 2)) := by fun_prop
  let b : ℝ → ℝ := fun y => |-(2 / B) * q (t - y ^ 2)|
  have hb : Continuous b := hCont.abs
  have hbound (x y : ℝ) : ‖F' x y‖ ≤ b y := by
    have hExp : Real.exp (-x ^ 2 / (4 * D * y ^ 2)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)
    rw [Real.norm_eq_abs]
    change |(-(2 / B) * q (t - y ^ 2)) * Real.exp (-x ^ 2 / (4 * D * y ^ 2))| ≤
      |-(2 / B) * q (t - y ^ 2)|
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (abs_nonneg _) hExp
  have hR : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
  have hDeriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := Real.sqrt t) (F := F) (F' := F') (x₀ := 0) (bound := b)
    (show univ ∈ 𝓝 (0 : ℝ) from univ_mem)
    (Eventually.of_forall fun x => (hMeas x).aestronglyMeasurable)
    (hBase.intervalIntegrable _ _)
    (by rw [hF0']; exact hCont.aestronglyMeasurable)
    (ae_of_all _ fun y _ x _ => hbound x y) (hb.intervalIntegrable _ _)
    (ae_of_all _ fun y hy x _ => by
      rw [uIoc_of_le hR] at hy
      exact hdiff x y hy.1)
  have hFirst : DifferentiableAt ℝ (fisherFrozenBulk D t (C 0)) 0 := by
    unfold fisherFrozenBulk
    have hInner : DifferentiableAt ℝ (fun x : ℝ => x / (2 * Real.sqrt (D * t))) 0 := by fun_prop
    have hErfAt : DifferentiableAt ℝ (fun x : ℝ => erf (x / (2 * Real.sqrt (D * t)))) 0 :=
      (erf_hasDerivAt _).differentiableAt.comp 0 hInner
    have hOne : DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) 0 := differentiableAt_const 1
    exact (hOne.sub hErfAt).const_mul (C 0)
  unfold fisherSmoothBulk
  rw [deriv_fun_add hFirst hDeriv.2.differentiableAt, hDeriv.2.deriv, hF0',
    intervalIntegral.integral_const_mul]
  rw [mul_add, fisher_frozen_wall_flux hD ht]
  field_simp [hB.ne'] <;> ring

end Coelestis.DefectsDiffusion
