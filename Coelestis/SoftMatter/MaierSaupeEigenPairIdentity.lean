import Mathlib

/-!
# PS-14 · Rotation identity for Maier–Saupe critical points in the eigenframe

Setting (Fatkullin–Slastikov 2005, eqs. (31)–(33) and appendix A): a critical point of the
Maier–Saupe free energy on the unit sphere `S² ⊂ ℝ³` has density proportional to
`W(x) = exp(α Σₖ λₖ xₖ²)` in the eigenframe of its order tensor (`α = 1/τ`), and the eigenvalues
satisfy the self-consistency equations `λₖ ∫ W dμ = ∫ xₖ² W dμ` for the surface measure `μ`. Here
`μ` is any finite measure carried by the unit sphere and invariant under rotations of the
coordinate plane `(i, j)`; the normalized surface measure is one such measure.

Version: one step of the axial-symmetry theorem (Fatkullin–Slastikov, Lemma 1 (iii)). Invariance
under rotations in the `(i, j)` plane gives the identity
`∫ (xᵢ² − xⱼ²) W dμ = 2α(λᵢ − λⱼ) ∫ xᵢ² xⱼ² W dμ`.
For a critical point this becomes `(λᵢ − λⱼ)(Z − 2α ∫ xᵢ² xⱼ² W dμ) = 0`: two distinct eigenvalues
force `∫ xᵢ² xⱼ² W dμ = Z/(2α)`. Since `xᵢ² xⱼ² ≤ 1/4` on the sphere, for `α < 2` all eigenvalues
coincide, so the isotropic state is the only critical point there.

Proof sketch: differentiate `t ↦ ∫ G(Rₜ x) dμ`, `G = xᵢ xⱼ W`, at `t = 0` under the integral
(dominated, since everything is bounded on the sphere); the function is constant by invariance.

Not covered: the remaining case of three distinct eigenvalues for `α ≥ 2` (Fatkullin–Slastikov use
Bessel-function monotonicity, their Proposition 2), the reduction of an arbitrary critical density
to the eigenframe form, and the classification of the axial solutions (PS-51, PS-52).
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory Filter

/-- Rotation by the angle `t` in the `(i, j)` coordinate plane of `ℝ³`. -/
noncomputable def maierSaupePlaneRotation (i j : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun k => if k = i then Real.cos t * x i - Real.sin t * x j
    else if k = j then Real.sin t * x i + Real.cos t * x j else x k)

/-- Maier–Saupe Boltzmann weight `exp(α Σₖ λₖ xₖ²)` in the eigenframe of the order tensor. -/
noncomputable def maierSaupeEigenWeight (α : ℝ) (lam : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (α * ∑ k, lam k * x k ^ 2)

private theorem rot_apply_i (i j : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    maierSaupePlaneRotation i j t x i = Real.cos t * x i - Real.sin t * x j := by
  simp [maierSaupePlaneRotation, PiLp.toLp_apply]

private theorem rot_apply_j (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    maierSaupePlaneRotation i j t x j = Real.sin t * x i + Real.cos t * x j := by
  simp [maierSaupePlaneRotation, PiLp.toLp_apply, hij.symm]

private theorem rot_quad (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (lam : Fin 3 → ℝ) :
    ∑ k, lam k * maierSaupePlaneRotation i j t x k ^ 2 =
      ∑ k, lam k * x k ^ 2 + lam i * ((Real.cos t * x i - Real.sin t * x j) ^ 2 - x i ^ 2) +
        lam j * ((Real.sin t * x i + Real.cos t * x j) ^ 2 - x j ^ 2) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [Fin.sum_univ_three, maierSaupePlaneRotation, PiLp.toLp_apply] <;> ring

private theorem continuous_rot (i j : Fin 3) (t : ℝ) :
    Continuous (maierSaupePlaneRotation i j t) := by
  unfold maierSaupePlaneRotation
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  have hi := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hj := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
  have hk := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k
  split_ifs
  · exact (continuous_const.mul hi).sub (continuous_const.mul hj)
  · exact (continuous_const.mul hi).add (continuous_const.mul hj)
  · exact hk

private theorem continuous_coord (k : Fin 3) :
    Continuous fun x : EuclideanSpace ℝ (Fin 3) => x k :=
  PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k

private theorem continuous_weight (α : ℝ) (lam : Fin 3 → ℝ) :
    Continuous (maierSaupeEigenWeight α lam) := by
  unfold maierSaupeEigenWeight
  simp only [Fin.sum_univ_three]
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  have h2 := continuous_coord 2
  fun_prop

private theorem coord_sq_le (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) (k : Fin 3) :
    x k ^ 2 ≤ 1 := by
  have h := PiLp.norm_apply_le x k
  rw [hx, Real.norm_eq_abs] at h
  have h0 := abs_nonneg (x k)
  nlinarith [sq_abs (x k)]

private theorem quad_abs_le (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) (lam : Fin 3 → ℝ) :
    |∑ k, lam k * x k ^ 2| ≤ ∑ k, |lam k| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (x k))]
  exact mul_le_of_le_one_right (abs_nonneg _) (coord_sq_le x hx k)

private theorem weight_le (α : ℝ) (lam : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) :
    maierSaupeEigenWeight α lam x ≤ Real.exp (|α| * ∑ k, |lam k|) := by
  unfold maierSaupeEigenWeight
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (quad_abs_le x hx lam) (abs_nonneg α)

private theorem weight_ge (α : ℝ) (lam : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) :
    Real.exp (-(|α| * ∑ k, |lam k|)) ≤ maierSaupeEigenWeight α lam x := by
  unfold maierSaupeEigenWeight
  refine Real.exp_le_exp.mpr ?_
  have h := (abs_le.mp ((abs_mul α _).trans_le
    (mul_le_mul_of_nonneg_left (quad_abs_le x hx lam) (abs_nonneg α)))).1
  linarith

/-- The infinitesimal-rotation identity for the eigenframe Maier–Saupe weight. -/
theorem maierSaupe_eigen_rotation_identity (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure μ] (hsph : ∀ᵐ x ∂μ, ‖x‖ = 1) (i j : Fin 3) (hij : i ≠ j)
    (hrot : ∀ t : ℝ, μ.map (maierSaupePlaneRotation i j t) = μ) (α : ℝ) (lam : Fin 3 → ℝ) :
    ∫ x, (x i ^ 2 - x j ^ 2) * maierSaupeEigenWeight α lam x ∂μ =
      2 * α * (lam i - lam j) * ∫ x, x i ^ 2 * x j ^ 2 * maierSaupeEigenWeight α lam x ∂μ := by
  set W := maierSaupeEigenWeight α lam
  set M := |α| * ∑ k, |lam k|
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => y i * y j * W y
  let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x => G (maierSaupePlaneRotation i j t x)
  -- explicit form of the rotated integrand
  let p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x => Real.cos t * x i - Real.sin t * x j
  let q : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x => Real.sin t * x i + Real.cos t * x j
  let E : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x =>
    α * (∑ k, lam k * x k ^ 2 + lam i * (p t x ^ 2 - x i ^ 2) + lam j * (q t x ^ 2 - x j ^ 2))
  let F' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x =>
    (p t x ^ 2 - q t x ^ 2 + 2 * α * (lam j - lam i) * p t x ^ 2 * q t x ^ 2) * Real.exp (E t x)
  have hF (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : F t x = p t x * q t x * Real.exp (E t x) := by
    simp only [F, G, W, maierSaupeEigenWeight, rot_apply_i, rot_apply_j i j hij,
      rot_quad i j hij, p, q, E]
  have hpq (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : p t x ^ 2 + q t x ^ 2 = x i ^ 2 + x j ^ 2 := by
    simp only [p, q]
    linear_combination (x i ^ 2 + x j ^ 2) * Real.sin_sq_add_cos_sq t
  have hderiv (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : HasDerivAt (F · x) (F' t x) t := by
    have hc := Real.hasDerivAt_cos t
    have hs := Real.hasDerivAt_sin t
    have hp : HasDerivAt (p · x) (-Real.sin t * x i - Real.cos t * x j) t :=
      (hc.mul_const (x i)).sub (hs.mul_const (x j))
    have hq : HasDerivAt (q · x) (Real.cos t * x i - Real.sin t * x j) t :=
      ((hs.mul_const (x i)).add (hc.mul_const (x j))).congr_deriv (by ring)
    have hE : HasDerivAt (E · x) (α * (lam i * (2 * p t x * (-Real.sin t * x i - Real.cos t * x j)) +
        lam j * (2 * q t x * (Real.cos t * x i - Real.sin t * x j)))) t := by
      have h := (((hasDerivAt_const t (∑ k, lam k * x k ^ 2)).add
        (((hp.pow 2).sub_const (x i ^ 2)).const_mul (lam i))).add
        (((hq.pow 2).sub_const (x j ^ 2)).const_mul (lam j))).const_mul α
      exact h.congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have h := ((hp.mul hq).mul hE.exp)
    have hfun : (F · x) = fun t => p t x * q t x * Real.exp (E t x) := funext fun t => hF t x
    rw [hfun]
    refine h.congr_deriv ?_
    simp only [F', p, q, Pi.mul_apply]
    ring
  -- bounds on the sphere
  have hbound (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) (t : ℝ) :
      ‖F' t x‖ ≤ (4 + 8 * |α * (lam j - lam i)|) * Real.exp (M + 4 * |α| * (|lam i| + |lam j|)) := by
    have hi := coord_sq_le x hx i
    have hj := coord_sq_le x hx j
    have hsum := hpq t x
    have hp2 : p t x ^ 2 ≤ 2 := by nlinarith [sq_nonneg (q t x)]
    have hq2 : q t x ^ 2 ≤ 2 := by nlinarith [sq_nonneg (p t x)]
    have hE : E t x ≤ M + 4 * |α| * (|lam i| + |lam j|) := by
      have hS := quad_abs_le x hx lam
      have h1 : |p t x ^ 2 - x i ^ 2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg (p t x)],
        by nlinarith [sq_nonneg (x i)]⟩
      have h2 : |q t x ^ 2 - x j ^ 2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg (q t x)],
        by nlinarith [sq_nonneg (x j)]⟩
      have hA : |∑ k, lam k * x k ^ 2 + lam i * (p t x ^ 2 - x i ^ 2) +
          lam j * (q t x ^ 2 - x j ^ 2)| ≤ ∑ k, |lam k| + 2 * |lam i| + 2 * |lam j| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hS ?_)) ?_)
        · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (mul_comm _ _)
        · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (mul_comm _ _)
      calc E t x ≤ |E t x| := le_abs_self _
        _ = |α| * |∑ k, lam k * x k ^ 2 + lam i * (p t x ^ 2 - x i ^ 2) +
              lam j * (q t x ^ 2 - x j ^ 2)| := abs_mul _ _
        _ ≤ |α| * (∑ k, |lam k| + 2 * |lam i| + 2 * |lam j|) :=
            mul_le_mul_of_nonneg_left hA (abs_nonneg _)
        _ ≤ M + 4 * |α| * (|lam i| + |lam j|) := by
            simp only [M]; nlinarith [abs_nonneg α, abs_nonneg (lam i), abs_nonneg (lam j)]
    have hpoly : |p t x ^ 2 - q t x ^ 2 + 2 * α * (lam j - lam i) * p t x ^ 2 * q t x ^ 2| ≤
        4 + 8 * |α * (lam j - lam i)| := by
      have hpq0 : 0 ≤ p t x ^ 2 * q t x ^ 2 := by positivity
      have hpq4 : p t x ^ 2 * q t x ^ 2 ≤ 4 := by nlinarith [sq_nonneg (p t x), sq_nonneg (q t x)]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p t x)], by nlinarith [sq_nonneg (q t x)]⟩
      · rw [show 2 * α * (lam j - lam i) * p t x ^ 2 * q t x ^ 2 =
            2 * (α * (lam j - lam i)) * (p t x ^ 2 * q t x ^ 2) by ring, abs_mul, abs_mul,
          abs_of_nonneg hpq0, abs_two]
        nlinarith [abs_nonneg (α * (lam j - lam i))]
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    exact mul_le_mul hpoly (Real.exp_le_exp.mpr hE) (Real.exp_pos _).le
      (by positivity)
  have hG_cont : Continuous G := by
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).mul
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j)).mul (continuous_weight α lam)
  have hF_cont (t : ℝ) : Continuous (F t) := hG_cont.comp (continuous_rot i j t)
  have hF'_cont (t : ℝ) : Continuous (F' t) := by
    have hi := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hj := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
    have hS : Continuous fun x : EuclideanSpace ℝ (Fin 3) => ∑ k, lam k * x k ^ 2 :=
      continuous_finsetSum _ fun k _ =>
        continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).pow 2)
    simp only [F', E, p, q]
    fun_prop
  have hF0_int : Integrable (F 0) μ := by
    refine Integrable.of_bound (hF_cont 0).aestronglyMeasurable (Real.exp M) ?_
    filter_upwards [hsph] with x hx
    rw [hF 0 x]
    have hE0 : E 0 x = α * ∑ k, lam k * x k ^ 2 := by simp [E, p, q]
    have hp0 : p 0 x = x i := by simp [p]
    have hq0 : q 0 x = x j := by simp [q]
    rw [hE0, hp0, hq0, Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
    have hi := coord_sq_le x hx i
    have hj := coord_sq_le x hx j
    have hxi : |x i| ≤ 1 := by
      have h := PiLp.norm_apply_le x i
      rwa [hx, Real.norm_eq_abs] at h
    have hxj : |x j| ≤ 1 := by
      have h := PiLp.norm_apply_le x j
      rwa [hx, Real.norm_eq_abs] at h
    have hw := weight_le α lam x hx
    unfold maierSaupeEigenWeight at hw
    calc |x i| * |x j| * Real.exp (α * ∑ k, lam k * x k ^ 2)
        ≤ 1 * 1 * Real.exp (α * ∑ k, lam k * x k ^ 2) := by
          gcongr
      _ ≤ Real.exp M := by simpa using hw
  obtain ⟨-, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := F) (F' := F') (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable) hF0_int
    (hF'_cont 0).aestronglyMeasurable
    (bound := fun _ => (4 + 8 * |α * (lam j - lam i)|) * Real.exp (M + 4 * |α| * (|lam i| + |lam j|)))
    (by filter_upwards [hsph] with x hx; exact fun t _ => hbound x hx t)
    (integrable_const _)
    (Eventually.of_forall fun x t _ => hderiv x t)
  have hconst : (fun t => ∫ x, F t x ∂μ) = fun _ => ∫ x, G x ∂μ := by
    funext t
    have hm : AEMeasurable (maierSaupePlaneRotation i j t) μ := (continuous_rot i j t).aemeasurable
    calc (∫ x, F t x ∂μ) = ∫ y, G y ∂(μ.map (maierSaupePlaneRotation i j t)) :=
          (integral_map hm hG_cont.aestronglyMeasurable).symm
      _ = ∫ x, G x ∂μ := by rw [hrot t]
  rw [hconst] at hD
  have hzero := hD.unique (hasDerivAt_const (0 : ℝ) (∫ x, G x ∂μ))
  -- evaluate the derivative at t = 0
  have hF'0 : F' 0 = fun x => (x i ^ 2 - x j ^ 2) * W x +
      2 * α * (lam j - lam i) * (x i ^ 2 * x j ^ 2 * W x) := by
    funext x
    simp only [F', E, p, q, W, maierSaupeEigenWeight, Real.cos_zero, Real.sin_zero]
    ring_nf
  have hA_int : Integrable (fun x => (x i ^ 2 - x j ^ 2) * W x) μ := by
    refine Integrable.of_bound ((((continuous_coord i).pow 2).sub ((continuous_coord j).pow 2)).mul
      (continuous_weight α lam)).aestronglyMeasurable
      (2 * Real.exp M) ?_
    filter_upwards [hsph] with x hx
    have hi := coord_sq_le x hx i
    have hj := coord_sq_le x hx j
    have hw := weight_le α lam x hx
    have hw0 : 0 ≤ W x := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    have h2 : |x i ^ 2 - x j ^ 2| ≤ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (x i)], by nlinarith [sq_nonneg (x j)]⟩
    exact mul_le_mul h2 hw hw0 (by norm_num)
  have hB_int : Integrable (fun x => x i ^ 2 * x j ^ 2 * W x) μ := by
    refine Integrable.of_bound ((((continuous_coord i).pow 2).mul ((continuous_coord j).pow 2)).mul
      (continuous_weight α lam)).aestronglyMeasurable
      (Real.exp M) ?_
    filter_upwards [hsph] with x hx
    have hi := coord_sq_le x hx i
    have hj := coord_sq_le x hx j
    have hw := weight_le α lam x hx
    have hw0 : 0 ≤ W x := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : x i ^ 2 * x j ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x i), sq_nonneg (x j)]
    calc x i ^ 2 * x j ^ 2 * W x ≤ 1 * W x := mul_le_mul_of_nonneg_right h1 hw0
      _ ≤ Real.exp M := by simpa using hw
  rw [hF'0, integral_add hA_int (hB_int.const_mul _), integral_const_mul] at hzero
  linarith

/-- At a Maier–Saupe critical point in its eigenframe, two distinct eigenvalues force
`2α ∫ xᵢ² xⱼ² W dμ = Z`. -/
theorem maierSaupe_eigen_pair_identity (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure μ] (hsph : ∀ᵐ x ∂μ, ‖x‖ = 1) (i j : Fin 3) (hij : i ≠ j)
    (hrot : ∀ t : ℝ, μ.map (maierSaupePlaneRotation i j t) = μ) (α : ℝ) (lam : Fin 3 → ℝ)
    (hself : ∀ k : Fin 3, ∫ x, x k ^ 2 * maierSaupeEigenWeight α lam x ∂μ =
      lam k * ∫ x, maierSaupeEigenWeight α lam x ∂μ) :
    (lam i - lam j) * ((∫ x, maierSaupeEigenWeight α lam x ∂μ) -
      2 * α * ∫ x, x i ^ 2 * x j ^ 2 * maierSaupeEigenWeight α lam x ∂μ) = 0 := by
  have h := maierSaupe_eigen_rotation_identity μ hsph i j hij hrot α lam
  have hint (k : Fin 3) : Integrable (fun x => x k ^ 2 * maierSaupeEigenWeight α lam x) μ := by
    refine Integrable.of_bound (((continuous_coord k).pow 2).mul
      (continuous_weight α lam)).aestronglyMeasurable
      (Real.exp (|α| * ∑ k, |lam k|)) ?_
    filter_upwards [hsph] with x hx
    have hk := coord_sq_le x hx k
    have hw := weight_le α lam x hx
    have hw0 : 0 ≤ maierSaupeEigenWeight α lam x := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc x k ^ 2 * maierSaupeEigenWeight α lam x ≤ 1 * maierSaupeEigenWeight α lam x :=
          mul_le_mul_of_nonneg_right hk hw0
      _ ≤ _ := by simpa using hw
  have hsplit : ∫ x, (x i ^ 2 - x j ^ 2) * maierSaupeEigenWeight α lam x ∂μ =
      (lam i - lam j) * ∫ x, maierSaupeEigenWeight α lam x ∂μ := by
    simp_rw [sub_mul]
    rw [integral_sub (hint i) (hint j), hself i, hself j]
  rw [hsplit] at h
  linear_combination h

/-- For `α < 2` (temperature `τ > 1/2`), every Maier–Saupe critical point in the eigenframe is
isotropic in the `(i, j)` plane: `λᵢ = λⱼ`. -/
theorem maierSaupe_eigen_equal_of_lt_two (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    [IsProbabilityMeasure μ] (hsph : ∀ᵐ x ∂μ, ‖x‖ = 1) (i j : Fin 3) (hij : i ≠ j)
    (hrot : ∀ t : ℝ, μ.map (maierSaupePlaneRotation i j t) = μ) (α : ℝ) (hα : α < 2)
    (lam : Fin 3 → ℝ)
    (hself : ∀ k : Fin 3, ∫ x, x k ^ 2 * maierSaupeEigenWeight α lam x ∂μ =
      lam k * ∫ x, maierSaupeEigenWeight α lam x ∂μ) :
    lam i = lam j := by
  have h := maierSaupe_eigen_pair_identity μ hsph i j hij hrot α lam hself
  set W := maierSaupeEigenWeight α lam
  set M := |α| * ∑ k, |lam k|
  set δ := 1 - max α 0 / 2
  have hδ : 0 < δ := by
    simp only [δ]
    have : max α 0 < 2 := max_lt hα (by norm_num)
    linarith
  have hW_int : Integrable W μ := by
    refine Integrable.of_bound (continuous_weight α lam).aestronglyMeasurable (Real.exp M) ?_
    filter_upwards [hsph] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ W x from (Real.exp_pos _).le)]
    exact weight_le α lam x hx
  have hB_int : Integrable (fun x => x i ^ 2 * x j ^ 2 * W x) μ := by
    refine Integrable.of_bound ((((continuous_coord i).pow 2).mul ((continuous_coord j).pow 2)).mul
      (continuous_weight α lam)).aestronglyMeasurable
      (Real.exp M) ?_
    filter_upwards [hsph] with x hx
    have hi := coord_sq_le x hx i
    have hj := coord_sq_le x hx j
    have hw := weight_le α lam x hx
    have hw0 : 0 ≤ W x := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : x i ^ 2 * x j ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x i), sq_nonneg (x j)]
    calc x i ^ 2 * x j ^ 2 * W x ≤ 1 * W x := mul_le_mul_of_nonneg_right h1 hw0
      _ ≤ Real.exp M := by simpa using hw
  have hpos : 0 < (∫ x, W x ∂μ) - 2 * α * ∫ x, x i ^ 2 * x j ^ 2 * W x ∂μ := by
    rw [← integral_const_mul, ← integral_sub hW_int (hB_int.const_mul _)]
    have hlow : ∀ᵐ x ∂μ, δ * Real.exp (-M) ≤ W x - 2 * α * (x i ^ 2 * x j ^ 2 * W x) := by
      filter_upwards [hsph] with x hx
      have hsq : x i ^ 2 + x j ^ 2 ≤ 1 := by
        have hn := EuclideanSpace.real_norm_sq_eq x
        rw [hx, one_pow] at hn
        have hsub : ∑ k ∈ ({i, j} : Finset (Fin 3)), x k ^ 2 ≤ ∑ k, x k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun k _ _ => sq_nonneg (x k))
        rw [Finset.sum_pair hij] at hsub
        linarith
      have hm0 : 0 ≤ x i ^ 2 * x j ^ 2 := by positivity
      have hm : x i ^ 2 * x j ^ 2 ≤ 1 / 4 := by
        nlinarith [sq_nonneg (x i ^ 2 - x j ^ 2), sq_nonneg (x i), sq_nonneg (x j)]
      have hfac : δ ≤ 1 - 2 * α * (x i ^ 2 * x j ^ 2) := by
        simp only [δ]
        rcases le_total α 0 with hα0 | hα0
        · rw [max_eq_right hα0]; nlinarith
        · rw [max_eq_left hα0]; nlinarith
      have hw := weight_ge α lam x hx
      have hw0 : 0 < W x := Real.exp_pos _
      calc δ * Real.exp (-M) ≤ (1 - 2 * α * (x i ^ 2 * x j ^ 2)) * W x :=
            mul_le_mul hfac hw (Real.exp_pos _).le (hδ.le.trans hfac)
        _ = W x - 2 * α * (x i ^ 2 * x j ^ 2 * W x) := by ring
    have hmono := integral_mono_ae (integrable_const (δ * Real.exp (-M)))
      (hW_int.sub (hB_int.const_mul _)) hlow
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact (mul_pos hδ (Real.exp_pos _)).trans_le hmono
  have := (mul_eq_zero.mp h).resolve_right hpos.ne'
  linarith

end Coelestis.SoftMatter
