import Coelestis.Microstructure.AllenCahnMovingDistanceBarrier

/-!
# MK-60 · Heat residual from the curvature of a moving tube

The fixed spatial point is written as its moving footpoint plus its signed
distance times the unit normal. Its time derivative recovers the negative
normal speed, which is the sum of the principal curvatures under the chosen
mean-curvature-flow convention. Spatially, differentiating along principal
curves and along a normal line gives the parallel-layer Hessian and its trace.
If the principal curvatures have absolute value at most `K` and `r K ≤ 1/2`,
the heat residual is bounded throughout the strict tube of radius `r` by
`2 k K² r`, with `k` tangent directions. The local first-order descriptions
of the projection and normal are supplied. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set InnerProductSpace
open scoped Laplacian Topology

namespace Coelestis.Microstructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- First-order data for the moving normal projection of a fixed spatial point. -/
structure AllenCahnMovingNormalProjection (d : ℝ × E → ℝ) (t : ℝ) (x n : E) (H : ℝ) where
  foot : ℝ → E
  normal : ℝ → E
  footVelocity : E
  normalVelocity : E
  foot_derivative : HasDerivAt foot footVelocity t
  normal_derivative : HasDerivAt normal normalVelocity t
  normal_at : normal t = n
  normal_unit : ∀ᶠ q in 𝓝 t, ‖normal q‖ = 1
  projection : (fun q => foot q + d (q, x) • normal q) =ᶠ[𝓝 t] fun _ => x
  normal_speed : inner ℝ n footVelocity = -H

/-- First-order spatial descriptions along the principal curves of the reference surface
and along the unit normal. Basis vector zero is the normal and the successors are the
principal directions. The signed-distance gradient on each offset curve is its foot normal. -/
structure AllenCahnPrincipalOffsetChart {k : ℕ} (f : E → ℝ) (x : E) (s : ℝ)
    (e : OrthonormalBasis (Fin (k + 1)) ℝ E) (κ : Fin k → ℝ) where
  curve : Fin k → ℝ → E
  normal : Fin k → ℝ → E
  offset_at : ∀ i, curve i 0 + s • normal i 0 = x
  curve_derivative : ∀ i, HasDerivAt (curve i) (e i.succ) 0
  normal_derivative : ∀ i, HasDerivAt (normal i) (κ i • e i.succ) 0
  gradient_offset : ∀ i, (fun q => gradient f (curve i q + s • normal i q)) =ᶠ[𝓝 0] normal i
  gradient_normal : (fun q : ℝ => gradient f (x + q • e 0)) =ᶠ[𝓝 0] fun _ => e 0

omit [FiniteDimensional ℝ E] in
/-- Differentiating the identity for the fixed spatial point gives the time derivative of
the signed distance from the footpoint normal speed. -/
theorem allenCahn_distance_time_of_normal_projection (d : ℝ × E → ℝ) (t : ℝ) (x n : E) (H : ℝ)
    (hTime : DifferentiableAt ℝ (fun q => d (q, x)) t)
    (g : AllenCahnMovingNormalProjection d t x n H) :
    deriv (fun q => d (q, x)) t = H := by
  have hUnit : ‖n‖ = 1 := by rw [← g.normal_at]; exact g.normal_unit.self_of_nhds
  have hOrtho : inner ℝ n g.normalVelocity = 0 := by
    have hEq : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 t] fun q => ‖g.normal q‖ ^ 2 := by
      filter_upwards [g.normal_unit] with q hq
      rw [hq, one_pow]
    have h := (g.normal_derivative.norm_sq.congr_of_eventuallyEq hEq).unique
      (hasDerivAt_const t (1 : ℝ))
    rw [g.normal_at] at h
    linarith
  have hProjection := g.foot_derivative.add (hTime.hasDerivAt.smul g.normal_derivative)
  have hZero := (hProjection.congr_of_eventuallyEq g.projection.symm).unique (hasDerivAt_const t x)
  have hNormal := congrArg (inner ℝ n) hZero
  simp only [inner_add_right, inner_smul_right, g.normal_at, g.normal_speed, hOrtho,
    real_inner_self_eq_norm_sq, hUnit, one_pow, mul_one, mul_zero, inner_zero_right] at hNormal
  linarith

omit [FiniteDimensional ℝ E] in
private theorem fderiv_direction_along_path (f : E → ℝ) (x w : E) (p : ℝ → E) (v : E)
    (hf : ContDiffAt ℝ 2 f x) (hp : HasDerivAt p v 0) (hx : p 0 = x) :
    HasDerivAt (fun q => fderiv ℝ f (p q) w) (fderiv ℝ (fderiv ℝ f) x v w) 0 := by
  have h := (ForMathlib.hasFDerivAt_fderiv hf).comp_hasDerivAt_of_eq 0 hp hx.symm
  have hApp := h.clm_apply (hasDerivAt_const 0 w)
  simpa only [Function.comp_apply, ContinuousLinearMap.map_zero, add_zero] using hApp

/-- The parallel-layer second differential vanishes along the normal and has principal
values `κ/(1+sκ)`. Tracing it computes the actual spatial Laplacian of the distance. -/
theorem allenCahn_parallel_distance_hessian {k : ℕ} (f : E → ℝ) (x : E) (s : ℝ)
    (e : OrthonormalBasis (Fin (k + 1)) ℝ E) (κ : Fin k → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (g : AllenCahnPrincipalOffsetChart f x s e κ)
    (hStretch : ∀ i, 1 + s * κ i ≠ 0) :
    (∀ w, fderiv ℝ (fderiv ℝ f) x (e 0) w = 0) ∧
      (∀ i w, fderiv ℝ (fderiv ℝ f) x (e i.succ) w =
        (κ i / (1 + s * κ i)) * inner ℝ (e i.succ) w) ∧
      (Δ f) x = ∑ i : Fin k, κ i / (1 + s * κ i) := by
  let A := fderiv ℝ (fderiv ℝ f) x
  have hNormal (w : E) : A (e 0) w = 0 := by
    have hLine : HasDerivAt (fun q : ℝ => x + q • e 0) (e 0) 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (e 0)).const_add x
    have hPath := fderiv_direction_along_path f x w _ _ hf hLine (by simp)
    have hIdent : (fun _ : ℝ => inner ℝ (e 0) w) =ᶠ[𝓝 0]
        fun q => fderiv ℝ f (x + q • e 0) w := by
      filter_upwards [g.gradient_normal] with q hq
      rw [← inner_gradient_left, hq]
    exact (hPath.congr_of_eventuallyEq hIdent).unique (hasDerivAt_const 0 _)
  have hTangent (i : Fin k) (w : E) : A (e i.succ) w =
      (κ i / (1 + s * κ i)) * inner ℝ (e i.succ) w := by
    have hCurve : HasDerivAt (fun q => g.curve i q + s • g.normal i q)
        ((1 + s * κ i) • e i.succ) 0 := by
      have h := (g.curve_derivative i).add ((g.normal_derivative i).const_smul s)
      change HasDerivAt (fun q => g.curve i q + s • g.normal i q)
        (e i.succ + s • (κ i • e i.succ)) 0 at h
      simpa only [add_smul, one_smul, mul_smul] using h
    have hPath := fderiv_direction_along_path f x w _ _ hf hCurve (g.offset_at i)
    have hIdent : (fun q => inner ℝ (g.normal i q) w) =ᶠ[𝓝 0]
        fun q => fderiv ℝ f (g.curve i q + s • g.normal i q) w := by
      filter_upwards [g.gradient_offset i] with q hq
      rw [← inner_gradient_left, hq]
    have hGrad : HasDerivAt (fun q => inner ℝ (g.normal i q) w)
        (κ i * inner ℝ (e i.succ) w) 0 := by
      simpa only [inner_zero_right, zero_add, real_inner_smul_left] using
        (g.normal_derivative i).inner ℝ (hasDerivAt_const 0 w)
    have hComparison := (hPath.congr_of_eventuallyEq hIdent).unique hGrad
    change A ((1 + s * κ i) • e i.succ) w = _ at hComparison
    rw [map_smul, smul_apply, smul_eq_mul] at hComparison
    calc
      _ = (κ i * inner ℝ (e i.succ) w) / (1 + s * κ i) :=
        (eq_div_iff (hStretch i)).2 (by rw [mul_comm, hComparison])
      _ = _ := by ring
  refine ⟨hNormal, hTangent, ?_⟩
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  change (∑ i, iteratedFDeriv ℝ 2 f x ![e i, e i]) = _
  simp only [iteratedFDeriv_two_apply]
  change (∑ i, A (e i) (e i)) = _
  rw [Fin.sum_univ_succ, hNormal, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hTangent, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow, mul_one]

private theorem curvature_term_bound (s κ K : ℝ) (hκ : |κ| ≤ K) (hSmall : |s| * K ≤ 1 / 2) :
    0 < 1 + s * κ ∧ |κ - κ / (1 + s * κ)| ≤ 2 * K ^ 2 * |s| := by
  have hProduct : |s * κ| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hκ (abs_nonneg _)).trans hSmall
  have hDen : (1 / 2 : ℝ) ≤ 1 + s * κ := by linarith [(abs_le.mp hProduct).1]
  have hPos : 0 < 1 + s * κ := by linarith
  have hSquare : |κ| ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hκ 2
  refine ⟨hPos, ?_⟩
  rw [show κ - κ / (1 + s * κ) = (s * κ ^ 2) / (1 + s * κ) by
    rw [eq_div_iff hPos.ne', sub_mul, div_mul_cancel₀ _ hPos.ne']; ring,
    abs_div, abs_mul, abs_of_pos hPos, abs_pow]
  apply (div_le_iff₀ hPos).2
  calc
    _ ≤ |s| * K ^ 2 := mul_le_mul_of_nonneg_left hSquare (abs_nonneg _)
    _ = (2 * K ^ 2 * |s|) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDen (by positivity)

/-- For a mean-curvature normal projection and bounded principal curvatures, the heat
residual is linear in the distance from the interface. The last inequality supplies the
uniform residual input of the moving-tube comparison theorem. -/
theorem allenCahn_normal_tube_heat_residual {k : ℕ} (d : ℝ × E → ℝ) (t : ℝ) (x : E)
    (e : OrthonormalBasis (Fin (k + 1)) ℝ E) (κ : Fin k → ℝ) (r K : ℝ)
    (hTime : DifferentiableAt ℝ (fun q => d (q, x)) t)
    (hSpace : ContDiffAt ℝ 2 (fun y => d (t, y)) x)
    (hProjection : AllenCahnMovingNormalProjection d t x (e 0) (∑ i : Fin k, κ i))
    (hChart : AllenCahnPrincipalOffsetChart (fun y => d (t, y)) x (d (t, x)) e κ)
    (hCurv : ∀ i, |κ i| ≤ K) (hK : 0 ≤ K) (hRadius : |d (t, x)| ≤ r)
    (hSmall : r * K ≤ 1 / 2) :
    deriv (fun q => d (q, x)) t - (Δ (fun y => d (t, y))) x =
      ∑ i : Fin k, (κ i - κ i / (1 + d (t, x) * κ i)) ∧
      |deriv (fun q => d (q, x)) t - (Δ (fun y => d (t, y))) x| ≤
        2 * (k : ℝ) * K ^ 2 * |d (t, x)| ∧
      |deriv (fun q => d (q, x)) t - (Δ (fun y => d (t, y))) x| ≤ 2 * (k : ℝ) * K ^ 2 * r := by
  let s := d (t, x)
  have hThin : |s| * K ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hRadius hK).trans hSmall
  have hTerm (i : Fin k) := curvature_term_bound s (κ i) K (hCurv i) hThin
  have hLap := (allenCahn_parallel_distance_hessian (fun y => d (t, y)) x s e κ hSpace hChart
    (fun i => (hTerm i).1.ne')).2.2
  have hDt := allenCahn_distance_time_of_normal_projection d t x (e 0) _ hTime hProjection
  have hEq : deriv (fun q => d (q, x)) t - (Δ (fun y => d (t, y))) x =
      ∑ i : Fin k, (κ i - κ i / (1 + s * κ i)) := by rw [hDt, hLap, Finset.sum_sub_distrib]
  have hAbs : |deriv (fun q => d (q, x)) t - (Δ (fun y => d (t, y))) x| ≤
      2 * (k : ℝ) * K ^ 2 * |s| := by
    rw [hEq]
    calc
      _ ≤ ∑ i : Fin k, |κ i - κ i / (1 + s * κ i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin k, 2 * K ^ 2 * |s| := Finset.sum_le_sum (fun i _ => (hTerm i).2)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact ⟨hEq, hAbs, hAbs.trans (mul_le_mul_of_nonneg_left hRadius (by positivity))⟩

end Coelestis.Microstructure
