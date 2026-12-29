import CoelestisStatements.Microstructure.AllenCahnMovingDistanceBarrier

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
  sorry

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
  sorry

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
  sorry

end Coelestis.Microstructure
