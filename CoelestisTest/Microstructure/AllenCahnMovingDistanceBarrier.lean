import Coelestis.Microstructure.AllenCahnMovingDistanceBarrier

/-! A translating planar interface and a known Laplacian of a nonlinear scalar profile. -/

set_option autoImplicit false

open Filter Set InnerProductSpace
open scoped Topology Laplacian

namespace CoelestisTest.Microstructure

open Coelestis.Microstructure

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def normal : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0

private noncomputable def coordinate : Plane →L[ℝ] ℝ := innerSL ℝ normal

private noncomputable def distance (p : ℝ × Plane) : ℝ := coordinate p.2 - p.1

private theorem coordinateGradient (x : Plane) : gradient coordinate x = normal := by
  rw [gradient, ContinuousLinearMap.fderiv]
  exact (toDual ℝ Plane).symm_apply_apply normal

private theorem coordinateLaplacian (x : Plane) : (Δ (coordinate : Plane → ℝ)) x = 0 := by
  have hF : fderiv ℝ (coordinate : Plane → ℝ) = fun _ ↦ coordinate :=
    funext fun _ ↦ coordinate.fderiv
  simp [ForMathlib.laplacian_eq_sum_fderiv_fderiv, hF]

example (x : Plane) : (Δ (fun y ↦ coordinate y ^ 2)) x = 2 := by
  have hDiff : Differentiable ℝ (fun r : ℝ ↦ r ^ 2) :=
    differentiable_id.pow _
  have hDeriv : deriv (fun r : ℝ ↦ r ^ 2) = fun r ↦ 2 * r := by
    funext r
    convert (hasDerivAt_pow 2 r).deriv using 1
    norm_num
  have hSecond : Differentiable ℝ (deriv (fun r : ℝ ↦ r ^ 2)) := by
    rw [hDeriv]
    exact differentiable_id.const_mul 2
  have hLap := allenCahn_laplacian_comp_scalar (fun r : ℝ ↦ r ^ 2) coordinate x
    coordinate.contDiff.contDiffAt (Filter.Eventually.of_forall hDiff) (hSecond _)
  rw [hDeriv, coordinateGradient, coordinateLaplacian,
    show ‖normal‖ = 1 from (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0] at hLap
  have hLinear : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 (coordinate x) := by
    simpa using (hasDerivAt_id (coordinate x)).const_mul (2 : ℝ)
  rw [hLinear.deriv] at hLap
  simpa using hLap

example (ε : ℝ) (hε : 0 < ε) (p : ℝ × Plane) :
    allenCahnProfileResidual ε (fun q ↦ allenCahnWave ε (distance q - q.1)) p ≤ 0 ∧
      0 ≤ allenCahnProfileResidual ε (fun q ↦ allenCahnWave ε (distance q + q.1)) p := by
  have hTime (q : ℝ × Plane) : HasDerivAt (fun s ↦ distance (s, q.2)) (-1) q.1 :=
    (hasDerivAt_id q.1).const_sub (coordinate q.2)
  have hSpace (q : ℝ × Plane) :
      ContDiffAt ℝ 2 (fun y ↦ distance (q.1, y)) q.2 :=
    (coordinate.contDiff.sub contDiff_const).contDiffAt
  have hGrad (q : ℝ × Plane) : gradient (fun y ↦ distance (q.1, y)) q.2 = normal := by
    change gradient (fun y ↦ coordinate y - q.1) q.2 = normal
    simp only [gradient, fderiv_sub_const]
    exact coordinateGradient q.2
  have hLap (q : ℝ × Plane) : (Δ (fun y ↦ distance (q.1, y))) q.2 = 0 := by
    have hConst : ContDiffAt ℝ 2 (fun _ : Plane ↦ q.1) q.2 := contDiffAt_const
    have hCoordinate : ContDiffAt ℝ 2 coordinate q.2 := coordinate.contDiff.contDiffAt
    have hSub := hCoordinate.laplacian_sub hConst
    change (Δ (fun y ↦ distance (q.1, y))) q.2 =
      (Δ (coordinate : Plane → ℝ)) q.2 - (Δ (fun _ : Plane ↦ q.1)) q.2 at hSub
    simpa [coordinateLaplacian] using hSub
  have hBarrier := allenCahn_moving_distance_barriers ε 0 1 distance univ hε
    (fun q _ ↦ (hTime q).differentiableAt) (fun q _ ↦ hSpace q)
    (fun q _ ↦ by rw [hGrad, show ‖normal‖ = 1 from
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0, one_pow])
    (fun q _ ↦ by rw [(hTime q).deriv, hLap]; norm_num) p (mem_univ p)
  simpa only [one_mul, zero_add] using hBarrier

end CoelestisTest.Microstructure
