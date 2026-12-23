import Coelestis.GeneralRelativity.GeodesicDeviation
import Lightlike.GR.Schwarzschild

/-!
# Tests for GR-19 · Geodesic deviation (Jacobi) equation

* **Flat plane.** For the constant identity metric on `ℝ²` and the fan of straight lines
  `x(t, s) = (t, t s)` through the origin, the deviation vector is `J = (0, t)` and the Jacobi
  equation gives `D_t D_t J = 0`.
* **Unit sphere.** In the chart `(θ, φ)` with `g = diag(1, sin² θ)` on `0 < θ < π`, the meridians
  `x(t, s) = (t, s)` are geodesics. Their deviation vector `J = ∂_φ` is a normal Jacobi field.
  A direct computation from the definitions gives `D_t D_t J = −J`, the known answer
  `J'' = −K J` with Gaussian curvature `K = 1`. These data satisfy every hypothesis of
  `jacobi_equation` (non-vacuity witness). Combined with the theorem they give
  `R(J, T) T = J`.
-/

open Lightlike Matrix Real Filter Topology Set
open scoped ContDiff

noncomputable section

namespace Coelestis.GeneralRelativity.Test

/-! ## Flat plane -/

/-- Straight lines through the origin, `x(t, s) = (t, t s)`. -/
private def fan (q : ℝ × ℝ) : Fin 2 → ℝ := ![q.1, q.1 * q.2]

/-- The constant Euclidean metric on `ℝ²`. -/
private def flatMetric : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1

private theorem flatMetric_isCoordMetric : IsCoordMetric flatMetric univ :=
  isCoordMetric_const (G := 1) Matrix.transpose_one (by rw [Matrix.det_one]; exact isUnit_one)

private theorem christoffel_flat (k i j : Fin 2) : christoffel flatMetric k i j = fun _ => 0 :=
  christoffel_const 1 k i j

private theorem riemann_flat (ρ σ μ ν : Fin 2) (x : Fin 2 → ℝ) : riemann flatMetric ρ σ μ ν x = 0 :=
  riemann_const 1 ρ σ μ ν x

private theorem tangentT_fan (q : ℝ × ℝ) : tangentT fan q = ![1, q.2] := by
  ext k; fin_cases k <;> simp [tangentT, fan]

private theorem deviationJ_fan (q : ℝ × ℝ) : deviationJ fan q = ![0, q.1] := by
  ext k; fin_cases k <;> simp [deviationJ, fan]

private theorem fan_contDiff : ContDiffOn ℝ 3 fan univ :=
  (contDiff_pi.2 fun k => by fin_cases k <;> simp [fan] <;> fun_prop).contDiffOn

private theorem fan_geodesic (q : ℝ × ℝ) : covDt flatMetric fan (tangentT fan) q = 0 := by
  ext k
  simp [covDt, christoffel_flat, tangentT_fan]

/-- Flat known answer: the deviation of straight lines grows linearly, `D_t D_t J = 0`. -/
private theorem flat_jacobi (q : ℝ × ℝ) :
    covDt flatMetric fan (covDt flatMetric fan (deviationJ fan)) q = 0 := by
  rw [jacobi_equation flatMetric_isCoordMetric isOpen_univ fan_contDiff (fun _ _ => mem_univ _)
    (fun q _ => fan_geodesic q) (mem_univ q)]
  ext ρ
  simp [riemann_flat]

/-! ## Unit sphere -/

/-- Diagonal entries `(1, sin² θ)` of the round metric in the chart `(θ, φ)`. -/
private def sphereD (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![1, sin (y 0) ^ 2]

/-- The round metric `dθ² + sin² θ dφ²` of the unit sphere. -/
private def sphereMetric (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal (sphereD y)

/-- The chart `0 < θ < π`. -/
private def sphereChart : Set (Fin 2 → ℝ) := {y | 0 < y 0 ∧ y 0 < π}

/-- Meridians `φ = s`, parametrized by arc length `θ = t`. -/
private def meridians (q : ℝ × ℝ) : Fin 2 → ℝ := ![q.1, q.2]

/-- Parameters whose meridian point lies in the chart. -/
private def meridianDomain : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < π}

private theorem sphereChart_isOpen : IsOpen sphereChart :=
  isOpen_Ioo.preimage (continuous_apply 0)

private theorem meridianDomain_isOpen : IsOpen meridianDomain :=
  isOpen_Ioo.preimage continuous_fst

private theorem sphereD_ne {y : Fin 2 → ℝ} (hy : y ∈ sphereChart) (i : Fin 2) : sphereD y i ≠ 0 := by
  have := sin_pos_of_pos_of_lt_pi hy.1 hy.2
  fin_cases i
  · simp [sphereD]
  · simpa [sphereD] using this.ne'

private theorem sphereMetric_isCoordMetric : IsCoordMetric sphereMetric sphereChart :=
  isCoordMetric_diagonal sphereD sphereChart_isOpen
    (fun i => by
      fin_cases i
      · simpa [sphereD] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Fin 2 → ℝ => (1 : ℝ)) _)
      · simpa [sphereD] using
          (by fun_prop : ContDiff ℝ ∞ fun y : Fin 2 → ℝ => sin (y 0) ^ 2).contDiffOn)
    (fun _ hy i => sphereD_ne hy i)

private theorem pd_sin_sq (y : Fin 2 → ℝ) (j : Fin 2) :
    pd j (fun y : Fin 2 → ℝ => sin (y 0) ^ 2) y =
      if j = 0 then 2 * sin (y 0) * cos (y 0) else 0 := by
  have h : HasFDerivAt (fun y : Fin 2 → ℝ => sin (y 0) ^ 2) _ y :=
    hasFDerivAt_coord (n := 2) (0 : Fin 2) ((hasDerivAt_sin (y 0)).pow 2)
  simp only [pd, h.fderiv]
  fin_cases j <;> simp

/-- Christoffel symbols of the round sphere: `Γ^θ_{φφ} = −sin θ cos θ`,
`Γ^φ_{θφ} = Γ^φ_{φθ} = cot θ`, all others zero. -/
private theorem sphere_christoffel {y : Fin 2 → ℝ} (hy : y ∈ sphereChart) (k i j : Fin 2) :
    christoffel sphereMetric k i j y =
      if k = 0 ∧ i = 1 ∧ j = 1 then -(sin (y 0) * cos (y 0))
      else if k = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then cos (y 0) / sin (y 0)
      else 0 := by
  have hs := sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have e : christoffel sphereMetric k i j y = _ :=
    christoffel_diagonal sphereD y (fun i => sphereD_ne hy i) k i j
  rw [e]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [sphereD, pd_sin_sq, pd_const] <;> field_simp

private theorem tangentT_meridians (q : ℝ × ℝ) : tangentT meridians q = ![1, 0] := by
  ext k; fin_cases k <;> simp [tangentT, meridians]

private theorem deviationJ_meridians (q : ℝ × ℝ) : deviationJ meridians q = ![0, 1] := by
  ext k; fin_cases k <;> simp [deviationJ, meridians]

private theorem meridians_zero (q : ℝ × ℝ) : meridians q 0 = q.1 := rfl

private theorem meridians_mem {q : ℝ × ℝ} (hq : q ∈ meridianDomain) : meridians q ∈ sphereChart := by
  simpa [sphereChart, meridians, meridianDomain] using hq

private theorem meridians_contDiff : ContDiffOn ℝ 3 meridians meridianDomain :=
  (contDiff_pi.2 fun k => by fin_cases k <;> simp [meridians] <;> fun_prop).contDiffOn

private theorem meridians_geodesic {q : ℝ × ℝ} (hq : q ∈ meridianDomain) :
    covDt sphereMetric meridians (tangentT meridians) q = 0 := by
  ext k
  simp [covDt, tangentT_meridians, Fin.sum_univ_two, sphere_christoffel (meridians_mem hq), meridians_zero]

private theorem covDt_deviationJ_meridians {q : ℝ × ℝ} (hq : q ∈ meridianDomain) :
    covDt sphereMetric meridians (deviationJ meridians) q = ![0, cos q.1 / sin q.1] := by
  ext k
  fin_cases k <;>
    simp [covDt, tangentT_meridians, deviationJ_meridians, Fin.sum_univ_two,
      sphere_christoffel (meridians_mem hq), meridians_zero]

/-- Sphere known answer: along the meridians the normal Jacobi field `J = ∂_φ` obeys
`D_t D_t J = −K J` with `K = 1`. -/
private theorem sphere_jacobi_known {p : ℝ × ℝ} (hp : p ∈ meridianDomain) :
    covDt sphereMetric meridians (covDt sphereMetric meridians (deviationJ meridians)) p =
      -deviationJ meridians p := by
  have hs := sin_pos_of_pos_of_lt_pi hp.1 hp.2
  rw [covDt_congr (W := fun q => ![0, cos q.1 / sin q.1])
    (eventually_of_mem (meridianDomain_isOpen.mem_nhds hp)
      fun q hq => covDt_deviationJ_meridians hq)]
  have hd : HasDerivAt (fun τ => cos τ / sin τ)
      ((-sin p.1 * sin p.1 - cos p.1 * cos p.1) / sin p.1 ^ 2) p.1 :=
    (hasDerivAt_cos p.1).div (hasDerivAt_sin p.1) hs.ne'
  ext k
  fin_cases k
  · simp [covDt, tangentT_meridians, deviationJ_meridians, Fin.sum_univ_two,
      sphere_christoffel (meridians_mem hp), meridians_zero]
  · simp [covDt, tangentT_meridians, deviationJ_meridians, Fin.sum_univ_two,
      sphere_christoffel (meridians_mem hp), meridians_zero, hd.deriv]
    field_simp
    nlinarith [sin_sq_add_cos_sq p.1]

/-- The theorem applies to the meridians, and with the direct computation it gives
`R(J, T) T = J`: sectional curvature one. -/
private theorem sphere_curvature_term {p : ℝ × ℝ} (hp : p ∈ meridianDomain) (ρ : Fin 2) :
    ∑ σ, ∑ μ, ∑ ν, riemann sphereMetric ρ σ μ ν (meridians p) * tangentT meridians p σ *
      deviationJ meridians p μ * tangentT meridians p ν = deviationJ meridians p ρ := by
  have h := jacobi_equation sphereMetric_isCoordMetric meridianDomain_isOpen meridians_contDiff
    (fun _ hq => meridians_mem hq) (fun _ hq => meridians_geodesic hq) hp
  rw [sphere_jacobi_known hp] at h
  have := congrFun h ρ
  simp only [Pi.neg_apply, neg_inj] at this
  exact this.symm

end Coelestis.GeneralRelativity.Test
