import Coelestis.Elasticity.KelvinCartesianRadius
import Coelestis.Elasticity.KelvinNavierResidual

/-!
# EA-21 · The Kelvin displacement solves the Navier equation off the pole

Use the Cartesian inverse-radius derivatives and differentiate the
complete point-force tensor, including both products with the spatial
coordinates. The resulting Hessian equals the previously contracted jet.
This proves the classical Navier equation at every nonzero point for the
normalized Kelvin displacement. The distribution at the pole remains
separate.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

private def deltaK (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- The normalized Cartesian displacement from the Kelvin Green tensor. -/
noncomputable def kelvinDisplacement (μ ν : ℝ) (F x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ((3 - 4 * ν) * F i * kelvinInvRadius x +
      x i * (∑ l, x l * F l) * kelvinInvRadius x ^ 3) /
    (16 * Real.pi * μ * (1 - ν))

/-- Cartesian partial derivative of a scalar field, along a coordinate line. -/
noncomputable def kelvinPartial (f : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f (kelvinTranslate x j t)) 0

private theorem kelvinTranslate_zero (x : Fin 3 → ℝ) (j : Fin 3) :
    kelvinTranslate x j 0 = x := by funext i; simp [kelvinTranslate]

private theorem kelvin_coordinate_deriv (x : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => kelvinTranslate x j t i) (deltaK i j) 0 := by
  simpa [kelvinTranslate, deltaK] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const (deltaK i j)).const_add (x i))

private theorem kelvin_linear_deriv (F x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun t => ∑ l, kelvinTranslate x j t l * F l) (F j) 0 := by
  apply (HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
    (kelvin_coordinate_deriv x l j).mul_const (F l)).congr_deriv
  simp [deltaK, ite_mul, Finset.sum_ite_eq']

private theorem kelvin_displacement_first (μ ν : ℝ) (F x : Fin 3 → ℝ) (i j : Fin 3)
    (hx : 0 < ∑ l, x l ^ 2) :
    kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j x =
      let w := kelvinInvRadius x
      let s := ∑ l, x l * F l
      let wj := -x j * w ^ 3
      ((3 - 4 * ν) * F i * wj + (deltaK i j * s + x i * F j) * w ^ 3 +
        x i * s * (3 * w ^ 2 * wj)) / (16 * Real.pi * μ * (1 - ν)) := by
  let w := kelvinInvRadius x
  have hw := kelvin_invRadius_partial x j hx
  have h := ((hw.const_mul ((3 - 4 * ν) * F i)).add
    (((kelvin_coordinate_deriv x i j).mul (kelvin_linear_deriv F x j)).mul (hw.pow 3))).div_const
      (16 * Real.pi * μ * (1 - ν))
  change deriv (fun t => kelvinDisplacement μ ν F (kelvinTranslate x j t) i) 0 = _
  simp only [kelvinDisplacement]
  convert h.deriv using 1
  all_goals
    try simp only [Pi.mul_apply, Pi.pow_apply, kelvinTranslate_zero,
      show (3 : ℕ) - 1 = 2 from rfl, Nat.cast_ofNat]
    ring

/-- The full Cartesian mixed derivative equals the contracted Kelvin jet. -/
theorem kelvin_displacement_mixed_partial
    (μ ν : ℝ) (F x : Fin 3 → ℝ) (i j k : Fin 3) (hx : 0 < ∑ l, x l ^ 2) :
    kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j) k x =
      kelvinHessianJet (3 - 4 * ν) (kelvinInvRadius x) x F i j k /
        (16 * Real.pi * μ * (1 - ν)) := by
  let path := kelvinTranslate x k
  let w := fun t => kelvinInvRadius (path t)
  let wj := fun t => kelvinPartial kelvinInvRadius j (path t)
  let s := fun t => ∑ l, path t l * F l
  let A := 16 * Real.pi * μ * (1 - ν)
  have hw := kelvin_invRadius_partial x k hx
  have hwj := kelvin_invRadius_mixed_partial x j k hx
  have hijk := kelvin_coordinate_deriv x i k
  have hs := kelvin_linear_deriv F x k
  have hder :
      HasDerivAt
        (fun t => ((3 - 4 * ν) * F i * wj t +
          (deltaK i j * s t + path t i * F j) * w t ^ 3 +
          path t i * s t * (3 * w t ^ 2 * wj t)) / A)
        (kelvinHessianJet (3 - 4 * ν) (kelvinInvRadius x) x F i j k / A) 0 := by
    have h := ((((hwj.const_mul ((3 - 4 * ν) * F i)).add
      (((hs.const_mul (deltaK i j)).add (hijk.mul_const (F j))).mul (hw.pow 3))).add
      ((hijk.mul hs).mul (((hw.pow 2).const_mul 3).mul hwj))).div_const A)
    apply h.congr_deriv
    have hJet : kelvinHessianJet (3 - 4 * ν) (kelvinInvRadius x) x F i j k =
        let w := kelvinInvRadius x
        let s := ∑ l, x l * F l
        let wj := -x j * w ^ 3
        let wk := -x k * w ^ 3
        let wjk := 3 * x j * x k * w ^ 5 - deltaK j k * w ^ 3
        (3 - 4 * ν) * F i * wjk + (deltaK i j * F k + deltaK i k * F j) * w ^ 3 +
          3 * (deltaK i j * s + x i * F j) * w ^ 2 * wk +
          3 * (deltaK i k * s + x i * F k) * w ^ 2 * wj +
            x i * s * (6 * w * wj * wk + 3 * w ^ 2 * wjk) := rfl
    simp only [hJet, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, kelvinTranslate_zero,
      show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat,
      (kelvin_invRadius_partial x j hx).deriv]
    simp only [deltaK]
    ring
  change deriv (fun t => kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j (path t)) 0 = _
  apply (hder.congr_of_eventuallyEq ?_).deriv
  have hc : Continuous (fun t => ∑ l, path t l ^ 2) := by unfold path kelvinTranslate; fun_prop
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ∑ l, path t l ^ 2 :=
    continuousAt_const.eventually_lt hc.continuousAt (by simpa [path, kelvinTranslate_zero] using hx)
  filter_upwards [ht] with t ht
  have h := kelvin_displacement_first μ ν F (path t) i j ht
  have hW := (kelvin_invRadius_partial (path t) j ht).deriv
  change wj t = _ at hW
  rw [hW]
  exact h

/-- The actual Cartesian derivatives satisfy the isotropic Navier equation off the pole. -/
theorem kelvin_off_pole_navier (μ ν : ℝ) (F x : Fin 3 → ℝ)
    (hx : 0 < ∑ l, x l ^ 2) (i : Fin 3) :
    (1 - 2 * ν) * (∑ j, kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j) j x) +
      (∑ j, kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y j) j) i x) = 0 := by
  have hRadius : (∑ j, x j ^ 2) * kelvinInvRadius x ^ 2 = 1 := by
    unfold kelvinInvRadius
    rw [inv_pow, Real.sq_sqrt hx.le, mul_inv_cancel₀ hx.ne']
  simp_rw [kelvin_displacement_mixed_partial μ ν F x _ _ _ hx]
  rw [← Finset.sum_div, ← Finset.sum_div, ← mul_div_assoc, ← add_div,
    kelvin_navier_jet_zero ν _ x F hRadius i, zero_div]

end Coelestis.Elasticity
