import Coelestis.ChemicalEngineering.Fick

/-!
# Tests for CE-06 · Fick's laws of diffusion

1. **Known answer, first law**: the linear profile `c(x) = 3 − 2x` with `D = 5` carries the
   flux `J = −5 · (−2) = 10`.
2. **The hypotheses of CE-06.1/CE-06.3 can hold together**: `c(t, x) = 2Dt + x²` satisfies
   `∂c/∂t = 2D = −∂J/∂x` for the constant coefficient `D`, so the theorems apply and give
   `∂c/∂t = D · 2`.
3. **CE-06.4 applies, and the steady state is not automatic**: `c(x) = 1 + 4x` is steady with
   `D = 2`; `c(x) = x²` is not.
4. **Known answer, slab**: a membrane of thickness `L = 2` with `D = 3` between `c₁ = 5` and
   `c₂ = 1`, linear profile `c(x) = 5 − 2x`, carries the flux `3 · 4 / 2 = 6`.
5. **Point source**: `M = 2`, `D = 1`, `t = 1` gives a solution of total amount `2`.
-/

namespace Coelestis.ChemicalEngineering.FickTest

open Coelestis.ChemicalEngineering Coelestis.DefectsDiffusion Coelestis.Nonequilibrium Set

private lemma deriv_affine (a b : ℝ) : deriv (fun y : ℝ => a + b * y) = fun _ => b := by
  funext y
  exact ((hasDerivAt_id y).const_mul b |>.const_add a).deriv.trans (by simp)

/-- Test 1: the flux of `3 − 2x` with `D = 5` is `10`. -/
example (x : ℝ) : intrinsicFlux (fun _ => 5) (fun y => 3 + (-2) * y) x = 10 := by
  rw [intrinsicFlux, deriv_affine]; norm_num

/-- Test 2: the profile `c(t, x) = 2Dt + x²`. -/
private def quad (D : ℝ) (s y : ℝ) : ℝ := 2 * D * s + y ^ 2

/-- Test 2: `quad D` satisfies continuity with Fick's flux and constant `D`. -/
private lemma quadratic_continuity (D t x : ℝ) :
    HasDerivAt (fun s => quad D s x)
      (-deriv (intrinsicFlux (fun _ => D) (quad D t)) x) t := by
  have hJ : intrinsicFlux (fun _ => D) (quad D t) = fun y => -D * (2 * y) := by
    funext y
    simp only [intrinsicFlux]
    congr 1
    exact ((hasDerivAt_pow 2 y).const_add (2 * D * t)).deriv.trans (by ring)
  rw [hJ]
  have hd : deriv (fun y : ℝ => -D * (2 * y)) x = -D * 2 :=
    (((hasDerivAt_id x).const_mul 2).const_mul (-D)).deriv.trans (by ring)
  rw [hd]
  have h := ((hasDerivAt_id t).const_mul (2 * D)).add_const (x ^ 2)
  convert h using 1
  · funext s; simp [quad]
  · ring

example (D t x : ℝ) :
    HasDerivAt (fun s => quad D s x) (D * deriv (deriv (quad D t)) x) t :=
  fick_second_law_const (quadratic_continuity D t x)

example (D t x : ℝ) :
    HasDerivAt (fun s => quad D s x) (deriv (fun y => D * deriv (quad D t) y) x) t :=
  fick_second_law (D := fun _ _ => D) (quadratic_continuity D t x)

/-- Test 2 (known answer): the second law evaluates to `∂c/∂t = D · 2`. -/
example (D t x : ℝ) : HasDerivAt (fun s => quad D s x) (D * 2) t := by
  have h := fick_second_law_const (quadratic_continuity D t x)
  have h1 : deriv (quad D t) = fun y => 2 * y := funext fun y =>
    ((hasDerivAt_pow 2 y).const_add (2 * D * t)).deriv.trans (by ring)
  have h2 : deriv (fun y : ℝ => 2 * y) x = 2 :=
    ((hasDerivAt_id x).const_mul 2).deriv.trans (by ring)
  rwa [h1, h2] at h

/-- Test 3: `1 + 4x` is a steady profile for `D = 2`. -/
example : ∀ x, deriv (intrinsicFlux (fun _ => (2 : ℝ)) (fun y => 1 + 4 * y)) x = 0 :=
  (steady_state_affine_iff (by norm_num) (by fun_prop)).mpr ⟨1, 4, fun _ => rfl⟩

/-- Test 3 (continued): `x²` is not steady for `D = 2`. -/
example : ¬ ∀ x, deriv (intrinsicFlux (fun _ => (2 : ℝ)) (fun y => y ^ 2)) x = 0 := by
  rw [steady_state_affine_iff (by norm_num) (by fun_prop)]
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  norm_num at h0 h1 h2
  linarith

/-- Test 4: slab of thickness `2`, `D = 3`, faces at `5` and `1`: flux `6`. -/
example : ∀ x ∈ Ioo (0 : ℝ) 2, intrinsicFlux (fun _ => 3) (fun y => 5 + (-2) * y) x = 6 := by
  have hss : ∀ x ∈ Ioo (0 : ℝ) 2,
      deriv (intrinsicFlux (fun _ => (3 : ℝ)) (fun y => 5 + (-2) * y)) x = 0 := fun x _ =>
    (steady_state_affine_iff (by norm_num) (by fun_prop)).mpr ⟨5, -2, fun _ => rfl⟩ x
  have h := slab_flux (D := 3) (c₁ := 5) (c₂ := 1) (by norm_num) (by fun_prop)
    (by fun_prop) hss (by norm_num) (by norm_num)
  intro x hx
  rw [h x hx]; norm_num

/-- Test 5: the point source with `M = 2`, `D = 1` at `t = 1` has total amount `2`. -/
example : ∫ y, 2 * heatKernel 1 1 y = 2 :=
  (point_source (M := 2) (x := 0) one_pos one_pos).2

end Coelestis.ChemicalEngineering.FickTest
