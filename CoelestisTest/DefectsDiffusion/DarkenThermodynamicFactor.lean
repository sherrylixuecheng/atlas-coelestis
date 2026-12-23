import Coelestis.DefectsDiffusion.DarkenThermodynamicFactor

/-!
# Tests for Darken's second relation

1. **Known answer, ideal solution**: a constant activity coefficient gives `φ = 1`, so the
   intrinsic diffusivity equals the tracer diffusivity.
2. **Known answer, regular solution**: `ln γ(X) = (1 − X)²` (interaction parameter `Ω/RT = 1`)
   gives `φ(X) = 1 − 2 X (1 − X)`, which is `1/2` at `X = 1/2`.
3. **Known answer, Einstein relation**: `M = 2`, `R = 1`, `T = 3` give `D* = 6`.
4. **The hypotheses can hold together**: `M = c = R = T = 1`, `γ ≡ 1` and the uniform profile
   `x_A ≡ 1/2` satisfy every hypothesis of `mobilityFlux_eq_intrinsicFlux`; two ideal species
   (`γ_A ≡ γ_B ≡ 1`) at `X = 1/2` satisfy those of the Gibbs–Duhem results.

5. **The theorems on these data**: Darken's second relation for a non-uniform profile
   `x_A(y) = (1 + y)/4`, and the Gibbs–Duhem results for the symmetric regular solution.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

/-- Test 1: ideal solution, `φ = 1`. -/
example (X : ℝ) : thermodynamicFactor (fun _ => 1) X = 1 := by
  simp [thermodynamicFactor]

/-- Test 2: regular solution `γ(X) = exp((1 − X)²)` at `X = 1/2` has `φ = 1/2`. -/
example : thermodynamicFactor (fun y => Real.exp ((1 - y) ^ 2)) (1 / 2) = 1 / 2 := by
  have hd : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-1) (1 / 2) := by
    have := ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).pow 2
    convert this using 1
    · funext y; simp
    · norm_num
  simp only [thermodynamicFactor, Real.log_exp, hd.deriv]
  norm_num

/-- Test 3: Einstein relation `D* = M R T`. -/
example : tracerDiffusivity 2 1 3 = 6 := by
  norm_num [tracerDiffusivity]

/-- Test 4: joint witness for `mobilityFlux_eq_intrinsicFlux`. -/
example : (0 : ℝ) < 1 ∧ 0 < (fun _ : ℝ => (1 / 2 : ℝ)) 0 ∧ 0 < (fun _ : ℝ => (1 : ℝ)) (1 / 2) ∧
    DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) (1 / 2) ∧
    DifferentiableAt ℝ (fun _ : ℝ => (1 / 2 : ℝ)) 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, differentiableAt_const _,
    differentiableAt_const _⟩

/-- Test 4 (continued): two ideal species satisfy the Gibbs–Duhem hypothesis at `X = 1/2`. -/
example : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    (1 / 2 : ℝ) * deriv (fun y => Real.log ((fun _ : ℝ => (1 : ℝ)) y)) (1 / 2) +
      (1 - 1 / 2) * deriv (fun y => Real.log ((fun _ : ℝ => (1 : ℝ)) (1 - y))) (1 / 2) = 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp

/-- Test 1 (continued): for ideal species the tracer-form interdiffusion coefficient is
`x_B D_A* + x_A D_B*`, e.g. `3/4 · 3 + 1/4 · 1 = 5/2`. -/
example : darkenInterdiffusivity (3 * thermodynamicFactor (fun _ => 1) (1 / 4))
    (1 * thermodynamicFactor (fun _ => 1) (3 / 4)) (1 / 4) (3 / 4) = 5 / 2 := by
  simp [thermodynamicFactor, darkenInterdiffusivity]
  norm_num

/-- Test 5a: Darken's second relation with `M = c = R = T = 1`, `μ° = 0`, `γ ≡ 1` and the
non-uniform profile `x_A(y) = (1 + y)/4` at `x = 0`. -/
example :
    mobilityFlux 1 1 (fun y => (1 + y) / 4)
        (fun y => chemicalPotential 0 1 1 (fun _ => 1) ((1 + y) / 4)) 0 =
      intrinsicFlux (fun y => tracerDiffusivity 1 1 1 * thermodynamicFactor (fun _ => 1) ((1 + y) / 4))
        (fun y => 1 * ((1 + y) / 4)) 0 :=
  mobilityFlux_eq_intrinsicFlux (μ0 := 0) (γ := fun _ => 1) (xA := fun y => (1 + y) / 4) (x := 0)
    one_pos one_pos one_pos one_pos (by norm_num) (by norm_num) (differentiableAt_const _)
    (by fun_prop)

/-- The symmetric regular solution `ln γ_A(X) = (1 − X)²`, `ln γ_B(X_B) = (1 − X_B)²` satisfies
Gibbs–Duhem at `X = 1/2`: `½·(−1) + ½·1 = 0`. -/
private lemma regular_gibbsDuhem :
    (1 / 2 : ℝ) * deriv (fun y => Real.log ((fun z : ℝ => Real.exp ((1 - z) ^ 2)) y)) (1 / 2) +
      (1 - 1 / 2) * deriv (fun y => Real.log ((fun z : ℝ => Real.exp ((1 - z) ^ 2)) (1 - y)))
        (1 / 2) = 0 := by
  have hd : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-1) (1 / 2) := by
    have := ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).pow 2
    convert this using 1
    · funext y; simp
    · norm_num
  simp only [Real.log_exp, sub_sub_cancel]
  rw [hd.deriv, (hasDerivAt_pow 2 (1 / 2 : ℝ)).deriv]
  norm_num

/-- Test 5b: Gibbs–Duhem gives equal thermodynamic factors for the regular solution. -/
example : thermodynamicFactor (fun z => Real.exp ((1 - z) ^ 2)) (1 / 2) =
    thermodynamicFactor (fun z => Real.exp ((1 - z) ^ 2)) (1 - 1 / 2) :=
  thermodynamicFactor_eq_of_gibbsDuhem (by norm_num) (by norm_num) regular_gibbsDuhem

/-- Test 5c: with `D_A* = 3`, `D_B* = 1` the interdiffusion coefficient factors as the tracer
form times the common thermodynamic factor. -/
example :
    darkenInterdiffusivity (3 * thermodynamicFactor (fun z => Real.exp ((1 - z) ^ 2)) (1 / 2))
        (1 * thermodynamicFactor (fun z => Real.exp ((1 - z) ^ 2)) (1 - 1 / 2)) (1 / 2) (1 - 1 / 2) =
      darkenInterdiffusivity 3 1 (1 / 2) (1 - 1 / 2) *
        thermodynamicFactor (fun z => Real.exp ((1 - z) ^ 2)) (1 / 2) :=
  darkenInterdiffusivity_eq_tracer_mul (by norm_num) (by norm_num) regular_gibbsDuhem


/-- Test 5d: Darken's second relation for the non-ideal regular solution `γ(X) = exp((1 − X)²)`
with the non-uniform profile `x_A(y) = (1 + y)/4` at `x = 0` (`x_A = 1/4`, `γ > 0`). -/
example :
    mobilityFlux 1 1 (fun y => (1 + y) / 4)
        (fun y => chemicalPotential 0 1 1 (fun z => Real.exp ((1 - z) ^ 2)) ((1 + y) / 4)) 0 =
      intrinsicFlux (fun y => tracerDiffusivity 1 1 1 *
          thermodynamicFactor (fun z => Real.exp ((1 - z) ^ 2)) ((1 + y) / 4))
        (fun y => 1 * ((1 + y) / 4)) 0 :=
  mobilityFlux_eq_intrinsicFlux (μ0 := 0) (γ := fun z => Real.exp ((1 - z) ^ 2))
    (xA := fun y => (1 + y) / 4) (x := 0)
    one_pos one_pos one_pos one_pos (by norm_num) (Real.exp_pos _) (by fun_prop) (by fun_prop)

/-- Test 5e (known answer): the regular-solution thermodynamic factor at `X = 1/4` is
`1 + X · (−2(1 − X)) = 1 − 3/8 = 5/8 ≠ 1`, so Test 5d exercises the non-ideal term. -/
example : thermodynamicFactor (fun z => Real.exp ((1 - z) ^ 2)) (1 / 4) = 5 / 8 := by
  have hd : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-(3 / 2)) (1 / 4) := by
    have := ((hasDerivAt_id (1 / 4 : ℝ)).const_sub 1).pow 2
    convert this using 1
    · funext y; simp
    · norm_num
  simp only [thermodynamicFactor, Real.log_exp]
  rw [hd.deriv]
  norm_num

end Coelestis.DefectsDiffusion.Test
