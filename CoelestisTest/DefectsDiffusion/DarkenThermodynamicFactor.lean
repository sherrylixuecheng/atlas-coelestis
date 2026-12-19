import CoelestisStatements.DefectsDiffusion.DarkenThermodynamicFactor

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

This file imports the statement module while the proof is pending; switch the import to
`Coelestis.DefectsDiffusion.DarkenThermodynamicFactor` when the proof lands.
-/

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

end Coelestis.DefectsDiffusion.Test
