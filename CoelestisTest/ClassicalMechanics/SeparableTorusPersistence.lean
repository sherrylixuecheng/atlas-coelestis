import Coelestis.ClassicalMechanics.SeparableTorusPersistence

/-! For one mode with K(I) = I²/2 and P(I) = I, the original action I = 1
continues as I(ε) = 1 - ε with unchanged frequency 1. -/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Filter
open scoped Topology

private theorem quadratic_deriv (a : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2) a a := by
  have hsquare : HasDerivAt (fun x : ℝ => x ^ 2) (2 * a) a := by
    simpa using HasDerivAt.fun_pow (hasDerivAt_id a) 2
  have hhalf : 2 * a / 2 = a := by ring
  simpa only [hhalf] using hsquare.div_const 2

example : ∃ A : ℝ → Fin 1 → ℝ, A 0 = (fun _ => 1) ∧ ContinuousAt A 0 ∧
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, 0 < A ε i ∧ A ε i = 1 - ε := by
  have hQuadratic : deriv (fun x : ℝ => x ^ 2 / 2) = fun x => x :=
    funext (fun a => (quadratic_deriv a).deriv)
  have hLinear : deriv (fun x : ℝ => x) = fun _ => 1 :=
    funext (fun a => (hasDerivAt_id a).deriv)
  obtain ⟨A, hA₀, hA, hε⟩ := radial_separableTori_persist
    (fun _ : Fin 1 => fun x : ℝ => x ^ 2 / 2) (fun _ x => x) (fun _ => 1)
    (fun _ => by norm_num)
    (fun _ => Eventually.of_forall (fun a => (quadratic_deriv a).differentiableAt))
    (fun _ => Eventually.of_forall (fun a => (hasDerivAt_id a).differentiableAt))
    (fun _ => by rw [hQuadratic]; exact contDiffAt_id)
    (fun _ => by rw [hLinear]; exact contDiffAt_const)
    (fun _ => by simp [hQuadratic, hLinear])
  refine ⟨A, hA₀, hA, hε.mono (fun ε ⟨hpos, hderiv⟩ i => ⟨hpos i, ?_⟩)⟩
  have h := (hderiv i).unique
    ((quadratic_deriv (A ε i)).add ((hasDerivAt_id (A ε i)).const_mul ε))
  simp only [hQuadratic, mul_one] at h
  linarith

end Coelestis.ClassicalMechanics

namespace STTest
open Coelestis.ClassicalMechanics Filter
open scoped Topology

private theorem quadratic_deriv (a : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2) a a := by
  have hsquare : HasDerivAt (fun x : ℝ => x ^ 2) (2 * a) a := by
    simpa using HasDerivAt.fun_pow (hasDerivAt_id a) 2
  have hhalf : 2 * a / 2 = a := by ring
  simpa only [hhalf] using hsquare.div_const 2

-- Two modes with actions (2, 3): each continues as I_i(ε) = I_i - ε.
example : ∃ A : ℝ → Fin 2 → ℝ, A 0 = ![2, 3] ∧ ContinuousAt A 0 ∧
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, 0 < A ε i ∧ A ε i = ![2, 3] i - ε := by
  have hQuadratic : deriv (fun x : ℝ => x ^ 2 / 2) = fun x => x :=
    funext (fun a => (quadratic_deriv a).deriv)
  have hLinear : deriv (fun x : ℝ => x) = fun _ => 1 :=
    funext (fun a => (hasDerivAt_id a).deriv)
  obtain ⟨A, hA₀, hA, hε⟩ := radial_separableTori_persist
    (fun _ : Fin 2 => fun x : ℝ => x ^ 2 / 2) (fun _ x => x) ![2, 3]
    (fun i => by fin_cases i <;> norm_num)
    (fun _ => Eventually.of_forall (fun a => (quadratic_deriv a).differentiableAt))
    (fun _ => Eventually.of_forall (fun a => (hasDerivAt_id a).differentiableAt))
    (fun _ => by rw [hQuadratic]; exact contDiffAt_id)
    (fun _ => by rw [hLinear]; exact contDiffAt_const)
    (fun _ => by simp [hQuadratic, hLinear])
  refine ⟨A, hA₀, hA, hε.mono (fun ε ⟨hpos, hderiv⟩ i => ⟨hpos i, ?_⟩)⟩
  have h := (hderiv i).unique
    ((quadratic_deriv (A ε i)).add ((hasDerivAt_id (A ε i)).const_mul ε))
  simp only [hQuadratic, mul_one] at h
  linarith

end STTest
