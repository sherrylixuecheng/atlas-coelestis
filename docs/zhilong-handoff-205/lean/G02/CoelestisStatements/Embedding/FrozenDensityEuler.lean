import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.Deriv.Add

import Mathlib.LinearAlgebra.BilinearMap

/-!
# EM-08 · Euler equation of frozen-density embedding with the nonadditive functional

Densities live in a real vector space `X`. The kinetic functional is `Ts`, all remaining
contributions (external, Hartree, exchange–correlation) are collected in `G`, and the
environment density `b` is fixed. The embedding functional of the active density `a` is
`Ts a + Tnad a b + Ts b + G (a + b)` with `Tnad a b = Ts (a+b) - Ts a - Ts b`.

If `a` is a local minimum along every direction that preserves the particle number, and the
functionals have linear directional derivatives there, then some `μ` satisfies
`Ts'[a] η + (Ts'[a+b] - Ts'[a]) η + G'[a+b] η = μ (number η)` for every direction `η`.
The bracket is the directional derivative of the nonadditive functional.

Explicit hypotheses: two-sided variations in all number-preserving directions are admissible
near `a` (`hMin`), and the directional derivatives are linear. The first cannot be dropped, see
`boundary_minimum_not_stationary`. Not covered: verification of these hypotheses for the exact
continuum functionals, existence of a minimizer, and the orbital subsystem Kohn–Sham equations.
Catalogue id: EM-08. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Embedding

open Filter Topology

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Nonadditive part of a density functional. -/
def nonadditive (Ts : X → ℝ) (a b : X) : ℝ := Ts (a + b) - Ts a - Ts b

/-- Embedding energy of the active density `a` in the frozen environment `b`. -/
def frozenEmbeddingEnergy (Ts G : X → ℝ) (b a : X) : ℝ :=
  Ts a + nonadditive Ts a b + Ts b + G (a + b)

/-- Directional derivative of the nonadditive functional in the active density. -/
theorem nonadditive_hasDerivAt (Ts : X → ℝ) (a b η : X) {dA dAB : ℝ}
    (hA : HasDerivAt (fun t : ℝ => Ts (a + t • η)) dA 0)
    (hAB : HasDerivAt (fun t : ℝ => Ts (a + b + t • η)) dAB 0) :
    HasDerivAt (fun t : ℝ => nonadditive Ts (a + t • η) b) (dAB - dA) 0 := by
  sorry

/-- Embedding Euler equation at a constrained minimum with two-sided variations. -/
theorem frozen_density_euler (Ts G : X → ℝ) (number : X →ₗ[ℝ] ℝ) (a b : X)
    (LA LAB LG : X →ₗ[ℝ] ℝ)
    (hA : ∀ η, number η = 0 → HasDerivAt (fun t : ℝ => Ts (a + t • η)) (LA η) 0)
    (hAB : ∀ η, number η = 0 → HasDerivAt (fun t : ℝ => Ts (a + b + t • η)) (LAB η) 0)
    (hG : ∀ η, number η = 0 → HasDerivAt (fun t : ℝ => G (a + b + t • η)) (LG η) 0)
    (hMin : ∀ η, number η = 0 → ∀ᶠ t : ℝ in 𝓝 0,
      frozenEmbeddingEnergy Ts G b a ≤ frozenEmbeddingEnergy Ts G b (a + t • η)) :
    ∃ μ : ℝ, ∀ η, LA η + (LAB η - LA η) + LG η = μ * number η := by
  sorry

/-- A minimum on the boundary of the nonnegative two-site densities with a linear energy:
`(1,0)` minimizes `x₀ + 2 x₁` at unit number, but the site derivatives `1` and `2` are not
equal to a common multiplier. -/
theorem boundary_minimum_not_stationary :
    (∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → x 0 + x 1 = 1 → (1 : ℝ) ≤ x 0 + 2 * x 1) ∧
      ¬ ∃ μ : ℝ, ∀ η : Fin 2 → ℝ, η 0 + 2 * η 1 = μ * (η 0 + η 1) := by
  sorry

end Coelestis.Embedding
