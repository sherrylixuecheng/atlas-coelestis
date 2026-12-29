import CoelestisShared.SimpleEigenpairBranch

/-!
# QM-07 · A local eigenbranch at a simple first-order split

In a finite-dimensional real block eigenproblem, the unperturbed operator
acts by the scalar E₀ on the first block and has no E₀ eigenvector on the
complementary block. A simple eigenvalue of the perturbation compressed to
the first block gives a local eigenbranch of the full perturbed operator.
The complement can mix with the separated level.

This is a C¹ existence theorem at a specified simple first-order split.
It does not require a supplied eigenbranch. Repeated first-order shifts
and general complex analytic diagonalization remain outside this version.
-/

set_option autoImplicit false

open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFoundations

variable {G Q : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- A simple eigenvalue ν of the first-order block A, with a separated
complement D₀, occurs as the energy derivative of an actual local branch.
The derivative of its complementary component is the complementary resolvent
applied to the off-diagonal perturbation of the starting vector. -/
theorem exists_degenerate_simple_split_branch
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ Q]
    (A : G →L[ℝ] G) (B : Q →L[ℝ] G) (C : G →L[ℝ] Q)
    (D₀ D₁ : Q →L[ℝ] Q) (E₀ ν : ℝ) (u₀ : G)
    (hSeparated : (E₀ • ContinuousLinearMap.id ℝ Q - D₀).IsInvertible)
    (hSym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hNonzero : u₀ ≠ 0) (hEig : A u₀ = ν • u₀)
    (hSimple : ∀ w, A w = ν • w → ∃ a : ℝ, w = a • u₀) :
    ∃ u : ℝ → G, ∃ z : ℝ → Q, ∃ e : ℝ → ℝ,
      u 0 = u₀ ∧ z 0 = 0 ∧ e 0 = E₀ ∧
      ContDiffAt ℝ 1 u 0 ∧ ContDiffAt ℝ 1 z 0 ∧ ContDiffAt ℝ 1 e 0 ∧
      HasDerivAt e ν 0 ∧
      HasDerivAt z ((E₀ • ContinuousLinearMap.id ℝ Q - D₀).inverse (C u₀)) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        E₀ • u t + t • (A (u t) + B (z t)) = e t • u t ∧
        D₀ (z t) + t • (C (u t) + D₁ (z t)) = e t • z t ∧
        ⟪u₀, u t⟫_ℝ = ⟪u₀, u₀⟫_ℝ := by
  sorry

end Coelestis.QuantumFoundations
