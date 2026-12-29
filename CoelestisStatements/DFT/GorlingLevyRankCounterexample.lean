import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# DF-19 · Rank obstruction to a local fixed-density branch

In a two-site, one-particle system the reference occupies site zero. The reference Hamiltonian
is diagonal with energies zero and one, and the interaction exchanges the sites. The density
observables are the site projectors, and only the potential on site one can vary.

The unpinned projector annihilates the reference, so its potential direction has zero linear
response. Fixed density at site one forces that component of the state to vanish, and
intermediate normalization fixes the other component. The eigenvalue equation at site one then
forces the coupling to vanish, independent of the potential.

This finite example tests dropping the rank hypothesis from the local branch theorem.
Catalogue id: DF-19. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.DFT

namespace GorlingLevyRankCounterexample

abbrev State := EuclideanSpace ℂ (Fin 2)

noncomputable def reference : State := EuclideanSpace.single 0 1

noncomputable def referenceHamiltonian : State →L[ℂ] State :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (Matrix.diagonal ![0, 1])

noncomputable def interaction : State →L[ℂ] State :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 1; 1, 0]

/-- The site-one projector is also the reference Hamiltonian in this model. -/
noncomputable def siteDensity : Option Unit → State →L[ℂ] State
  | none => ContinuousLinearMap.id ℂ State - referenceHamiltonian
  | some _ => referenceHamiltonian

/-- The specialization of `glPinnedPotential` with the only adjustable site indexed by `Unit`.
The sum has one summand and the coefficient of the `none` site is pinned to zero. -/
noncomputable def pinnedPotential (u : Unit → ℝ) : State →L[ℝ] State :=
  u () • (siteDensity (some ())).restrictScalars ℝ

/-- The normalized density used in the branch theorem, evaluated at a site of this model. -/
noncomputable def normalizedDensity (r : Option Unit) (ψ : State) : ℝ :=
  (⟪ψ, siteDensity r ψ⟫_ℂ).re / ‖ψ‖ ^ 2

end GorlingLevyRankCounterexample

open GorlingLevyRankCounterexample

/-- All the hypotheses of the finite fixed-density branch theorem at reference energy zero
and particle number one hold except rank. At every nonzero coupling and for every pinned
potential, the eigenvalue equation, reference normalization and fixed densities are incompatible. -/
theorem gorlingLevy_rank_counterexample :
    reference ≠ 0 ∧
    (∀ x y, ⟪referenceHamiltonian x, y⟫_ℂ = ⟪x, referenceHamiltonian y⟫_ℂ) ∧
    referenceHamiltonian reference = ((0 : ℝ) : ℂ) • reference ∧
    (∀ w, referenceHamiltonian w = ((0 : ℝ) : ℂ) • w → ∃ z : ℂ, w = z • reference) ∧
    (∀ w, ⟪reference, w⟫_ℂ = 0 → w ≠ 0 →
      0 < (⟪w, referenceHamiltonian w - ((0 : ℝ) : ℂ) • w⟫_ℂ).re) ∧
    (∀ r x y, ⟪siteDensity r x, y⟫_ℂ = ⟪x, siteDensity r y⟫_ℂ) ∧
    (∀ x, (∑ r, siteDensity r x) = ((1 : ℝ) : ℂ) • x) ∧
    ¬ (∀ u : Unit → ℝ, (∃ z : ℂ, pinnedPotential u reference =
      z • reference) → u = 0) ∧
    ∀ (t : ℝ), t ≠ 0 → ∀ u : Unit → ℝ,
      ¬ ∃ (ψ : State) (energy : ℂ),
        ((referenceHamiltonian.restrictScalars ℝ) + t • (interaction.restrictScalars ℝ) -
          pinnedPotential u) ψ = energy • ψ ∧
        ⟪reference, ψ⟫_ℂ = ⟪reference, reference⟫_ℂ ∧
        ∀ r, normalizedDensity r ψ = normalizedDensity r reference := by
  sorry

end Coelestis.DFT
