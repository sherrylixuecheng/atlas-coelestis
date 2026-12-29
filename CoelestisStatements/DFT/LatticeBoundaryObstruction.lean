import QM.Finite.GroundState
import Mathlib.Tactic.NormNum

/-!
# DF-29 · Hopping obstruction to a fully localized lattice ground density

If the normalized one-particle density is concentrated on a single site,
the state vector vanishes at every other site. A hopping entry from
the occupied site to a different site then prevents the vector being
an eigenvector. In a real symmetric one-particle Hamiltonian this
excludes the proposed boundary density from the pure-state
ground-state representation.
-/
namespace Coelestis.DFT

open QM.Finite Matrix

/-- A nonzero hopping from a site prevents a ground-state density concentrated
entirely on that site, even with arbitrary diagonal potentials. -/
theorem hopping_excludes_localized_ground {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) {i j : ι} (hij : j ≠ i) (hHop : H j i ≠ 0)
    {ψ : ι → ℝ} (hSite : ψ i ^ 2 = 1) (hOther : ∀ k, k ≠ i → ψ k ^ 2 = 0) :
    ¬ IsGroundState H ψ := by
  sorry

/-! ### DF-29.2 · Triangle counterexample (appended 2026-12-25 by Claude Opus 5.5 medium) -/

/-- One particle on a triangle: zero site potentials and the same real off-diagonal
matrix element `t` between every pair of distinct sites, i.e. `H = t (J − I)`. -/
def triangleHopping (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ if i = j then 0 else t

/-- The normalized state `(1, −1, 0)/√2`, which vanishes on the third site. -/
noncomputable def triangleNodalState : Fin 3 → ℝ :=
  ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]

/-- **Vanishing at one site is not excluded by hopping.** On the triangle with equal
positive off-diagonal matrix elements `t`, the Hamiltonian `t (J − I)` is symmetric with
every hopping nonzero, yet the normalized ground state `(1, −1, 0)/√2` has density
`(½, ½, 0)`. The ground level is degenerate: `(1, 0, −1)` is a ground state that is not a
multiple of it. -/
theorem triangle_ground_density_vanishes {t : ℝ} (ht : 0 < t) :
    (triangleHopping t).IsSymm ∧ (∀ i j : Fin 3, i ≠ j → triangleHopping t i j ≠ 0) ∧
      triangleNodalState ⬝ᵥ triangleNodalState = 1 ∧
      IsGroundState (triangleHopping t) triangleNodalState ∧
      (fun k ↦ triangleNodalState k ^ 2) = ![1 / 2, 1 / 2, 0] ∧
      IsGroundState (triangleHopping t) ![1, 0, -1] ∧
      ∀ c : ℝ, (![1, 0, -1] : Fin 3 → ℝ) ≠ c • triangleNodalState := by
  sorry

end Coelestis.DFT
