import QM.Finite.GroundState

import Mathlib.Analysis.Real.Sqrt

/-!
# DF-06 · Which one-particle lattice densities are ground-state densities

One particle on a finite set of sites, a real symmetric reference matrix `H0` whose
off-diagonal entries are nonpositive, and an arbitrary real site potential. A normalized
density `ρ`, possibly vanishing on some sites, is the density of a real ground state of
`H0 + diag v` for some `v` if and only if no matrix element of `H0` connects a site with
`ρ = 0` to a site with `ρ ≠ 0`. This contains the boundary case left open by DF-06.2 and
DF-29 for one particle.

Proof sketch. Sufficiency: let `θ = √ρ` on the support and `θ = 1` elsewhere, and choose
`v = -(H0 θ)/θ`. Then `K = H0 + diag v` annihilates `θ > 0` and has nonpositive off-diagonal
entries, so `⟨φ,Kφ⟩ = -½ Σ K_ij θ_i θ_j (φ_i/θ_i - φ_j/θ_j)² ≥ 0`, and `K √ρ = 0`.
Necessity: `|ψ|` is again a ground state, and its eigenvalue equation at a site where it
vanishes is a sum of nonpositive terms equal to zero.

The sign hypothesis cannot be dropped: `frustrated_boundary_density` gives a connected
triangle with positive hopping entries and a ground state vanishing at one site.
Not covered: several particles, complex hopping.
Catalogue id: DF-06. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open QM.Finite Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One-particle ground-state densities of a reference matrix with nonpositive off-diagonal
entries: the density may vanish exactly on sets of sites uncoupled from its support. -/
theorem one_particle_density_representable_iff (H0 : Matrix V V ℝ) (hSymm : H0.IsSymm)
    (hOff : ∀ i j, i ≠ j → H0 i j ≤ 0) (ρ : V → ℝ) (hNonneg : ∀ i, 0 ≤ ρ i)
    (hSum : ∑ i, ρ i = 1) :
    (∃ v ψ : V → ℝ, IsGroundState (H0 + diagonal v) ψ ∧ ∀ i, ψ i ^ 2 = ρ i) ↔
      ∀ i j, ρ i = 0 → ρ j ≠ 0 → H0 i j = 0 := by
  sorry

/-- Reference matrix of a triangle with positive hopping entries. -/
def positiveTriangle : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- With positive hopping entries a ground state may vanish at a site that is coupled to the
support, so the sign hypothesis of the criterion is needed. -/
theorem frustrated_boundary_density :
    IsGroundState positiveTriangle ![1, -1, 0] ∧ positiveTriangle 2 0 ≠ 0 := by
  sorry

end Coelestis.DFT
