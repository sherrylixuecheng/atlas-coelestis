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

end Coelestis.DFT
