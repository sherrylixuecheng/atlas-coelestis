import CoelestisStatements.CriticalPhenomena.FSSInfiniteVolumeLimit
import CoelestisShared.CriticalPhenomena.FSSInfiniteVolumeBox
import GibbsMeasure.Model.Ising
import GibbsMeasure.Potential.NearestNeighbour

/-!
# CP-18 · Vector-spin box energy as a nearest-neighbour Hamiltonian

The FSS box energy is the Hamiltonian of the vendored symmetrised
nearest-neighbour potential on the lattice graph. The bond interaction is
`β/2` times the squared distance between the vector spins. Every bond that
meets the volume occurs twice in the FSS ordered sum, including a bond
crossing its boundary. The potential counts that bond once.

The equality covers arbitrary cube-valued exterior configurations. No
unit-length hypothesis is needed for this energy identity.

Catalogue family CP-18. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory MeasureTheory.GibbsMeasure

namespace Coelestis.CriticalPhenomena

/-- The vector-spin bond potential corresponding to FSS inverse temperature `β`.
The parameter is included in the potential, so the Gibbs specification uses
inverse temperature one. -/
noncomputable def fssIVVectorPotential (d N : ℕ) (β : ℝ) :
    Potential (Fin d → ℤ) (Fin N → Set.Icc (-1 : ℝ) 1) :=
  Potential.nearestNeighbourSym (latticeGraph d) fun u v =>
    β / 2 * ∑ k, ((u k : ℝ) - (v k : ℝ)) ^ 2

/-- The FSS energy and the vendored nearest-neighbour Hamiltonian agree on
every finite volume and configuration. -/
theorem fssIVBoxEnergy_eq_vectorHamiltonian {d N : ℕ} (β : ℝ)
    (Λ : Finset (Fin d → ℤ)) (η : fssIVConfig d N) :
    fssIVBoxEnergy β Λ η = (fssIVVectorPotential d N β).hamiltonian Λ η := by
  sorry

end Coelestis.CriticalPhenomena
