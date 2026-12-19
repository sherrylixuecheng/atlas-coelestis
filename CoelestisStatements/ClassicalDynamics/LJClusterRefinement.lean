import Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness

/-!
# MD-10 · Stationary separation for the spatial eight-particle Lennard–Jones cluster

Use reduced units with unit pair equilibrium distance and unit well depth. For a collision-free
configuration below the Cs trial energy bound, dilation stationarity forces at least one pair
past distance 1.46. The virial identity rewrites the energy as a sum of shifted pair terms.
Bounding the contribution of that long pair separately gives a lower distance bound of 0.832.
A global minimizer satisfies the energy and dilation stationarity hypotheses. The bound concerns
separation and leaves stronger graph-certificate requirements and uniqueness open.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel

/-- At low energy, a dilation-stationary LJ8 configuration has a long pair. -/
theorem lj8_stationary_sublevel_has_long_pair (X : Config 8) (hfree : CollisionFree X)
    (hstat : HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1)
    (hE : ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper) :
    ∃ p ∈ unorderedPairs 8, (73 / 50 : ℝ) ^ 2 < sqDist X p.1 p.2 := by
  sorry

/-- The long pair improves the short-distance bound from the virial energy budget. -/
theorem lj8_stationary_sublevel_separation_refined (X : Config 8) (hfree : CollisionFree X)
    (hstat : HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1)
    (hE : ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper) :
    ∀ i j, i ≠ j → (104 / 125 : ℝ) ^ 2 < sqDist X i j := by
  sorry

/-- Every collision-free global minimizer satisfies the refined separation bound. -/
theorem lj8_global_minimizer_separation_refined (X : Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X) :
    ∀ i j, i ≠ j → (104 / 125 : ℝ) ^ 2 < sqDist X i j := by
  sorry

/-- The LJ₈ energy sublevel contains a collision-free configuration stationary under uniform dilation. -/
theorem lj8_stationary_cs_witness :
    ∃ X : Config 8, CollisionFree X ∧
      HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1 ∧
      ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper := by
  sorry

end Coelestis.ClassicalDynamics
