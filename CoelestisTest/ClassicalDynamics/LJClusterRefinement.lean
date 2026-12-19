import Coelestis.ClassicalDynamics.LJClusterRefinement

/-!
# MD-22 · Stationary sublevel witness

The stationary sublevel witness supplies a configuration satisfying both distance bounds.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel
open scoped BigOperators Topology

example : ∃ X : Config 8, CollisionFree X ∧ ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper ∧
    (∀ i j, i ≠ j → (104 / 125 : ℝ) ^ 2 < sqDist X i j) ∧
    ∃ p ∈ unorderedPairs 8, (73 / 50 : ℝ) ^ 2 < sqDist X p.1 p.2 := by
  obtain ⟨X, hfree, hstat, hE⟩ := lj8_stationary_cs_witness
  exact ⟨X, hfree, hE, lj8_stationary_sublevel_separation_refined X hfree hstat hE,
    lj8_stationary_sublevel_has_long_pair X hfree hstat hE⟩

end Coelestis.ClassicalDynamics
