import Coelestis.CriticalPhenomena.BerlinKacCubeNearZero

/-! # CP-19 · First shell count and admissible cosine grid -/

set_option autoImplicit false
open Coelestis.CriticalPhenomena Finset
open scoped BigOperators

example : (berlinKacOctantBox 2 \ berlinKacOctantBox 1).card = 7 := by decide

example : (1, 1, 1) ∈ berlinKacOctantBox 2 \ berlinKacOctantBox 1 := by decide

example : (∑ p ∈ berlinKacOctantBox 2 \ berlinKacOctantBox 1,
      (berlinKacOctantGap 1 p)⁻¹) ≤ 7 / (4 / Real.pi ^ 2) := by
  simpa using berlinKac_cosine_octant_mesh_bound 1 1 (by norm_num)
    (by push_cast; linarith [Real.pi_gt_three])
