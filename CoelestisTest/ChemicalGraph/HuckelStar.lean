import Coelestis.ChemicalGraph.HuckelStar

/-! # The four-leaf star has radial levels two and minus two at unit hopping. -/
namespace CoelestisTest.ChemicalGraph

open Coelestis.ChemicalGraph Matrix

private def radial : Option (Fin 4) → ℝ := fun i ↦ i.elim 2 (fun _ ↦ 1)

example : starHuckel 4 0 1 *ᵥ radial = (2 : ℝ) • radial := by
  have h := ((starHuckel_modes (n := 4) (by decide) 0 1).1 2 (by norm_num)).2
  unfold radial
  simpa using h

example : (starHuckel 4 0 1 *ᵥ radial) none = 4 := by
  rw [(starHuckel_action 0 1 radial).1]
  norm_num [radial, Finset.sum_const]

end CoelestisTest.ChemicalGraph
