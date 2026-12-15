-- YangMillsTarget snapshot of `lattice/Counting.lean` (working repository); text identical to the source except this line and the import lines.
import Mathlib

/-! # The counting hypothesis shared by the strong-coupling proofs

`AnimalBound G K`: in the graph `G`, the number of connected vertex sets of size `n` containing a given vertex is
at most `K ^ n` ("lattice animals"). `lattice/Animals.lean` proves it for bounded-degree graphs; the area-law
and clustering proofs take it as a hypothesis for the plaquette adjacency graph. -/

namespace YangMills.Strong
open Classical

/-- The connected vertex sets of size `n` containing `v`. -/
noncomputable def animals {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (n : ℕ) : Finset (Finset V) :=
  Finset.univ.filter fun S : Finset V => v ∈ S ∧ S.card = n ∧ (G.induce (S : Set V)).Connected

def AnimalBound {V : Type*} [Fintype V] (G : SimpleGraph V) (K : ℝ) : Prop :=
  ∀ (v : V) (n : ℕ), ((animals G v n).card : ℝ) ≤ K ^ n

end YangMills.Strong
