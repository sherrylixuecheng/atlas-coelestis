import Mathlib.Analysis.Complex.Basic

/-!
# CP-08 · Lee–Yang zeros of a finite open Ising chain

The list contains one edge weight per bond of a nonempty open chain. Aligned
spins have normalized bond weight 1, and opposed spins have bond weight
`a = exp(-2 β J)`. Thus `0 < a ≤ 1` is the finite ferromagnetic range, and
the theorem also permits its endpoint `a = 0`. One spin orientation carries
the common complex fugacity `z` per site and the other has weight 1.
The two partial sums condition on the endpoint spin and can be computed by
prepending one site at a time. General finite graphs and infinite-volume
limits are outside this statement.
-/

namespace Coelestis.CriticalPhenomena

/-- Normalized configuration sums for the two endpoint spin orientations. -/
noncomputable def leeYangChainEnds (z : ℂ) : List ℝ → ℂ × ℂ
  | [] => (1, z)
  | a :: tail =>
    let (p, q) := leeYangChainEnds z tail
    (p + (a : ℂ) * q, z * (q + (a : ℂ) * p))

/-- Reduced partition function of the open chain in a common fugacity. -/
noncomputable def leeYangChainPartition (weights : List ℝ) (z : ℂ) : ℂ :=
  (leeYangChainEnds z weights).1 + (leeYangChainEnds z weights).2

/-- Every zero of the reduced partition function of a ferromagnetic open chain
lies on the unit circle. The edge weights may vary along the chain. -/
theorem leeYangChain_norm_eq_one_of_zero (weights : List ℝ)
    (hWeights : ∀ a ∈ weights, a ∈ Set.Icc (0 : ℝ) 1)
    {z : ℂ} (hZero : leeYangChainPartition weights z = 0) : ‖z‖ = 1 := by
  sorry

end Coelestis.CriticalPhenomena
