import Coelestis.CriticalPhenomena.LeeYangOpenChain

/-!
# CP-08 · Tests for the finite open Ising chain

The two-spin partition function enumerates the four configurations. The
zero-coupling two-spin chain gives an actual root and a witness to all hypotheses.
-/

namespace Coelestis.CriticalPhenomena

example (a : ℝ) (z : ℂ) :
    leeYangChainPartition [a] z = 1 + 2 * (a : ℂ) * z + z ^ 2 := by
  simp only [leeYangChainPartition, leeYangChainEnds]
  ring

example : ∃ (weights : List ℝ) (z : ℂ),
    (∀ a ∈ weights, a ∈ Set.Icc (0 : ℝ) 1) ∧
      leeYangChainPartition weights z = 0 ∧ ‖z‖ = 1 := by
  have hWeights : ∀ a ∈ ([1] : List ℝ), a ∈ Set.Icc (0 : ℝ) 1 := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    norm_num
  have hZero : leeYangChainPartition [1] (-1) = 0 := by
    norm_num [leeYangChainPartition, leeYangChainEnds]
  exact ⟨[1], -1, hWeights, hZero, leeYangChain_norm_eq_one_of_zero [1] hWeights hZero⟩

end Coelestis.CriticalPhenomena
