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

namespace LYTest
open Coelestis.CriticalPhenomena

-- ω = -1/2 + (√3/2) i is a root of 1 + z + z².
private noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem ω_root : (1 : ℂ) + ω + ω ^ 2 = 0 := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext <;> simp [ω, pow_two] <;> nlinarith

-- Open chain with one bond a = 1/2: Z = 1 + z + z², root ω on the unit circle.
example : leeYangChainPartition [1 / 2] ω = 0 ∧ ‖ω‖ = 1 := by
  have hZero : leeYangChainPartition [1 / 2] ω = 0 := by
    simp only [leeYangChainPartition, leeYangChainEnds]
    rw [← ω_root]; push_cast; ring
  refine ⟨hZero, leeYangChain_norm_eq_one_of_zero [1 / 2] ?_ hZero⟩
  intro a ha
  simp only [List.mem_singleton] at ha
  subst a; norm_num

end LYTest
