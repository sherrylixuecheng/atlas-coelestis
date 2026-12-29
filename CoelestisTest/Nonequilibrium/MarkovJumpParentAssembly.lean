import Coelestis.Nonequilibrium.MarkovJumpParentAssembly
import CoelestisTest.Nonequilibrium.MarkovJumpUniformization
import CoelestisTest.Nonequilibrium.MarkovJumpCurrentUncertainty

/-!
# NE-16 · The stationary uniformized TUR on the biased three-state ring

The clockwise and counterclockwise rates are `2` and `1`. At the exact escape rate `Λ = 3`,
the skeleton has zero holding probability. At time `1`, the current has mean `1` and variance
`3`, and total entropy production is `log 2`, so the ratio bound reads `2 / log 2 ≤ 3`.
-/

set_option autoImplicit false

open Coelestis.Nonequilibrium
open scoped BigOperators Matrix

namespace CoelestisTest.MarkovJumpParentAssembly

open CoelestisTest.MarkovJumpUniformization

example : uniformizedKernel ringQ 3 (0 : Fin 3) 0 = 0 := by
  norm_num [uniformizedKernel, ringQ, Matrix.one_apply]

example : 2 / Real.log 2 ≤ 3 := by
  have hEsc (x : Fin 3) : -ringQ x x ≤ 3 := by
    fin_cases x <;> norm_num [ringQ]
  have hMean : jumpCurrentMean ringQ ringπ ringD 3 1 = 1 :=
    CoelestisTest.MarkovJumpCurrentUncertainty.ring_mean 1 (by norm_num)
  have hVar : jumpCurrentVariance ringQ ringπ ringD 3 1 = 3 :=
    (CoelestisTest.MarkovJumpCurrentUncertainty.ring_variance 1 zero_le_one).trans (mul_one 3)
  have hEntropy : markovEntropyRate ringQ ringπ = Real.log 2 :=
    CoelestisTest.MarkovJumpCurrentUncertainty.ring_entropy
  obtain ⟨_, _, _, _, _, hRatio⟩ :=
    markov_jump_uniformized_stationary_tur ringQ ringπ ringD 3 1 ring_off ring_row ring_irr
      ring_rev ring_norm ring_stat ring_anti (by norm_num) hEsc (by norm_num)
  have hMeanNe : jumpCurrentMean ringQ ringπ ringD 3 1 ≠ 0 := by
    rw [hMean]
    norm_num
  have hEntropyPos : 0 < (1 : ℝ) * markovEntropyRate ringQ ringπ := by
    rw [hEntropy, one_mul]
    exact Real.log_pos (by norm_num)
  simpa [hMean, hVar, hEntropy] using hRatio hMeanNe hEntropyPos

end CoelestisTest.MarkovJumpParentAssembly
