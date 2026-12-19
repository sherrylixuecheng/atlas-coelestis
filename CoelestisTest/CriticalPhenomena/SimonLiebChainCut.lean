import Coelestis.CriticalPhenomena.SimonLiebChainCut

open Coelestis.CriticalPhenomena

example : simonChainCorrelation [1 / 2, 1 / 3] = 1 / 6 := by
  rw [simon_chain_correlation_product]
  norm_num
