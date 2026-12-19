import Coelestis.StatMech.OneDIsingCorrelation

/-! Non-vacuity and an interior-pair known answer for SM-100. -/

namespace CoelestisTest.StatMech

open ComparatorChallenges.OneDIsingCorrelation

example : ModelAssumptions (N := 1) 1 1 ∧
    0 < ∑ σ : Fin (1 + 1) → Bool, weight (N := 1) 1 1 σ :=
  correlationDecay_witness

example (J : ℝ) : corr (N := 3) J 1 1 2 = Real.tanh J := by
  have h := Coelestis.StatMech.ising_open_chain_correlation_decay
    3 J 1 ⟨by decide, one_pos⟩ 1 2 (by decide)
  simpa using h

end CoelestisTest.StatMech
