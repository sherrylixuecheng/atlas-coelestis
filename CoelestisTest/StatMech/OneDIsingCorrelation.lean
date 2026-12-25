import Coelestis.StatMech.OneDIsingCorrelation

/-! Non-vacuity and an interior-pair known answer for SM-38. -/

namespace CoelestisTest.StatMech

open ComparatorChallenges.OneDIsingCorrelation

example : ModelAssumptions (N := 1) 1 1 ∧
    0 < ∑ σ : Fin (1 + 1) → Bool, weight (N := 1) 1 1 σ :=
  correlationDecay_witness

example (J : ℝ) : corr (N := 3) J 1 1 2 = Real.tanh J := by
  have h := Coelestis.StatMech.ising_open_chain_correlation_decay
    3 J 1 ⟨by decide, one_pos⟩ 1 2 (by decide)
  simpa using h

/-- Known answer: the three-site chain at βJ = 0 has 8 configurations of weight one. -/
example : ∑ σ : Fin (2 + 1) → Bool, weight (N := 2) 0 1 σ = 8 := by
  rw [Coelestis.StatMech.ising_open_chain_partition]
  norm_num

/-- At βJ = 0 the free energy per bond is log 2. -/
example : Filter.Tendsto
    (fun N : ℕ => Real.log (∑ σ : Fin (N + 1) → Bool, weight (N := N) 0 1 σ) / N)
    Filter.atTop (nhds (Real.log 2)) := by
  simpa using Coelestis.StatMech.ising_open_chain_free_energy 0 1

end CoelestisTest.StatMech
