import CoelestisStatements.QuantumFieldTheory.KallenLehmannEuclideanVariance

/-! QF-20 · Exact slopes for a two-level spectrum and a zero-weight level. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private def energies : Fin 2 → ℝ := ![1, 3]
private def equalWeights : Fin 2 → ℝ := ![1, 1]
private def lowestOnly : Fin 2 → ℝ := ![2, 0]

private theorem equal_weights_nonneg (i : Fin 2) : 0 ≤ equalWeights i := by
  fin_cases i <;> norm_num [equalWeights]

example : deriv (finiteEuclideanEffectiveEnergy energies equalWeights) 0 = -1 := by
  rw [(finite_euclidean_effective_energy_derivative energies equalWeights equal_weights_nonneg 0
    (by norm_num [equalWeights]) 0).deriv]
  norm_num [finiteEuclideanEnergyVariance, finiteEuclideanEffectiveEnergy,
    finiteEuclideanCorrelator, energies, equalWeights, Fin.sum_univ_two]

example : deriv (finiteEuclideanEffectiveEnergy energies lowestOnly) 0 = 0 := by
  have hNonneg : ∀ i, 0 ≤ lowestOnly i := by
    intro i
    fin_cases i <;> norm_num [lowestOnly]
  rw [(finite_euclidean_effective_energy_derivative energies lowestOnly hNonneg 0
    (by norm_num [lowestOnly]) 0).deriv]
  norm_num [finiteEuclideanEnergyVariance, finiteEuclideanEffectiveEnergy,
    finiteEuclideanCorrelator, energies, lowestOnly, Fin.sum_univ_two]

example (t : ℝ) : deriv (finiteEuclideanEffectiveEnergy energies equalWeights) t < 0 := by
  apply (finite_euclidean_effective_energy_deriv_neg_iff energies equalWeights
    equal_weights_nonneg 0 (by norm_num [equalWeights]) t).2
  exact ⟨0, 1, by norm_num [equalWeights], by norm_num [equalWeights], by norm_num [energies]⟩

end Coelestis.QuantumFieldTheory
