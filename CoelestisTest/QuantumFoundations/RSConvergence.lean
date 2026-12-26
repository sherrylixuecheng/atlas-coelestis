import Coelestis.QuantumFoundations.RSConvergence

/-! The convergence hypotheses hold for two levels with unit gap and the swap interaction, and
the first correction has the known value. Draft author: Claude Opus 5.6. Unbuilt. -/

namespace CoelestisTest.QuantumFoundations

open Matrix Coelestis.QuantumFoundations

private theorem swap_bound (x : Fin 2 → ℂ) :
    ‖(!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using norm_le_pi_norm x 1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using norm_le_pi_norm x 0

private theorem gap_bound : ∀ i : Fin 2, i ≠ 0 →
    (1 : ℝ) ≤ |(![0, 1] : Fin 2 → ℝ) 0 - (![0, 1] : Fin 2 → ℝ) i| := by
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · norm_num

/-- Non-vacuity at `z = 1/8`. -/
example : (∑' k, (1 / 8 : ℂ) ^ k * rsState ![0, 1] !![0, 1; 1, 0] 0 k 0) = 1 :=
  (rs_series_eigenpair ![0, 1] !![0, 1; 1, 0] 0 one_pos zero_le_one gap_bound swap_bound
    (by norm_num)).2.2.1

/-- Known answer: the first-order amplitude is `V₁₀ / (e₀ − e₁) = −1`. -/
example : rsState ![0, 1] !![0, 1; 1, 0] 0 1 1 = -1 := by
  rw [rsState]
  simp [rsState, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end CoelestisTest.QuantumFoundations
