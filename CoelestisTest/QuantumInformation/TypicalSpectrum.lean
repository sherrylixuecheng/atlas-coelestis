import Coelestis.QuantumInformation.TypicalSpectrum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Two equally weighted eigenvectors saturate the dimension bound. -/

namespace Coelestis.QuantumInformation

example : (Finset.univ : Finset (Fin 2)).card ≤ 2 := by
  have h := typical_spectrum_card_le (fun _ : Fin 2 => (1 / 2 : ℝ))
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])
    Finset.univ (hLower := by positivity) (fun _ _ => le_rfl)
  norm_num at h ⊢

/-- Unequal spectrum `(1/2, 1/3, 1/6)` with threshold `1/3`: the two retained eigenvalues
obey `2 ≤ 1 / (1/3) = 3`. -/
example : (({0, 1} : Finset (Fin 3)).card : ℝ) ≤ 1 / (1 / 3) :=
  typical_spectrum_card_le ![1 / 2, 1 / 3, 1 / 6]
    (fun i => by fin_cases i <;> simp <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num) {0, 1} (by norm_num)
    (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp <;> norm_num)

/-- Known answer for the retained-mass bound at `upper = 1/4`: the retained mass `5/6`
is bounded by the heavy mass `1/2 + 1/3` plus `2 · 1/4`. -/
example : ∑ i ∈ ({0, 1} : Finset (Fin 3)), ![(1 / 2 : ℝ), 1 / 3, 1 / 6] i ≤
    (∑ i ∈ Finset.univ.filter (fun i => (1 / 4 : ℝ) < ![(1 / 2 : ℝ), 1 / 3, 1 / 6] i),
      ![(1 / 2 : ℝ), 1 / 3, 1 / 6] i) + (({0, 1} : Finset (Fin 3)).card : ℝ) * (1 / 4) :=
  retained_spectrum_mass_le _ (fun i => by fin_cases i <;> simp <;> norm_num) _ (by norm_num)

end Coelestis.QuantumInformation
