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

example : (∑ i ∈ ({0} : Finset (Fin 2)), (1 / 2 : ℝ)) = 1 / 2 := by simp

end Coelestis.QuantumInformation
