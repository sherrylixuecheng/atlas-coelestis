import Coelestis.ChemicalEngineering.GraetzNusseltEnclosure

open Coelestis.ChemicalEngineering Set

example : 3.6565 < (7.31359 : ℝ)/2 ∧ (7.31359 : ℝ)/2 < 3.657 := by norm_num

example : ∃ P : ℝ → ℝ, 0 < P (1/2) ∧ P 1 = 0 := by
  obtain ⟨P,K,D,_,_,_,hp,h⟩ := graetz_lower_certificate
  exact ⟨P,(h (1/2) (by constructor <;> norm_num)).2.2.1,hp⟩
