import Coelestis.VibrationRotation.AsymmetricTop

namespace CoelestisTest.VibrationRotation

open Coelestis.VibrationRotation

-- With (A,B,C) = (3,2,1), the K = ±1 block has diagonal 9/2 and coupling 1/2.
-- The diagonal Wang entries are ten and eight, twice the normalised energies.
example :
    asymTopWangEntry 1 3 2 1 1 1 2 2 = 10 ∧
      asymTopWangEntry 1 3 2 1 (-1) (-1) 2 2 = 8 := by
  have hrev : (2 : Fin 3).rev = 0 := by decide
  have hK₀ : symTopK 1 0 = -1 := rfl
  have hK₂ : symTopK 1 2 = 1 := rfl
  have hn : symTopLadder 1 (-1) = Real.sqrt 2 := by norm_num [symTopLadder]
  have hz : symTopLadder 1 0 = Real.sqrt 2 := by norm_num [symTopLadder]
  have hs := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor <;>
    norm_num [asymTopWangEntry, hrev, asymTopHamiltonian, hK₀, hK₂,
      asymTopCoupling, symTopEnergy, hn, hz, hs]

-- The different Wang signs coexist within the odd K sector and do not couple.
example : asymTopWangEntry 1 3 2 1 1 (-1) 2 2 = 0 := by
  exact asymTopWangEntry_eq_zero 1 3 2 1 1 (-1) 2 2 (Or.inl rfl) (Or.inr rfl)
    (Or.inl (by norm_num))

end CoelestisTest.VibrationRotation
