import Coelestis.CondensedMatter.LiebMattisDimer

/-!
# Checks of the antiferromagnetic spin-half dimer (CD-51)

Known answers: the unnormalized singlet `(0, 1, −1, 0)` has norm² 2, exchange
energy `−3/2 = −(3/4)·2` and zero total spin; the triplet `|↑↑⟩` has energy `1/4`.
Non-vacuity: at `J = 1` the ground-state theorem certifies the singlet as a
minimizer through its equality clause, and rules the triplet out.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

-- Unnormalized singlet with Rayleigh energy −3/4 at unit exchange.
example :
    dimerNormSq (![0, 1, -1, 0] : Fin 4 → ℝ) = 2 ∧
    dimerExchangeEnergy 1 ![0, 1, -1, 0] = -3 / 2 ∧
    dimerTotalSpinSq ![0, 1, -1, 0] = 0 := by
  refine ⟨by norm_num [dimerNormSq], by norm_num [dimerExchangeEnergy], ?_⟩
  ext i
  fin_cases i <;> norm_num [dimerTotalSpinSq]

-- A triplet state has strictly higher Rayleigh energy and nonzero total spin.
example :
    dimerExchangeEnergy 1 ![1, 0, 0, 0] = 1 / 4 ∧
    dimerTotalSpinSq ![1, 0, 0, 0] = ![2, 0, 0, 0] := by
  refine ⟨by norm_num [dimerExchangeEnergy], ?_⟩
  ext i
  fin_cases i <;> norm_num [dimerTotalSpinSq]

/-- The theorem's equality clause certifies the singlet as a ground state at `J = 1`. -/
example : dimerExchangeEnergy 1 ![0, 1, -1, 0] =
    -(3 * 1 / 4) * dimerNormSq (![0, 1, -1, 0] : Fin 4 → ℝ) := by
  refine ((dimer_exchange_ground_singlet one_pos ![0, 1, -1, 0]).2).2 ?_
  ext i
  fin_cases i <;> norm_num [dimerTotalSpinSq]

/-- The triplet `|↑↑⟩` is not a ground state: its total spin is nonzero. -/
example : dimerExchangeEnergy 1 ![1, 0, 0, 0] ≠
    -(3 * 1 / 4) * dimerNormSq (![1, 0, 0, 0] : Fin 4 → ℝ) := by
  intro h
  have hS := ((dimer_exchange_ground_singlet one_pos ![1, 0, 0, 0]).2).1 h
  have h0 := congrFun hS 0
  norm_num [dimerTotalSpinSq] at h0

end Coelestis.CondensedMatter
