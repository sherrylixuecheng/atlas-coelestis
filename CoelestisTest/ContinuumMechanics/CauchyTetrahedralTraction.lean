import Coelestis.ContinuumMechanics.CauchyTetrahedralTraction

namespace Coelestis.ContinuumMechanics

open scoped BigOperators

-- Zero traction satisfies action–reaction, tetrahedral force balance and
-- local torque balance.
example :
    ∃! σ : Matrix (Fin 3) (Fin 3) ℝ,
      σ.transpose = σ ∧ ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → σ.mulVec n = 0 := by
  exact cauchy_stress_of_tetrahedral_balance (fun _ => 0)
    (by simp) (by simp) (by ext i; fin_cases i <;> simp [cauchyTractionCouple])

-- Isotropic tangential-free traction has no coordinate couple.
example (p : ℝ) : cauchyTractionCouple (fun n => -p • n) = 0 := by
  ext i
  fin_cases i <;> norm_num [cauchyTractionCouple, cauchyAxis, Pi.single_apply]

end Coelestis.ContinuumMechanics
