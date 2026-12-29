import Coelestis.ContinuumMechanics.CauchyTetrahedronDegenerateNormals

/-! For the nonzero isotropic traction `T(n) = n`, the hypotheses hold and the
unique stress is the identity. Its action is checked on a coordinate axis,
which has two vanishing components. -/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.ContinuumMechanics

private theorem isotropic_balance (n : Fin 3 → ℝ) :
    n + ∑ i, |n i| • (if 0 ≤ n i then -cauchyAxis i else cauchyAxis i) = 0 := by
  have hAxis (i : Fin 3) :
      |n i| • (if 0 ≤ n i then -cauchyAxis i else cauchyAxis i) = -(n i) • cauchyAxis i := by
    by_cases h : 0 ≤ n i
    · simp [h, abs_of_nonneg, neg_smul]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  simp_rw [hAxis]
  ext i
  simp [cauchyAxis, Pi.single_apply, Finset.sum_apply]

example : ∃! σ : Matrix (Fin 3) (Fin 3) ℝ,
    σ.transpose = σ ∧ ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → σ.mulVec n = n :=
  cauchy_stress_of_nondegenerate_tetrahedral_balance (fun n => n)
    continuous_id.continuousOn (by simp) (fun n _ _ => isotropic_balance n)
    (by ext i; fin_cases i <;> norm_num [cauchyTractionCouple, cauchyAxis, Pi.single_apply])

example (σ : Matrix (Fin 3) (Fin 3) ℝ)
    (hσ : ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → σ.mulVec n = n) :
    σ.mulVec (cauchyAxis 0) = cauchyAxis 0 := by
  apply hσ
  simp [cauchyAxis, Pi.single_apply, Finset.sum_ite_eq']

end Coelestis.ContinuumMechanics
