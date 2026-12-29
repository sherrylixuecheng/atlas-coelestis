import Coelestis.Elasticity.DislocationPileUpWeakContinuum

/-!
# EA-13 · A bounded nonpolynomial test

The Gaussian test exp(−x²) applies to a family of finite equilibria with
unit interaction, unit drive, and zero pinned coordinate. The existence
theorem supplies every member of the family.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

example :
    ∃ x : (n : ℕ) → Fin (n + 2) → ℝ,
      (∀ n, (x n) 0 = 0) ∧
      Tendsto (fun n => pileUpEmpiricalTest (x n) 1 1 (fun u => Real.exp (-(u ^ 2)))) atTop
        (𝓝 (pileUpContinuumTest (fun u => Real.exp (-(u ^ 2))))) := by
  have h n := (discretePileUp_equilibrium_existsUnique (n + 1) 0 1 1 one_pos one_pos).exists
  choose x hx using h
  refine ⟨x, fun n => (hx n).1, ?_⟩
  apply discretePileUp_bounded_continuous_test_tendsto x 1 1 one_pos one_pos
    (fun n => (hx n).2.1) (fun n => (hx n).2.2) _ (by fun_prop) 1
  intro u
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg u))

end Coelestis.Elasticity
