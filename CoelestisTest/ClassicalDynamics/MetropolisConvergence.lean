import Coelestis.ClassicalDynamics.MetropolisConvergence

/-!
# Tests for the finite Metropolis convergence corollary

A two-state chain with target weights `(1, 2)` and the uniform proposal `1/2`.
Known answers: the uphill-in-weight step `0 → 1` is always accepted (`1/2`), the step
`1 → 0` is accepted with probability `1/2` (`1/4`), and the target law is `(1/3, 2/3)`.
Non-vacuity: all hypotheses of the convergence theorem hold for this chain.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics.Test

open Coelestis.ClassicalDynamics Filter Topology Matrix

private noncomputable def w : Fin 2 → ℝ := ![1, 2]
private noncomputable def u : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2

example : metropolisMatrix w u 0 1 = 1 / 2 := by
  simp [metropolisMatrix, FQChem.StatePrep.VariationalOptimization.VariationalMonteCarlo.metropolis,
    FQChem.StatePrep.VariationalOptimization.VariationalMonteCarlo.move, w, u]

example : metropolisMatrix w u 1 0 = 1 / 4 := by
  simp [metropolisMatrix, FQChem.StatePrep.VariationalOptimization.VariationalMonteCarlo.metropolis,
    FQChem.StatePrep.VariationalOptimization.VariationalMonteCarlo.move, w, u]
  norm_num

example : targetLaw w 0 = 1 / 3 := by
  simp [targetLaw, w, Fin.sum_univ_two]
  norm_num

/-- Non-vacuity: the hypotheses of `metropolis_tendsto_targetLaw` hold together. -/
example : Tendsto (fun n => ![1, 0] ᵥ* metropolisMatrix w u ^ n) atTop (𝓝 (targetLaw w)) :=
  metropolis_tendsto_targetLaw w u
    (fun x => by fin_cases x <;> norm_num [w])
    (fun _ _ => by norm_num [u])
    (fun _ _ => rfl)
    (fun _ => by simp [u])
    ![1, 0] (by simp [Fin.sum_univ_two])

/-- Non-vacuity of the Boltzmann rate: `β = 1`, energies `(0, 1)`, floor `ε = 1/2`, gap `Δ = 1`. -/
example (n : ℕ) :
    ∑ x, |(![1, 0] ᵥ* metropolisMatrix (fun x => Real.exp (-(1 * (![0, 1] : Fin 2 → ℝ) x))) u ^ n) x
        - targetLaw (fun x => Real.exp (-(1 * (![0, 1] : Fin 2 → ℝ) x))) x|
      ≤ (1 - (Fintype.card (Fin 2) : ℝ) * (1 / 2 * Real.exp (-(1 * 1)))) ^ n
        * ∑ x, |(![1, 0] : Fin 2 → ℝ) x
            - targetLaw (fun x => Real.exp (-(1 * (![0, 1] : Fin 2 → ℝ) x))) x| :=
  metropolis_boltzmann_l1_geometric ![0, 1] zero_le_one u
    (fun _ _ => by norm_num [u]) (fun _ _ => rfl)
    (fun _ => by simp [u])
    (fun _ _ => le_rfl)
    (fun x y => by fin_cases x <;> fin_cases y <;> norm_num)
    ![1, 0] (by simp [Fin.sum_univ_two]) n

end Coelestis.ClassicalDynamics.Test
