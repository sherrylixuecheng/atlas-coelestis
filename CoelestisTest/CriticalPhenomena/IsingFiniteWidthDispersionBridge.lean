import Coelestis.CriticalPhenomena.IsingFiniteWidthDispersionBridge

/-! Smoke tests for CP-05 finite-width dispersion sector identity. -/

open scoped BigOperators
namespace Coelestis.CriticalPhenomena

example :
    let eigen : Fin 2 → ℝ := fun _ => Real.exp 3
    let sign : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    let gamma : Fin 2 → ℝ := fun i => if i = 0 then 1 else 2
    (∀ a, sign a ^ 2 = 1) →
      (∀ a, eigen a = sign a * Real.exp (∑ k, gamma k)) →
      ∀ a, eigen a ^ 2 = Real.exp (2 * ∑ k, gamma k) := by
  dsimp
  intro hs hd
  exact ising_finite_width_dispersion_sector_identity _ _ _ hs hd

end Coelestis.CriticalPhenomena
