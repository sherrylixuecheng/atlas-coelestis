import CoelestisStatements.GeneralRelativity.SchwarzschildKruskalKillingHorizonAssembly

/-!
# GR-22 · Normalized horizon generator at mass one

At the right future-sheet point `(T,X,θ,φ) = (2,2,π/2,0)`, the radius is two,
the normalized generator is `(1/2,1/2,0,0)`, and its nonaffinity is `1/4`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.GeneralRelativity

example :
    let y : Fin 4 → ℝ := ![2, 2, π / 2, 0]
    let K := schwarzschildKruskalTimeKilling 1 y
    kruskalR 1 (y 1 ^ 2 - y 0 ^ 2) = 2 ∧ K = ![(1 / 2 : ℝ), 1 / 2, 0, 0] ∧
    IsLoweredGeodesicAt (kruskalMetric 1) y K
      (fun i => fderiv ℝ (fun x => schwarzschildKruskalTimeKilling 1 x i) y K -
        (1 / 4 : ℝ) * K i) := by
  intro y K
  have hy : y ∈ kruskalDomain := by
    change (2 : ℝ) ^ 2 - (2 : ℝ) ^ 2 < 1 ∧ 0 < π / 2 ∧ π / 2 < π
    exact ⟨by norm_num, by positivity, by linarith [pi_pos]⟩
  obtain ⟨hRadius, _, _, _, hAccel⟩ :=
    schwarzschild_kruskal_future_horizon_nonaffinity (M := 1) (by norm_num) hy rfl
      (show (0 : ℝ) < 2 by norm_num)
  refine ⟨by simpa using hRadius, ?_, by simpa [K] using hAccel⟩
  funext j
  fin_cases j <;> norm_num [K, y, schwarzschildKruskalTimeKilling]

end Coelestis.GeneralRelativity
