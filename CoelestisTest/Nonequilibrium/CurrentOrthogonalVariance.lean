import Coelestis.Nonequilibrium.CurrentOrthogonalVariance

/-!
NE-16 · Zero increments and bounded-corrector limit checks.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

open Filter
open scoped Topology

example : Tendsto (fun n : ℕ => ‖(0 : ℝ) + 0‖ ^ 2 / (n : ℝ)) atTop (𝓝 (0 ^ 2)) := by
  apply current_variance_boundary_limit (fun _ => (0 : ℝ)) (fun _ => 0) 0 0
  · simp
  · simp [tendsto_const_nhds]


example : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end Coelestis.Nonequilibrium

open Coelestis.Nonequilibrium
open scoped BigOperators

example (n : ℕ) : ‖∑ _j ∈ Finset.range n, (0 : ℝ)‖ ^ 2 = (n : ℝ) * 0 :=
  current_orthogonal_variance (fun _ => (0 : ℝ)) 0 (by simp) (by simp) n
