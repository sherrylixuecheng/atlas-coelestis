import Coelestis.QuantumFieldTheory.GellMannLowEndpointTracking

/-!
# Endpoint tracking checks (QF-31)

A one-level comparison exhibits zero leakage. A constant state with phase
minus one normalizes to the known eigenvector one, with eigenvalue three.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

example :
    ‖(1 : ℂ) - (1 : ℂ →L[ℂ] ℂ) 1‖ ≤ (0 : ℝ) * ‖(1 : ℂ)‖ := by
  apply gellMannLow_endpoint_leakage (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 1 0
  · simp
  · intro x
    simp
  · simp
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))
  · simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (1 : ℂ →L[ℂ] ℂ)) atTop (𝓝 1))
  · simp

example :
    Tendsto (fun _ : ℝ => (-1 : ℂ)⁻¹ • (-1 : ℂ)) atTop (𝓝 (1 : ℂ)) ∧
      ((3 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 1 = 3 := by
  have h := gellMannLow_normalized_eigenline_limit atTop
    (fun _ : ℝ => (-1 : ℂ)) 1 ((3 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 1 1 3
    (by simp) (by simp) (fun x => ⟨x, by simp [smul_eq_mul]⟩) (by simp)
    (by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0)))
  exact ⟨by simpa using h.2.1, by simpa using h.2.2.2⟩

end CoelestisTest.QuantumFieldTheory
