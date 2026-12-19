import Mathlib

/-!
# QF-03 · Convergent cubic Euclidean loop integral

The on-shell Pauli projection uses the cubic denominator
`(‖k‖² + D)³` with a strictly positive Feynman-parameter denominator
`D`. The four-dimensional radial reduction gives the squared-radius
integral below, with the angular normalization for `d⁴k/(2π)⁴`. An
explicit primitive yields both its cutoff error and its limit. The
Euclidean rotation and identification of this integral in the vertex
amplitude are separate.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Squared-radius cutoff integral of the cubic Euclidean denominator. -/
noncomputable def schwingerRadialLoop (D cutoff : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..cutoff, u / (u + D) ^ 3

theorem schwinger_radial_loop_cutoff {D cutoff : ℝ}
    (hD : 0 < D) (hCutoff : 0 ≤ cutoff) :
    schwingerRadialLoop D cutoff =
      1 / (2 * D) - (cutoff + D)⁻¹ + (D / 2) * ((cutoff + D)⁻¹) ^ 2 := by
  sorry

/-- The radial loop with the four-dimensional angular and Fourier factors. -/
theorem schwinger_radial_loop_limit {D : ℝ} (hD : 0 < D) :
    Tendsto (fun cutoff => schwingerRadialLoop D cutoff / (16 * Real.pi ^ 2))
      atTop (𝓝 (1 / (32 * Real.pi ^ 2 * D))) := by
  sorry

end Coelestis.QuantumFieldTheory
