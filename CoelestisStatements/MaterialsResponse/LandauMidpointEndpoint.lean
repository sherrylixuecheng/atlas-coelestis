import Mathlib

/-!
# MR-20 · Endpoint-safe midpoint expansion for three-dimensional Landau levels

After integrating longitudinal momentum, reverse the order of the occupied
cells so the singular endpoint is at zero. For spacing h and Fermi energy
x + N h with residual x ∈ [0,h], the reduced pressure is the midpoint sum of x sqrt(x). On each cell
write the endpoint square roots as r±d. Subtracting the quadratic correction
leaves an error bounded by 5d⁵. A shifted reciprocal telescopes even at
the first cell and bounds the total error by 3 h² sqrt(h), including a partially filled last cell.
No bound on the third derivative is required.
-/

set_option autoImplicit false
open Real Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

noncomputable def landauMidpointPressure (h x : ℝ) (N : ℕ) : ℝ :=
  h * ∑ j ∈ Finset.range (N + 1), max 0 (x + (j : ℝ) * h - h / 2) *
    √(max 0 (x + (j : ℝ) * h - h / 2))

noncomputable def landauCorrectedPrimitive (h x : ℝ) : ℝ :=
  2 / 5 * (√x) ^ 5 - h ^ 2 / 16 * √x

/-- A telescoping majorant for a single cell, valid also at x = 0. -/
theorem landau_midpoint_cell {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    |landauCorrectedPrimitive h (x + h) - landauCorrectedPrimitive h x -
      h * ((x + h / 2) * √(x + h / 2))| ≤
      h ^ 3 * (1 / (√x + √h) - 1 / (√(x + h) + √h)) := by
  sorry

/-- The Fermi energy is x + N h with residual x in [0,h]. A partial
cell contributes only if its midpoint lies below the Fermi energy. -/
theorem landau_midpoint_error {h x : ℝ} (hh : 0 < h) (hx : x ∈ Set.Icc 0 h) (N : ℕ) :
    |landauCorrectedPrimitive h (x + N * h) - landauMidpointPressure h x N| ≤
      3 * h ^ 2 * √h := by
  sorry

/-- The normalized deficit tends to the orbital coefficient for arbitrary filling phase. -/
theorem landau_midpoint_coefficient {μ : ℝ} (h x : ℕ → ℝ) (N : ℕ → ℕ)
    (hp : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (hx : ∀ n, x n ∈ Set.Icc 0 (h n))
    (ha : ∀ n, x n + (N n : ℝ) * h n = μ) :
    Tendsto (fun n => (2 / 5 * (√μ) ^ 5 - landauMidpointPressure (h n) (x n) (N n)) / h n ^ 2)
      atTop (𝓝 (√μ / 16)) := by
  sorry

/-- One-spin integrated count C E^(3/2), spacing h = 2 m B and two spin
copies. The orbital susceptibility defined by the quadratic grand-potential
coefficient is −1/3 of the MR-19 Pauli coefficient. No differentiation of
a rapidly oscillating remainder is claimed. -/
theorem landau_orbital_to_pauli {μ : ℝ} (C m : ℝ) (h x : ℕ → ℝ) (N : ℕ → ℕ)
    (hp : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (hx : ∀ n, x n ∈ Set.Icc 0 (h n))
    (ha : ∀ n, x n + (N n : ℝ) * h n = μ) :
    Tendsto (fun n => -16 * C * m ^ 2 *
      ((2 / 5 * (√μ) ^ 5 - landauMidpointPressure (h n) (x n) (N n)) / h n ^ 2))
      atTop (𝓝 (-(m ^ 2 * (3 * C * √μ)) / 3)) := by
  sorry

end Coelestis.MaterialsResponse
