import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Mode density of the radiation field in a cube (AM-16)

Version: the Rayleigh–Jeans counting model of standing waves in a cube of edge `L` with
perfectly reflecting walls. A mode is a triple of strictly positive integers `n = (n₁, n₂, n₃)`
(standing wave `sin (n₁ π x / L) sin (n₂ π y / L) sin (n₃ π z / L)`), with frequency
`c |n| / (2 L)`, and every triple carries two transverse polarizations. The number of modes with
frequency at most `ν` is therefore twice the number of lattice points of the positive octant in
the closed ball of radius `2 L ν / c`.

Results.
* `octantLatticeCount_div_cube_tendsto`: the number of positive integer triples with
  `n₁² + n₂² + n₃² ≤ R²`, divided by `R³`, tends to `π / 6` (one eighth of the volume `4π/3` of the
  unit ball) as `R → ∞`.
* `cubeModeCount_div_volume_tendsto`: the number of modes per unit volume with frequency at most
  `ν` tends to `8 π ν³ / (3 c³)` as `L → ∞`.
* `cubeModeCount_band_div_volume_tendsto`: the number of modes per unit volume with frequency in
  `(ν₁, ν₂]` tends to `∫_{ν₁}^{ν₂} 8 π ν² / c³ dν`, so `8 π ν² / c³` is the mode density per unit
  volume and unit frequency that multiplies the mean oscillator energy in Planck's law.

Assumptions: `c > 0` and nonnegative frequencies; the box limit `L → ∞` is taken at fixed
frequency. Not covered: modes with one vanishing index (one polarization each; their number is
`O(L²)` and does not change the limit), other cavity shapes (Weyl's law), error terms of the
lattice count, and the derivation of the field modes from Maxwell's equations.

Proof sketch: Mathlib's `ZLattice.covolume.tendsto_card_le_div` counts points of `ℤ³` in the cone
`{x | ∀ i, 0 < x i}` below the homogeneous function `|x|³`; the limit is the volume of the unit
ball's positive octant, which is one eighth of `4π/3` by three reflections `x i ↦ -x i`.

Catalogue: AM-16.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Filter Topology MeasureTheory Real

/-- Number of triples of strictly positive integers `(n₁, n₂, n₃)` with `n₁² + n₂² + n₃² ≤ R²`:
the lattice points of the positive octant in the closed ball of radius `R`. -/
noncomputable def octantLatticeCount (R : ℝ) : ℕ :=
  Nat.card {n : Fin 3 → ℕ // (∀ i, 0 < n i) ∧ ∑ i, ((n i : ℕ) : ℝ) ^ 2 ≤ R ^ 2}

/-- Rayleigh–Jeans count of electromagnetic standing-wave modes with frequency at most `ν` in a
cube of edge `L` (speed of light `c`): two polarizations for each triple of strictly positive
integers `n`, whose mode frequency is `c |n| / (2 L)`. -/
noncomputable def cubeModeCount (c L ν : ℝ) : ℕ :=
  2 * Nat.card {n : Fin 3 → ℕ //
    (∀ i, 0 < n i) ∧ c / (2 * L) * Real.sqrt (∑ i, ((n i : ℕ) : ℝ) ^ 2) ≤ ν}

/-- Lattice-point asymptotic in the positive octant: the number of positive integer triples with
`n₁² + n₂² + n₃² ≤ R²`, divided by `R³`, tends to `π / 6` as `R → ∞`. -/
theorem octantLatticeCount_div_cube_tendsto :
    Tendsto (fun R : ℝ => (octantLatticeCount R : ℝ) / R ^ 3) atTop (𝓝 (π / 6)) := by
  sorry

/-- Number of standing-wave modes per unit volume with frequency at most `ν` in a cube of edge `L`
tends to `8 π ν³ / (3 c³)` as `L → ∞`. -/
theorem cubeModeCount_div_volume_tendsto (c ν : ℝ) (hc : 0 < c) (hν : 0 ≤ ν) :
    Tendsto (fun L : ℝ => (cubeModeCount c L ν : ℝ) / L ^ 3) atTop
      (𝓝 (8 * π * ν ^ 3 / (3 * c ^ 3))) := by
  sorry

/-- Mode density `8 π ν² / c³`: the number of standing-wave modes per unit volume with frequency
in `(ν₁, ν₂]` tends, as `L → ∞`, to the integral of `8 π ν² / c³` over `[ν₁, ν₂]`. -/
theorem cubeModeCount_band_div_volume_tendsto (c ν₁ ν₂ : ℝ) (hc : 0 < c) (hν₁ : 0 ≤ ν₁)
    (hν₂ : 0 ≤ ν₂) :
    Tendsto (fun L : ℝ => ((cubeModeCount c L ν₂ : ℝ) - cubeModeCount c L ν₁) / L ^ 3) atTop
      (𝓝 (∫ ν in ν₁..ν₂, 8 * π * ν ^ 2 / c ^ 3)) := by
  sorry

end Coelestis.AMOPhysics
