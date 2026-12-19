import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# EC-27 · Bjerrum cutoff from the radial Boltzmann weight

For an oppositely charged pair with dimensionless Coulomb potential
`−L/r`, `L>0`, the unnormalised radial density in three dimensions is
`r² exp(L/r)` up to a positive constant. Its derivative has the sign of
`2r−L`, implying a unique minimum at `L/2`. This is the pair-model
cutoff criterion. The overall electrolyte density and association
thermodynamics are outside the radial model.
-/
namespace Coelestis.Electrochemistry

open Real Set

/-- Boltzmann-weighted density of radial shells, omitting the constant factor. -/
noncomputable def bjerrumRadialWeight (L r : ℝ) : ℝ :=
  r ^ 2 * exp (L / r)

/-- Differentiation isolates the sign of the radial slope. -/
theorem bjerrumRadialWeight_hasDerivAt (L : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (bjerrumRadialWeight L) (exp (L / r) * (2 * r - L)) r := by
  sorry

/-- The three-dimensional radial weight has a strict global minimum at
the Bjerrum cutoff on positive radii. -/
theorem bjerrum_cutoff_strict_min {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (h : r ≠ L / 2) :
    bjerrumRadialWeight L (L / 2) < bjerrumRadialWeight L r := by
  sorry

end Coelestis.Electrochemistry
