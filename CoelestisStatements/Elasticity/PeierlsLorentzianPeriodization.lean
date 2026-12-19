import CoelestisStatements.Elasticity.PeierlsLorentzianFourier
import Mathlib

/-!
# EA-10 · Poisson summation for the sampled Lorentzian core

Normalize distance by the lattice spacing, so w is the positive
core-width to lattice-spacing ratio. The Lorentzian density decays
quadratically and its reciprocal-space values are exactly geometric.
Mathlib's Poisson summation theorem identifies the actual lattice sum
with its exponential Fourier harmonics for every lattice offset.
The microscopic identification of the misfit energy with this core
density is a separate physical step.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open Asymptotics Filter TopologicalSpace
open scoped FourierTransform

/-- The periodized core is the Fourier series with exponential reciprocal coefficients. -/
theorem pn_lorentzian_periodization (w : ℝ) (hw : 0 < w) (x : ℝ) :
    (∑' n : ℤ, pnLorentzianSlope w (x + n)) =
      ∑' n : ℤ, (Real.exp (-(2 * Real.pi * w) * |(n : ℝ)|) : ℂ) *
        AddCircle.fourier n (x : UnitAddCircle) := by
  sorry

end Coelestis.Elasticity
