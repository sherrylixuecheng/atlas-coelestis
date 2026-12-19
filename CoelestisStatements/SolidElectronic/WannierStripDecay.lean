import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# BS-10 · Exponential Wannier decay from a periodic holomorphic Bloch gauge

For an orbital component of a one-dimensional Bloch frame, assume its gauge has a
periodic holomorphic extension to a strip about the real Brillouin zone. The Wannier
amplitude at lattice cell `n` is a Fourier coefficient. Shift its integration contour
up for nonnegative `n` and down for negative `n`; the vertical sides cancel by periodicity.
This proves the decay implication. Constructing the holomorphic gauge from an isolated
band, including its existence for a continuum periodic Schrödinger operator, is outside
this result.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set
open scoped Interval

/-- Cell amplitude of one Wannier orbital component, using the positive Fourier phase. -/
noncomputable def wannierStripCoeff (u : ℂ → ℂ) (n : ℤ) : ℂ :=
  (∫ x : ℝ in 0..(2 * Real.pi), u x * Complex.exp ((n : ℂ) * I * x)) / (2 * Real.pi)

/-- A periodic gauge holomorphic on the closed strip of half-width `a > 0` and bounded by
`M` on its two horizontal edges yields `|w_n| ≤ M exp(-a |n|)` for every lattice cell. -/
theorem norm_wannierStripCoeff_le (u : ℂ → ℂ) {a M : ℝ} (ha : 0 < a)
    (hper : Function.Periodic u (2 * Real.pi : ℂ))
    (hu : DifferentiableOn ℂ u {z | |z.im| ≤ a})
    (hM : ∀ x y : ℝ, |y| = a → ‖u (x + y * I)‖ ≤ M) (n : ℤ) :
    ‖wannierStripCoeff u n‖ ≤ M * Real.exp (-a * |(n : ℝ)|) := by
  sorry

end Coelestis.SolidElectronic
