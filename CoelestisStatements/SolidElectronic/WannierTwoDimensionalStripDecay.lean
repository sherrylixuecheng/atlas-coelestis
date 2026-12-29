import CoelestisStatements.SolidElectronic.WannierStripDecay
import Mathlib.MeasureTheory.Integral.Prod

/-!
# BS-15 · Two-dimensional Wannier decay from separate analytic strips

For one scalar component of a two-dimensional Bloch frame, assume joint
continuity on the real zone and a periodic holomorphic extension in
each coordinate while the other stays real. Both strips have half-width
`a > 0`, with a common bound on their horizontal edges. First shift the
one-dimensional Fourier integral of either coordinate. Fubini identifies
the two integration orders, giving both directional estimates for the
same coefficient. The bound with the larger absolute lattice index
implies exponential decay in the sum of the absolute indices at rate
`a/2`.

The separate hypotheses do not require a joint complex extension.
Constructing a Bloch frame from vanishing Chern numbers and deriving
these strip assumptions from a periodic Hamiltonian are separate steps.
For the localization setting, see Brouder et al., Phys. Rev. Lett. 98,
046402 (2007), arXiv:cond-mat/0606726.
-/

set_option autoImplicit false

open Complex MeasureTheory Set

namespace Coelestis.SolidElectronic

/-- Two angular-period Fourier transforms, first in the first coordinate. -/
noncomputable def wannierTwoDimensionalCoeff (U : ℂ → ℂ → ℂ) (m n : ℤ) : ℂ :=
  wannierStripCoeff (fun y => wannierStripCoeff (fun x => U x y) m) n

theorem wannier_two_dimensional_coeff_swap (U : ℂ → ℂ → ℂ)
    (hU : Continuous (fun p : ℝ × ℝ => U p.1 p.2)) (m n : ℤ) :
    wannierTwoDimensionalCoeff U m n = wannierTwoDimensionalCoeff (fun x y => U y x) n m := by
  sorry

theorem wannier_two_dimensional_strip_decay (U : ℂ → ℂ → ℂ) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M)
    (hU : Continuous (fun p : ℝ × ℝ => U p.1 p.2))
    (hpx : ∀ y : ℝ, Function.Periodic (fun z => U z y) (2 * Real.pi : ℂ))
    (hpy : ∀ x : ℝ, Function.Periodic (fun z => U x z) (2 * Real.pi : ℂ))
    (hax : ∀ y : ℝ, DifferentiableOn ℂ (fun z => U z y) {z | |z.im| ≤ a})
    (hay : ∀ x : ℝ, DifferentiableOn ℂ (fun z => U x z) {z | |z.im| ≤ a})
    (hbx : ∀ x y s : ℝ, |s| = a → ‖U (x + s * I) y‖ ≤ M)
    (hby : ∀ x y s : ℝ, |s| = a → ‖U x (y + s * I)‖ ≤ M) (m n : ℤ) :
    ‖wannierTwoDimensionalCoeff U m n‖ ≤ M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
  sorry

end Coelestis.SolidElectronic
