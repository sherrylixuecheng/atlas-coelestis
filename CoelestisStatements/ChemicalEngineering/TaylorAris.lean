import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Circular-tube Taylor–Aris dispersion (CE-12)

A passive scalar with molecular diffusivity `D > 0` is transported in steady, fully developed
laminar Poiseuille flow through a straight circular tube of radius `a > 0`. In squared
normalized radius `s = (r/a)^2`, the normalized cross-sectional averaging measure is `ds`
on `[0, 1]`. The velocity relative to the mean `U` is `U (1 - 2 s)`.

In the long-time reduction, the radial corrector solves the steady cell problem. Its
cross-section average is zero, and the radial flux vanishes at the center and wall.
The effective axial diffusivity is the molecular contribution plus the average of the
velocity fluctuation times the corrector. The proof evaluates this average using a
polynomial antiderivative. The variance-rate result separately assumes the integrated
axial moment balance and relaxation of the shear moment to its steady corrector value.
Deriving that balance or relaxation from the time-dependent transport equation, and proving
convergence of the full concentration profile to the one-dimensional model, are outside scope.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.ChemicalEngineering

/-- Poiseuille velocity relative to the cross-section mean. -/
def taylorArisShear (U s : ℝ) : ℝ := U * (1 - 2 * s)

/-- The zero-mean corrector on the squared normalized radial coordinate. -/
noncomputable def taylorArisCorrector (a D U s : ℝ) : ℝ :=
  -(a ^ 2 * U / (4 * D)) * (s - s ^ 2 / 2 - 1 / 3)

/-- The effective axial diffusivity in the steady cell reduction. -/
noncomputable def taylorArisDispersion (a D U : ℝ) : ℝ :=
  D + ∫ s in (0 : ℝ)..1, taylorArisShear U s * taylorArisCorrector a D U s

/-- The circular Poiseuille corrector solves the radial cell equation with zero radial flux
at the center and wall, and with zero cross-section mean. -/
theorem taylor_aris_cell_problem {a D : ℝ} (ha : 0 < a) (hD : 0 < D) (U : ℝ) :
    (∀ s : ℝ, -(4 * D / a ^ 2) *
      deriv (fun x => x * deriv (taylorArisCorrector a D U) x) s = taylorArisShear U s) ∧
    deriv (taylorArisCorrector a D U) 1 = 0 ∧
    (0 : ℝ) * deriv (taylorArisCorrector a D U) 0 = 0 ∧
    (∫ s in (0 : ℝ)..1, taylorArisCorrector a D U s) = 0 := by
  sorry

/-- In the long-time cell reduction, circular Poiseuille shear adds
`a² U² / (48 D)` to the molecular diffusivity. -/
theorem taylor_aris_dispersion {a D : ℝ} (_ha : 0 < a) (hD : 0 < D) (U : ℝ) :
    taylorArisDispersion a D U = D + a ^ 2 * U ^ 2 / (48 * D) := by
  sorry

/-- The axial variance growth rate tends to twice the effective diffusivity, assuming
the integrated second-moment balance and relaxation of its shear moment. -/
theorem taylor_aris_asymptotic_variance_rate {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    (variance shearMoment : ℝ → ℝ)
    (hBalance : ∀ᶠ t in atTop, HasDerivAt variance (2 * (D + shearMoment t)) t)
    (hRelax : Tendsto shearMoment atTop
      (𝓝 (∫ s in (0 : ℝ)..1, taylorArisShear U s * taylorArisCorrector a D U s))) :
    Tendsto (deriv variance) atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) := by
  sorry

end Coelestis.ChemicalEngineering
