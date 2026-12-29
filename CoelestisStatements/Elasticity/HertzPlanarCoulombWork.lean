import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import LiebThirring.Electrostatics.CoulombPositivity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
# EA-22 · Strict Coulomb work of planar pressure differences

For integrable, bounded nonnegative surface pressures on the Euclidean plane, the
Boussinesq inverse-distance kernel defines finite mixed work. Embed the plane isometrically
in the three-dimensional space of the vendored Coulomb energy. Push forward planar density
measures, keeping their reference measure on the plane, and identify their ambient mutual
energy with the planar integral. The diagonal has zero product measure. Positivity of the
ambient signed energy then gives nonnegative planar work, with no sign condition on the
pressure difference. The Gaussian feature representation gives an integral of a squared
transform difference. The planar Gaussian approximate identity separates continuous
integrable densities and gives strict positivity for distinct members of that class.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set Metric Filter Topology Bornology
open scoped ENNReal

namespace Coelestis.Elasticity

/-- The work kernel on pairs of surface points, with the positive compliance omitted. -/
noncomputable def planarCoulombPair (f g : ℂ → ℝ) (z : ℂ × ℂ) : ℝ :=
  f z.1 * g z.2 * ‖z.1 - z.2‖⁻¹

/-- Finite mixed work for an integrable first pressure and an integrable bounded second
pressure. The integrable kernel on the unit disk handles the diagonal singularity. -/
theorem planar_coulomb_pair_integrable {f g : ℂ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfInt : Integrable f) (hgInt : Integrable g)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ y, |g y| ≤ M) :
    Integrable (planarCoulombPair f g) ((volume : Measure ℂ).prod volume) := by
  sorry

/-- Work of the difference between two integrable, bounded nonnegative surface pressures. -/
theorem planar_coulomb_work_nonneg {f g : ℂ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfInt : Integrable f) (hgInt : Integrable g)
    (hfNonneg : ∀ x, 0 ≤ f x) (hgNonneg : ∀ x, 0 ≤ g x)
    {M : ℝ} (hM : 0 ≤ M) (hfBound : ∀ x, f x ≤ M) (hgBound : ∀ x, g x ≤ M) :
    0 ≤ ∫ z, planarCoulombPair (fun x => f x - g x) (fun x => f x - g x) z
      ∂((volume : Measure ℂ).prod volume) := by
  sorry

/-- A continuous integrable density is determined by its integrals against arbitrarily
narrow Gaussians. Here the inverse widths tend to infinity along a cofinal set. -/
theorem planar_gaussian_zero_of_frequently_zero {f : ℂ → ℝ} (hInt : Integrable f)
    (hCont : Continuous f)
    (hZero : ∃ᶠ c : ℝ in atTop, ∀ x : ℂ,
      (∫ y : ℂ, Real.exp (-(c ^ 2) * ‖x - y‖ ^ 2) * f y) = 0) :
    f = 0 := by
  sorry

/-- Strict work for distinct continuous, integrable, bounded, nonnegative planar pressures.
In particular this includes continuous compactly supported pressures on the contact surface. -/
theorem planar_coulomb_work_pos {f g : ℂ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfInt : Integrable f) (hgInt : Integrable g)
    (hfNonneg : ∀ x, 0 ≤ f x) (hgNonneg : ∀ x, 0 ≤ g x)
    {M : ℝ} (hM : 0 ≤ M) (hfBound : ∀ x, f x ≤ M) (hgBound : ∀ x, g x ≤ M)
    (hDifferent : f ≠ g) :
    0 < ∫ z, planarCoulombPair (fun x => f x - g x) (fun x => f x - g x) z
      ∂((volume : Measure ℂ).prod volume) := by
  sorry

end Coelestis.Elasticity
