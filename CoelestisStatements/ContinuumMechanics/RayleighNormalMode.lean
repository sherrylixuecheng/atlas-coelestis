import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# FL-10 · Rayleigh's inflection point criterion for a classical normal mode

For a finite planar channel, take a real base velocity with continuous curvature
and a twice differentiable complex mode obeying the Rayleigh equation and
homogeneous Dirichlet wall conditions. For a nonreal phase speed, the imaginary
Wronskian derivative is the curvature-weighted squared amplitude times the
imaginary part of the speed. The walls kill its boundary term. FL-38.1 then
forces a zero of the base curvature for a nontrivial mode. This starts from
the Rayleigh equation rather than deriving it from the Euler equations.
-/

namespace Coelestis.ContinuumMechanics

open Set

/-- The Rayleigh equation gives a zero weighted-curvature integral for nonreal
phase speed and a mode vanishing at both channel walls. -/
theorem rayleigh_imaginary_identity_of_normal_mode {a b cr ci k : ℝ}
    (hab : a < b) (hci : ci ≠ 0) (U curv : ℝ → ℝ) (φ ψ χ : ℝ → ℂ)
    (hU : ContinuousOn U (Icc a b)) (hcurv : ContinuousOn curv (Icc a b))
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (ψ x) x)
    (hψ : ∀ x ∈ Icc a b, HasDerivAt ψ (χ x) x)
    (hwallA : φ a = 0) (hwallB : φ b = 0)
    (hmodeEq : ∀ x ∈ Icc a b, χ x =
      (k ^ 2 : ℝ) * φ x + (curv x : ℂ) * φ x / (⟨U x - cr, -ci⟩ : ℂ)) :
    (∫ x in a..b, curv x * (‖φ x‖ ^ 2 / ((U x - cr) ^ 2 + ci ^ 2))) = 0 := by
  sorry

/-- A nontrivial Rayleigh normal mode with nonreal phase speed requires an
interior zero of the base velocity's second derivative. -/
theorem rayleigh_inflection_of_normal_mode {a b cr ci k : ℝ}
    (hab : a < b) (hci : ci ≠ 0) (U U' curv : ℝ → ℝ) (φ ψ χ : ℝ → ℂ)
    (hU : ∀ x ∈ Icc a b, HasDerivAt U (U' x) x)
    (hU' : ∀ x ∈ Icc a b, HasDerivAt U' (curv x) x)
    (hcurv : ContinuousOn curv (Icc a b))
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (ψ x) x)
    (hψ : ∀ x ∈ Icc a b, HasDerivAt ψ (χ x) x)
    (hwallA : φ a = 0) (hwallB : φ b = 0)
    (hmodeEq : ∀ x ∈ Icc a b, χ x =
      (k ^ 2 : ℝ) * φ x + (curv x : ℂ) * φ x / (⟨U x - cr, -ci⟩ : ℂ))
    (hmode : ∃ x ∈ Ioo a b, φ x ≠ 0) :
    ∃ x ∈ Ioo a b, deriv U' x = 0 := by
  sorry

end Coelestis.ContinuumMechanics
