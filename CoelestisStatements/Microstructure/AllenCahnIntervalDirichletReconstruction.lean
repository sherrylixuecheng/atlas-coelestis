import PDE.Analysis.Fourier.SineSeries.IntervalData
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# MK-14 · Classical spatial reconstruction from Dirichlet sine coefficients

For continuous right-hand side, take two interval primitives and
adjust by an affine term so the resulting profile vanishes at both
unit-interval endpoints. This gives a twice continuously differentiable
Dirichlet inverse. The verified PDEAtlas twice-integrated sine identity
and Fourier completeness identify any other continuous zero-trace
profile with the same second-derivative sine coefficients.

This is a spatial reconstruction at a fixed time. Its use in the
forced Allen–Cahn evolution still needs a continuous right-hand-side
representative from frozen-source cancellation and a time derivative.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries PDE.Representations
open scoped ENNReal Topology Interval ContDiff

namespace Coelestis.Microstructure

/-- Twice integrate the forcing and remove its affine boundary trace. -/
noncomputable def allenCahnUnitDirichletInverse (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, g z) -
    x * (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..y, g z)

/-- The unit Dirichlet inverse has classical second derivative equal
to its continuous input. -/
theorem allenCahn_unit_dirichlet_inverse_classical (g : ℝ → ℝ) (hg : Continuous g) :
    let w := allenCahnUnitDirichletInverse g
    ContDiff ℝ 2 w ∧ w 0 = 0 ∧ w 1 = 0 ∧ deriv (deriv w) = g := by
  sorry

/-- A continuous zero-trace profile with the sine coefficients of a
continuous second derivative agrees with the classical inverse. -/
theorem allenCahn_unit_dirichlet_reconstruct (u g : ℝ → ℝ)
    (hu : ContinuousOn u (Icc 0 1)) (huZero : u 0 = 0) (huOne : u 1 = 0)
    (hg : Continuous g)
    (hMode : ∀ k : ℤ, ((k : ℝ) * Real.pi) ^ 2 *
        (∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x)) =
      -(∫ x in (0 : ℝ)..1, g x * Real.sin ((k : ℝ) * Real.pi * x))) :
    EqOn u (allenCahnUnitDirichletInverse g) (Icc 0 1) ∧
      ContDiffOn ℝ 2 u (Icc 0 1) ∧ EqOn (deriv (deriv u)) g (Ioo 0 1) := by
  sorry

end Coelestis.Microstructure
