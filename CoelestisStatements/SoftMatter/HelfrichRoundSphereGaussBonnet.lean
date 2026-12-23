import GravityInLean.RoundSpacetime
import Mathlib

/-!
# PS-20 · Intrinsic Gaussian curvature integral of a smooth round sphere

In the regular angular chart with radius r>0 the metric is
r² dθ² + r² sin²θ dφ². The curvature is one half of the
intrinsic scalar curvature of this two-dimensional metric. Compute
the angular connection and Ricci tensor using the coordinate
definitions in GravityInLean. Integrating against the round area
density gives 4π. General surfaces and convergence of discrete
curvature measures are outside this calculation.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open GravityInLean MeasureTheory Filter

/-- The diagonal round metric in angular coordinates. -/
noncomputable def helfrichRoundMetricDiag (r : ℝ) (i : Fin 2) (x : Coords 2) : ℝ :=
  if i = 0 then r ^ 2 else r ^ 2 * sin2 (x 0)

/-- The angular connection of the round sphere. -/
noncomputable def helfrichRoundConnection (a b c : Fin 2) (x : Coords 2) : ℝ :=
  if a = 0 ∧ b = 1 ∧ c = 1 then scF (x 0)
  else if a = 1 ∧ ((b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0)) then cotF (x 0)
  else 0

/-- The angular connection calculated from the metric. -/
theorem helfrich_round_christoffel (r : ℝ) (hr : r ≠ 0) (a b c : Fin 2) (x : Coords 2) :
    christoffel (diag (helfrichRoundMetricDiag r))
      (diag fun i y => (helfrichRoundMetricDiag r i y)⁻¹) a b c x =
        helfrichRoundConnection a b c x := by
  sorry

/-- Diagonal Ricci entries in the regular round angular chart. -/
theorem helfrich_round_ricci (x : Coords 2) (hθ : Real.sin (x 0) ≠ 0) :
    ricci helfrichRoundConnection 0 0 x = 1 ∧
      ricci helfrichRoundConnection 1 1 x = Real.sin (x 0) ^ 2 := by
  sorry

/-- Gaussian curvature as half the intrinsic scalar-curvature trace. -/
noncomputable def helfrichRoundGaussian (r : ℝ) (x : Coords 2) : ℝ :=
  (∑ i, (helfrichRoundMetricDiag r i x)⁻¹ * ricci
    (christoffel (diag (helfrichRoundMetricDiag r))
      (diag fun j y => (helfrichRoundMetricDiag r j y)⁻¹)) i i x) / 2

/-- The curvature value at any regular chart point. -/
theorem helfrich_round_gaussian (r : ℝ) (hr : r ≠ 0) (x : Coords 2) (hθ : Real.sin (x 0) ≠ 0) :
    helfrichRoundGaussian r x = (r ^ 2)⁻¹ := by
  sorry

/-- The round-sphere Gaussian term integrates to 4π in its angular area coordinates. -/
theorem helfrich_round_curvature_integral (r : ℝ) (hr : r ≠ 0) :
    (∫ θ in (0 : ℝ)..Real.pi,
      2 * Real.pi * (helfrichRoundGaussian r ![θ, 0] * (r ^ 2 * Real.sin θ))) =
      4 * Real.pi := by
  sorry

end Coelestis.SoftMatter
