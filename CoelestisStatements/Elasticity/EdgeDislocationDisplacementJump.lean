import Mathlib

/-!
# EA-20 · Displacement traces across the Volterra cut

On the negative horizontal semi-axis the polar angle is represented by
arctan(y/x) plus π above the cut and minus π below. With the classical
isotropic plane-strain edge displacement on this chart, the longitudinal
traces are ±b/2 and the transverse displacement is continuous. Thus the
displacement jump is exactly the directed Burgers vector. The starting
displacement formula is supplied by the plane-strain model; deriving its
stress tensor from Hooke's law is separate.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open Filter
open scoped Topology

/-- Horizontal component of edge displacement in the negative-x chart. -/
noncomputable def edgeDisplacementX (b ν x y : ℝ) : ℝ :=
  b / (2 * Real.pi) * (Real.arctan (y / x) + (if 0 ≤ y then Real.pi else -Real.pi) +
    x * y / (2 * (1 - ν) * (x ^ 2 + y ^ 2)))

/-- Vertical component of the same displacement. -/
noncomputable def edgeDisplacementY (b ν x y : ℝ) : ℝ :=
  -b / (2 * Real.pi) * ((1 - 2 * ν) / (4 * (1 - ν)) * Real.log (x ^ 2 + y ^ 2) +
    (x ^ 2 - y ^ 2) / (4 * (1 - ν) * (x ^ 2 + y ^ 2)))

/-- The upper trace minus the lower trace equals (b,0). -/
theorem edge_displacement_burgers_jump (b ν x : ℝ) (hx : x < 0) (hν : ν < 1) :
    Tendsto (edgeDisplacementX b ν x) (𝓝[>] 0) (𝓝 (b / 2)) ∧
      Tendsto (edgeDisplacementX b ν x) (𝓝[<] 0) (𝓝 (-b / 2)) ∧
      ContinuousAt (edgeDisplacementY b ν x) 0 := by
  sorry

end Coelestis.Elasticity
