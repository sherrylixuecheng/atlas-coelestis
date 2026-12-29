import CoelestisStatements.Elasticity.FlamantWeakBoundaryPointLoad
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# EA-64 · An explicit plane-strain displacement for the Flamant line load

For a homogeneous isotropic half-plane, take the upper-half-plane angle
centred at the inward normal. The resulting displacement has the classical
logarithmic normal surface trace away from the load. Its actual Cartesian
derivatives give the three native in-plane Flamant stresses under isotropic
plane-strain Hooke's law. The induced stress therefore carries the same
distributional boundary force on compactly supported virtual displacements.
The chosen additive displacement constants fix a gauge.
-/

namespace Coelestis.Elasticity

open MeasureTheory Set Filter
open scoped Topology

/-- Tangential displacement, with its angular term centred at the inward normal. -/
noncomputable def flamantDisplacementX (P μ ν x y : ℝ) : ℝ :=
  P / (2 * Real.pi * μ) * (-(1 - 2 * ν) * Real.arctan (x / y) + x * y / (x ^ 2 + y ^ 2))

/-- Inward normal displacement, with logarithmic reference length one. -/
noncomputable def flamantDisplacementY (P μ ν x y : ℝ) : ℝ :=
  P / (2 * Real.pi * μ) * (-(1 - ν) * Real.log (x ^ 2 + y ^ 2) - x ^ 2 / (x ^ 2 + y ^ 2))

/-- Cartesian Hooke stress (σ_xx, σ_xy, σ_yy) of the explicit
displacement, with zero out-of-plane strain. -/
noncomputable def flamantHookeStress (P μ ν x y : ℝ) : ℝ × ℝ × ℝ :=
  let ex := deriv (fun s => flamantDisplacementX P μ ν s y) x
  let ey := deriv (flamantDisplacementY P μ ν x) y
  let shear := deriv (flamantDisplacementX P μ ν x) y + deriv (fun s => flamantDisplacementY P μ ν s y) x
  let pressure := (2 * μ * ν / (1 - 2 * ν)) * (ex + ey)
  (2 * μ * ex + pressure, μ * shear, 2 * μ * ey + pressure)

/-- Work density of the actual plane-strain Hooke stress against a Cartesian
virtual displacement. -/
noncomputable def flamantHookeWorkDensity (P μ ν : ℝ) (vx vy : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  let s := flamantHookeStress P μ ν p.1 p.2
  s.1 * fderiv ℝ vx p (1, 0) + s.2.1 * fderiv ℝ vx p (0, 1) +
    (s.2.1 * fderiv ℝ vy p (1, 0) + s.2.2 * fderiv ℝ vy p (0, 1))

/-- The actual Hooke stress of the displacement is the native Flamant stress
at every point in the open half-plane. -/
theorem flamant_displacement_hooke_stress (P μ ν x y : ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hy : 0 < y) :
    flamantHookeStress P μ ν x y =
      (flamantSigmaXX P x y, flamantSigmaXY P x y, flamantSigmaYY P x y) := by
  sorry

/-- The actual generated Hooke stress has the same absolutely integrable
work and distributional boundary force. -/
theorem flamant_displacement_weak_boundary_load (P μ ν : ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (vx vy : ℝ × ℝ → ℝ)
    (hCx : ContDiff ℝ 1 vx) (hCy : ContDiff ℝ 1 vy)
    (hSx : HasCompactSupport vx) (hSy : HasCompactSupport vy) :
    IntegrableOn (flamantHookeWorkDensity P μ ν vx vy) (univ ×ˢ Ioi (0 : ℝ)) volume ∧
      (∫ p in univ ×ˢ Ioi (0 : ℝ), flamantHookeWorkDensity P μ ν vx vy p) = P * vy (0, 0) := by
  sorry

/-- Away from the load, the inward normal surface displacement has the
logarithmic half-plane compliance. -/
theorem flamant_displacement_normal_surface_trace (P μ ν x : ℝ) (hx : x ≠ 0) :
    Tendsto (flamantDisplacementY P μ ν x) (𝓝[>] (0 : ℝ))
      (𝓝 (P / (2 * Real.pi * μ) * (-(1 - ν) * Real.log (x ^ 2) - 1))) := by
  sorry

end Coelestis.Elasticity
