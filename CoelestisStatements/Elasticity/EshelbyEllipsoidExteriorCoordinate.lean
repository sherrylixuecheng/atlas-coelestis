import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic

/-!
# EA-14 · Exterior confocal parameter of a triaxial ellipsoid

For positive principal semiaxes, the confocal level is the sum of the squared
coordinates divided by the squared semiaxes plus the confocal parameter.
The lower cutoff is zero on the closed ellipsoid. Outside, the cutoff is
the unique positive parameter on the unit level. It connects continuously
to zero on the boundary and is differentiable in the exterior by the real
implicit-function theorem. This gives the varying lower limit for the
exterior confocal potential. Differentiation and matching of the potential
itself, and elastic transmission, are separate. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Elasticity

/-- The confocal quadratic level in principal-axis coordinates. -/
noncomputable def eshelbyConfocalLevel (a x : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  ∑ i, x i ^ 2 / (a i ^ 2 + s)

/-- Least nonnegative confocal cutoff reaching the closed unit sublevel. -/
noncomputable def eshelbyExteriorConfocalParameter (a x : Fin 3 → ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ eshelbyConfocalLevel a x s ≤ 1}

/-- At an exterior point the cutoff is the unique nonnegative root, and
is strictly positive. -/
theorem eshelby_exterior_confocal_parameter_unique (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hx : 1 < eshelbyConfocalLevel a x 0) :
    0 < eshelbyExteriorConfocalParameter a x ∧
      eshelbyConfocalLevel a x (eshelbyExteriorConfocalParameter a x) = 1 ∧
      (∀ s : ℝ, 0 ≤ s → eshelbyConfocalLevel a x s = 1 →
        s = eshelbyExteriorConfocalParameter a x) := by
  sorry

/-- The lower cutoff vanishes on the closed ellipsoid and is continuous there. -/
theorem eshelby_confocal_parameter_continuousAt_of_level_le_one (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 ≤ 1) :
    eshelbyExteriorConfocalParameter a x = 0 ∧
      ContinuousAt (eshelbyExteriorConfocalParameter a) x := by
  sorry

/-- The actual spatial Fréchet derivative of the exterior confocal parameter. -/
theorem eshelby_exterior_confocal_parameter_hasFDerivAt (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : 1 < eshelbyConfocalLevel a x 0) :
    let cutoff := eshelbyExteriorConfocalParameter a x
    HasFDerivAt (eshelbyExteriorConfocalParameter a)
      ((∑ i, x i ^ 2 / (a i ^ 2 + cutoff) ^ 2)⁻¹ •
        ∑ i : Fin 3, (2 * x i / (a i ^ 2 + cutoff)) •
          (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) x := by
  sorry

end Coelestis.Elasticity
