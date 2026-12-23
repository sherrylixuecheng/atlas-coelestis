import LeanSolid.LinearElasticity.Kinematics
import LeanSolid.LinearElasticity.SmallStrain
import LeanSolid.Math.Calculus.Theorems
import LeanSolid.Plane.Airy.Definitions
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Plane strain compatibility is sufficient for a displacement field on a convex domain (statement)

**Theory.** In plane linear elasticity, a field of small strains `ε_xx, ε_yy, ε_xy` is the
symmetrised gradient of a displacement `u = (u_x, u_y)`,
`ε_xx = ∂_x u_x`, `ε_yy = ∂_y u_y`, `ε_xy = ½ (∂_y u_x + ∂_x u_y)`,
exactly when it satisfies the Saint-Venant compatibility condition
`∂²ε_xx/∂y² + ∂²ε_yy/∂x² − 2 ∂²ε_xy/∂x∂y = 0`. Necessity for `C³` displacements of the whole
plane is LeanSolid's `planeCompatibility_of_displacement`; this file proves sufficiency.

**Setting and assumptions** (explicit hypotheses):
* Coordinates `LeanSolid.Math.Vector 2 = Fin 2 → ℝ`, index `0` for `x` and `1` for `y`; partial
  derivatives are LeanSolid's `partialDeriv`, the residual is LeanSolid's `compatibility` (the
  one used by EA-57) and the small strain is LeanSolid's `strainField` (tensor shear strain).
* The domain `Ω` is **open and convex** (`hOpen`, `hConvex`). This is narrower than the classical
  simply connected domain: a convex set is simply connected, not conversely.
* Each strain component is `C²` on `Ω` (`hSmoothXX`, `hSmoothYY`, `hSmoothXY`) and the
  compatibility residual vanishes at every point of `Ω` (`hCompat`).

Conclusion: there is a displacement whose two components are `C³` on `Ω` and whose small strain
equals the given field at every point of `Ω` (the component `ε_yx` then agrees by symmetry of
`strainField`). On the whole plane this combines with the LeanSolid direction into an equivalence:
a `C²` strain field on `ℝ²` is compatible iff it is the strain of a `C³` displacement.

Version: two dimensions, open convex domain, classical (pointwise) derivatives.

Proof sketch: the rotation `w = ½ (∂_y u_x − ∂_x u_y)` must satisfy
`∂_x w = ∂_y ε_xx − ∂_x ε_xy` and `∂_y w = ∂_y ε_xy − ∂_x ε_yy`; this 1-form is closed exactly by
compatibility (with symmetry of the mixed partials of `ε_xy`). Mathlib's Poincaré lemma for closed
1-forms on open convex sets (`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`) gives `w`.
The 1-forms `(ε_xx, ε_xy + w)` and `(ε_xy − w, ε_yy)` are then closed, and the same lemma gives
`u_x` and `u_y`. Regularity: a primitive of a `C^k` 1-form on an open set is `C^(k+1)`.

Not covered: simply connected but non-convex domains (and star-shaped ones); multiply connected
domains, the Michell/Cesàro conditions and dislocation-type multivalued displacements; uniqueness
of the displacement up to an infinitesimal rigid motion; the converse that every equilibrated
stress field comes from an Airy function (also listed in EA-57); the three-dimensional converse
(EA-61); weak or Sobolev strains.

Catalogue id: EA-65 (extension of EA-57). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.Plane.Airy LeanSolid.LinearElasticity

/-- **Sufficiency of plane compatibility.** On an open convex subset `Ω` of the plane, a `C²`
field of small strains satisfying the Saint-Venant compatibility condition at every point is the
small strain of a displacement whose components are `C³` on `Ω`. -/
theorem plane_displacement_of_compatibility {Ω : Set (LeanSolid.Math.Vector 2)}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω)
    (exx eyy exy : LeanSolid.Math.Vector 2 → ℝ)
    (hSmoothXX : ContDiffOn ℝ 2 exx Ω) (hSmoothYY : ContDiffOn ℝ 2 eyy Ω)
    (hSmoothXY : ContDiffOn ℝ 2 exy Ω)
    (hCompat : ∀ x ∈ Ω, compatibility exx eyy exy x = 0) :
    ∃ u : LeanSolid.Math.Vector 2 → LeanSolid.Math.Vector 2,
      (∀ i, ContDiffOn ℝ 3 (fun x => u x i) Ω) ∧
      ∀ x ∈ Ω, strainField u x 0 0 = exx x ∧ strainField u x 1 1 = eyy x ∧
        strainField u x 0 1 = exy x := by
  sorry

/-- **Equivalence on the whole plane.** A `C²` strain field on `ℝ²` satisfies the Saint-Venant
compatibility condition everywhere iff it is the small strain of a displacement with `C³`
components (sufficiency from `plane_displacement_of_compatibility` on `Set.univ`, necessity from
LeanSolid's `planeCompatibility_of_displacement`). -/
theorem plane_compatible_iff_exists_displacement (exx eyy exy : LeanSolid.Math.Vector 2 → ℝ)
    (hSmoothXX : ContDiff ℝ 2 exx) (hSmoothYY : ContDiff ℝ 2 eyy)
    (hSmoothXY : ContDiff ℝ 2 exy) :
    (∀ x, compatibility exx eyy exy x = 0) ↔
      ∃ u : LeanSolid.Math.Vector 2 → LeanSolid.Math.Vector 2,
        (∀ i, ContDiff ℝ 3 (fun x => u x i)) ∧
        ∀ x, strainField u x 0 0 = exx x ∧ strainField u x 1 1 = eyy x ∧
          strainField u x 0 1 = exy x := by
  sorry

end Coelestis.Elasticity
