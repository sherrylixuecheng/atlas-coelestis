import CoelestisStatements.Elasticity.SaintVenantDoubleCurlDisplacement3D
import CoelestisStatements.Elasticity.SaintVenantRigidMotion3D

/-!
# EA-61 · Saint–Venant compatibility and displacement on one domain

A displacement whose components are C³ on an open subset of three-dimensional
Cartesian space has small strain with vanishing incompatibility there. On an
open convex domain, this condition characterizes C² symmetric strains arising
from a C³ displacement. Every other realization differs by a translation and
a skew linear map. The necessity uses a globally smooth germ representative
at each interior point. These classical results include the empty domain.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity

local notation "V₃" => LeanSolid.Math.Vector 3

/-- Local necessity, with C³ regularity of the displacement required only on the
open domain where the double-curl identity is evaluated. -/
theorem saintVenant_incompatibility_of_displacement_on_open_3d {Ω : Set V₃}
    (hOpen : IsOpen Ω) (u : V₃ → V₃)
    (hu : ∀ i, ContDiffOn ℝ 3 (fun x => u x i) Ω) :
    ∀ x ∈ Ω, ∀ i j, incompatibility3 (fun a b y => strainField u y a b) i j x = 0 := by
  sorry

/-- Symmetric small strains on an open convex domain are realizable exactly
when their incompatibility vanishes, with the indicated rigid-motion ambiguity. -/
theorem saintVenant_doubleCurl_iff_displacement_mod_rigid_motion_3d {Ω : Set V₃}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω) (ε : Fin 3 → Fin 3 → V₃ → ℝ)
    (hSmooth : ∀ i j, ContDiffOn ℝ 2 (ε i j) Ω)
    (hSymm : ∀ x ∈ Ω, ∀ i j, ε i j x = ε j i x) :
    (∀ x ∈ Ω, ∀ i j, incompatibility3 ε i j x = 0) ↔
      ∃ u : V₃ → V₃, (∀ i, ContDiffOn ℝ 3 (fun x => u x i) Ω) ∧
        (∀ x ∈ Ω, ∀ i j, strainField u x i j = ε i j x) ∧
        ∀ v : V₃ → V₃, (∀ i, ContDiffOn ℝ 3 (fun x => v x i) Ω) →
          (∀ x ∈ Ω, ∀ i j, strainField v x i j = ε i j x) →
          ∃ (b : V₃) (W : Matrix (Fin 3) (Fin 3) ℝ),
            (∀ i j, W i j = -W j i) ∧ ∀ x ∈ Ω, v x - u x = b + W.mulVec x := by
  sorry

end Coelestis.Elasticity
