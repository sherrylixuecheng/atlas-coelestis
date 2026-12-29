import LeanSolid.LinearElasticity.SmallStrain
import Mathlib.Analysis.Convex.Basic

/-!
# EA-61 · Saint–Venant uniqueness modulo infinitesimal rigid motion

For componentwise C² displacements on an open convex subset of three-dimensional
Cartesian space, equality of small strain is equivalent to a difference by a
constant translation and a skew linear map. The statement also includes the empty
domain. Differentiated gradient skew symmetry and commutation kill the Hessian;
convex derivative uniqueness then makes the displacement difference affine.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity

local notation "V₃" => LeanSolid.Math.Vector 3

/-- The classical displacement realizing a small strain on an open convex set is
unique up to an infinitesimal rigid motion. -/
theorem saintVenant_equal_strain_iff_rigid_motion_3d {Ω : Set V₃}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω) (u v : V₃ → V₃)
    (hu : ∀ i, ContDiffOn ℝ 2 (fun x => u x i) Ω)
    (hv : ∀ i, ContDiffOn ℝ 2 (fun x => v x i) Ω) :
    (∀ x ∈ Ω, ∀ i j, strainField u x i j = strainField v x i j) ↔
      ∃ (b : V₃) (W : Matrix (Fin 3) (Fin 3) ℝ),
        (∀ i j, W i j = -W j i) ∧ ∀ x ∈ Ω, u x - v x = b + W.mulVec x := by
  sorry

end Coelestis.Elasticity
