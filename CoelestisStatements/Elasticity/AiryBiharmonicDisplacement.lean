import CoelestisStatements.Elasticity.AiryStressFunction
import CoelestisStatements.Elasticity.PlaneDisplacementFromCompatibility
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# EA-57 · Biharmonic Airy potential and compatible displacement

For a supplied C⁴ Airy potential on an open convex planar domain, constant
compliances `a ≠ 0` and `b` give a compatible small strain exactly when the
potential is biharmonic. A smooth cutoff localizes the global compatibility
identities, and the convex-domain Saint–Venant theorem reconstructs the
displacement with C³ components. The setting is classical pointwise plane
elasticity with a supplied potential and no prescribed boundary data.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.Plane.Airy LeanSolid.LinearElasticity

local notation "V₂" => LeanSolid.Math.Vector 2

/-- Biharmonicity of an Airy potential is equivalent to its compliance strain
being realized by a classical displacement on the open convex domain. -/
theorem airy_biharmonic_iff_compatible_displacement {Ω : Set V₂}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω) (a b : ℝ) (ha : a ≠ 0) (φ : V₂ → ℝ)
    (hφ : ContDiffOn ℝ 4 φ Ω) :
    (∀ x ∈ Ω, airyBilaplacian φ x = 0) ↔
      ∃ u : V₂ → V₂, (∀ i, ContDiffOn ℝ 3 (fun x => u x i) Ω) ∧
        ∀ x ∈ Ω, strainField u x 0 0 = strainXX a b φ x ∧
          strainField u x 1 1 = strainYY a b φ x ∧ strainField u x 0 1 = strainXY a b φ x := by
  sorry

end Coelestis.Elasticity
