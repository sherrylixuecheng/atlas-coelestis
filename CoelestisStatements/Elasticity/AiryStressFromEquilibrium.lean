import LeanSolid.Plane.Airy.Definitions
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# EA-57 · Airy stress reconstructed from planar equilibrium

A symmetric C¹ in-plane stress tensor on an open convex subset of the Cartesian
plane with vanishing row divergences has a C³ Airy potential there. First
integrate the two rotated stress rows. Their primitives form a closed 1-form
by stress symmetry, and a second integration gives the potential. The stress
components agree with the existing LeanSolid Airy definitions. The theorem
uses classical local derivatives and includes the empty domain.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.Plane.Airy

local notation "V₂" => LeanSolid.Math.Vector 2

/-- A symmetric stress in body-force-free equilibrium on an open convex plane
is represented by a classical Airy stress function. -/
theorem airy_stress_of_equilibrium_on_convex {Ω : Set V₂}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω) (σ : V₂ → LeanSolid.Math.Tensor 2)
    (hSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => σ x i j) Ω)
    (hSymm : ∀ x ∈ Ω, σ x 0 1 = σ x 1 0)
    (hEquilibrium : ∀ x ∈ Ω, ∀ i,
      partialDeriv (fun y => σ y i 0) 0 x + partialDeriv (fun y => σ y i 1) 1 x = 0) :
    ∃ φ : V₂ → ℝ, ContDiffOn ℝ 3 φ Ω ∧
      ∀ x ∈ Ω, normalStressX φ x = σ x 0 0 ∧ normalStressY φ x = σ x 1 1 ∧
        shearStress φ x = σ x 0 1 := by
  sorry

end Coelestis.Elasticity
