import LeanSolid.Plane.Airy.Definitions
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic

/-!
# EA-57 · An Airy potential is unique up to an affine term

Two C² scalar Airy potentials on an open convex planar domain have the same
normal and shear stresses exactly when their difference is affine on that
domain. Equality of stresses forces the difference to have zero Hessian,
so convex derivative uniqueness gives a constant gradient and then an affine
function. Affine terms have zero second derivatives. The empty domain is included.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.Plane.Airy

local notation "V₂" => LeanSolid.Math.Vector 2

/-- The affine functions are exactly the differences between classical Airy
potentials with the same stress on an open convex plane. -/
theorem airy_equal_stress_iff_affine_difference_on_convex {Ω : Set V₂}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω) (φ ψ : V₂ → ℝ)
    (hφ : ContDiffOn ℝ 2 φ Ω) (hψ : ContDiffOn ℝ 2 ψ Ω) :
    (∀ x ∈ Ω, normalStressX φ x = normalStressX ψ x ∧ normalStressY φ x = normalStressY ψ x ∧
      shearStress φ x = shearStress ψ x) ↔
      ∃ (b : ℝ) (a : V₂), ∀ x ∈ Ω, φ x - ψ x = b + a 0 * x 0 + a 1 * x 1 := by
  sorry

end Coelestis.Elasticity
