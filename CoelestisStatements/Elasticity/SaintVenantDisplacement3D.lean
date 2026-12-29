import CoelestisStatements.Elasticity.SaintVenantCompatibility3D
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# EA-61 · Saint–Venant sufficiency in three dimensions

On an open convex subset of LeanSolid's three-dimensional Cartesian
space, let ε be a componentwise C² strain field symmetric on the domain.
Assume the Saint–Venant component identities used in EA-61 hold for all
four index choices. Then some displacement with C³ components on the
domain has small strain equal to ε.

The strain derivatives define closed rotation forms. Integrate these
forms, antisymmetrize their potentials, and integrate the closed rows
obtained by adding the skew rotation to the strain. The domain may be
empty. The theorem concerns the component identities on open convex
sets.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity

/-- A symmetric C² strain satisfying the component compatibility identities
on an open convex domain is the small strain of a C³ displacement. -/
theorem saintVenant_displacement_of_compatibility_3d {Ω : Set (LeanSolid.Math.Vector 3)}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω)
    (ε : Fin 3 → Fin 3 → LeanSolid.Math.Vector 3 → ℝ)
    (hSmooth : ∀ i j, ContDiffOn ℝ 2 (ε i j) Ω)
    (hSymm : ∀ x ∈ Ω, ∀ i j, ε i j x = ε j i x)
    (hCompat : ∀ x ∈ Ω, ∀ i j k l,
      partialDeriv (partialDeriv (ε i j) k) l x +
        partialDeriv (partialDeriv (ε k l) i) j x -
        partialDeriv (partialDeriv (ε i k) j) l x -
        partialDeriv (partialDeriv (ε j l) i) k x = 0) :
    ∃ u : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3,
      (∀ i, ContDiffOn ℝ 3 (fun x => u x i) Ω) ∧
      ∀ x ∈ Ω, ∀ i j, strainField u x i j = ε i j x := by
  sorry

end Coelestis.Elasticity
