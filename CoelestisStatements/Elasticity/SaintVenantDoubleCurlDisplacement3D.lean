import CoelestisStatements.Elasticity.SaintVenantDisplacement3D

/-!
# EA-61 · Double-curl Saint–Venant sufficiency in three dimensions

For a symmetric componentwise C² small strain on an open domain,
the vanishing of the existing double Levi-Civita incompatibility tensor
is equivalent to the full component identities. The contraction uses
the existing orientation e_ikl e_jmn ∂_m ∂_k ε_ln. Each contraction is
an oriented four-term residual, and the two pair antisymmetries and
repeated-index zeros recover all component choices.

On an open convex domain, the checked component reconstruction then
gives a C³ displacement with that strain. Symmetry is required on the
domain. The result uses classical pointwise derivatives.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity

/-- For symmetric C² strains, zero double curl is equivalent to the
three-dimensional Saint–Venant component identities on an open domain. -/
theorem saintVenant_doubleCurl_iff_components_3d {Ω : Set (LeanSolid.Math.Vector 3)}
    (hOpen : IsOpen Ω) (ε : Fin 3 → Fin 3 → LeanSolid.Math.Vector 3 → ℝ)
    (hSmooth : ∀ i j, ContDiffOn ℝ 2 (ε i j) Ω)
    (hSymm : ∀ x ∈ Ω, ∀ i j, ε i j x = ε j i x) :
    (∀ x ∈ Ω, ∀ i j, incompatibility3 ε i j x = 0) ↔
      ∀ x ∈ Ω, ∀ i j k l,
        partialDeriv (partialDeriv (ε i j) k) l x +
          partialDeriv (partialDeriv (ε k l) i) j x -
          partialDeriv (partialDeriv (ε i k) j) l x -
          partialDeriv (partialDeriv (ε j l) i) k x = 0 := by
  sorry

/-- On an open convex domain, a symmetric C² small strain with zero double
curl is the strain of a componentwise C³ displacement. -/
theorem saintVenant_displacement_of_doubleCurl_3d {Ω : Set (LeanSolid.Math.Vector 3)}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω)
    (ε : Fin 3 → Fin 3 → LeanSolid.Math.Vector 3 → ℝ)
    (hSmooth : ∀ i j, ContDiffOn ℝ 2 (ε i j) Ω)
    (hSymm : ∀ x ∈ Ω, ∀ i j, ε i j x = ε j i x)
    (hCurl : ∀ x ∈ Ω, ∀ i j, incompatibility3 ε i j x = 0) :
    ∃ u : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3,
      (∀ i, ContDiffOn ℝ 3 (fun x => u x i) Ω) ∧
      ∀ x ∈ Ω, ∀ i j, strainField u x i j = ε i j x := by
  sorry

end Coelestis.Elasticity
