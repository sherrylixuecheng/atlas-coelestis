import ToMathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# MF-13 · Corresponding orbitals

The occupied alpha and beta spatial orbitals span two subspaces of a shared finite-dimensional
complex inner product space. The map from beta to alpha given by orthogonal projection has
matrix entries equal to the mixed spatial overlaps in orthonormal orbital bases. Its singular
values are in [0, 1]. The positive left singular vectors extend to a full alpha basis, so the
result includes unequal occupations and zero singular values.
-/

namespace Coelestis.MeanField

open scoped InnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The alpha-beta overlap operator on the occupied spatial subspaces. -/
noncomputable def orbitalOverlap (A B : Submodule ℂ H) : B →ₗ[ℂ] A :=
  A.orthogonalProjectionOnto.toLinearMap.comp B.subtype

/-- **MF-13.1.** The singular values of the occupied alpha-beta overlap lie in the unit interval. -/
theorem orbitalOverlap_singularValues_mem_Icc (A B : Submodule ℂ H) (k : ℕ) :
    (orbitalOverlap A B).singularValues k ∈ Set.Icc (0 : ℝ) 1 := by
  sorry

/-- **MF-13.2.** The occupied alpha and beta subspaces have orthonormal bases whose mixed
overlap matrix pairs each nonzero singular value with its own alpha orbital. The beta
orbitals with singular value zero have zero overlap with every alpha orbital. -/
theorem exists_correspondingOrbitals (A B : Submodule ℂ H) :
    let T := orbitalOverlap A B
    ∃ (s : Finset A) (a : OrthonormalBasis s ℂ A)
      (b : OrthonormalBasis (Fin (Module.finrank ℂ B)) ℂ B)
      (pair : {j : Fin (Module.finrank ℂ B) // T.singularValues j ≠ 0} ↪ s),
      (∀ (j : Fin (Module.finrank ℂ B)) (hj : T.singularValues j ≠ 0) i,
        ⟪(a i : H), (b j : H)⟫_ℂ =
          if i = pair ⟨j, hj⟩ then (T.singularValues j : ℂ) else 0) ∧
      (∀ j : Fin (Module.finrank ℂ B), T.singularValues j = 0 →
        ∀ i, ⟪(a i : H), (b j : H)⟫_ℂ = 0) := by
  sorry

end Coelestis.MeanField
