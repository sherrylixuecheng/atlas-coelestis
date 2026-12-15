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
  let T := orbitalOverlap A B
  have hnonneg := T.singularValues_nonneg k
  refine ⟨hnonneg, ?_⟩
  by_cases hk : k < Module.finrank ℂ B
  · let i : Fin (Module.finrank ℂ B) := ⟨k, hk⟩
    have hσ (hi : T.singularValues i ≠ 0) : ‖T.svdLeft i‖ = 1 := by
      have hs : ‖T.svdLeft i‖ ^ 2 = 1 := by
        rw [@norm_sq_eq_re_inner ℂ, T.inner_svdLeft_svdLeft_full]
        simp [hi]
      nlinarith [norm_nonneg (T.svdLeft i)]
    by_cases hi : T.singularValues i = 0
    · change T.singularValues i ≤ 1
      simp [hi]
    · have h := A.norm_orthogonalProjectionOnto_apply_le (T.svdRight i : H)
      change ‖T (T.svdRight i)‖ ≤ ‖T.svdRight i‖ at h
      rw [T.apply_svdRight, norm_smul, hσ hi, mul_one, T.svdRight.orthonormal.1 i] at h
      change ‖(T.singularValues i : ℂ)‖ ≤ 1 at h
      simpa only [Complex.norm_real, Real.norm_of_nonneg (T.singularValues_nonneg i)] using h
  · rw [T.singularValues_of_finrank_le (Nat.le_of_not_lt hk)]
    norm_num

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
  classical
  let T := orbitalOverlap A B
  let v (j : {j : Fin (Module.finrank ℂ B) // T.singularValues j ≠ 0}) := T.svdLeft j.val
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪T.svdLeft i.val, T.svdLeft j.val⟫_ℂ = _
    rw [T.inner_svdLeft_svdLeft_full]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left ⟨rfl, i.property⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hij (Subtype.ext h.1)), ite_eq_right hij]
  obtain ⟨s, a, hs, ha⟩ := hv.toSubtypeRange.exists_orthonormalBasis_extension
  let pair : {j : Fin (Module.finrank ℂ B) // T.singularValues j ≠ 0} ↪ s :=
    ⟨fun j => ⟨v j, hs (Set.mem_range_self j)⟩,
      fun _ _ h => hv.linearIndependent.injective (congrArg Subtype.val h)⟩
  have haPair (j : {j : Fin (Module.finrank ℂ B) // T.singularValues j ≠ 0}) :
      a (pair j) = T.svdLeft j.val := congrFun ha (pair j)
  refine ⟨s, a, T.svdRight, pair, ?_, ?_⟩
  · intro j hj i
    rw [← A.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change ⟪a i, T (T.svdRight j)⟫_ℂ = _
    rw [T.apply_svdRight, ← haPair ⟨j, hj⟩, inner_smul_right,
      orthonormal_iff_ite.mp a.orthonormal]
    split_ifs <;> simp [T]
  · intro j hj i
    rw [← A.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change ⟪a i, T (T.svdRight j)⟫_ℂ = 0
    rw [T.apply_svdRight_eq_zero_of_singularValues_eq_zero j hj, inner_zero_right]

end Coelestis.MeanField
