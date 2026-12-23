import Coelestis.MeanField.CorrespondingOrbitals

/-! Checks for identical occupied spaces and zero-rank overlap in MF-13. Both theorems are
applied to the one-dimensional space `ℂ`: its overlap singular value lies in `[0, 1]`, and the
corresponding-orbital theorem supplies an orthonormal beta basis. -/

set_option autoImplicit false

namespace CoelestisTest.MeanField

open Coelestis.MeanField

private def occupied : Submodule ℂ ℂ := ⊤

private def occupiedOrbital : occupied := ⟨1, Submodule.mem_top⟩

example : ‖occupiedOrbital‖ = 1 ∧
    orbitalOverlap occupied occupied occupiedOrbital = occupiedOrbital := by
  constructor
  · change ‖(1 : ℂ)‖ = 1
    exact norm_one
  · exact occupied.orthogonalProjectionOnto_mem_subspace_eq_self occupiedOrbital

example : (orbitalOverlap ⊥ occupied).singularValues 0 = 0 := by
  have h : orbitalOverlap ⊥ occupied = 0 := by
    simp [orbitalOverlap, Submodule.orthogonalProjectionOnto_bot]
  simp [h]

-- MF-13.1 applied to identical occupied spaces.
example : 0 ≤ (orbitalOverlap occupied occupied).singularValues 0 ∧
    (orbitalOverlap occupied occupied).singularValues 0 ≤ 1 :=
  orbitalOverlap_singularValues_mem_Icc occupied occupied 0

-- The corresponding-orbital theorem applied to identical occupied spaces.
example : Nonempty (OrthonormalBasis (Fin (Module.finrank ℂ occupied)) ℂ occupied) := by
  obtain ⟨-, -, b, -, -, -⟩ := exists_correspondingOrbitals occupied occupied
  exact ⟨b⟩


/-! Partially overlapping one-orbital spaces in `ℂ²`: `A = span{e₀}` and
`B = span{w}` with `w = (3/5) e₀ + (4/5) e₁`, at angle `arccos (3/5)`. -/

private noncomputable def e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

private noncomputable def wv : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 0 (3 / 5) + EuclideanSpace.single 1 (4 / 5)

/-- Known answer: the overlap map sends the beta orbital `w` to `(3/5) e₀`, the cosine of the
angle between the two spaces. -/
example : ((orbitalOverlap (ℂ ∙ e0) (ℂ ∙ wv) ⟨wv, Submodule.mem_span_singleton_self wv⟩ :
      ℂ ∙ e0) : EuclideanSpace ℂ (Fin 2)) = (3 / 5 : ℂ) • e0 := by
  change (ℂ ∙ e0).starProjection wv = _
  rw [Submodule.starProjection_unit_singleton ℂ (by simp [e0])]
  congr 1
  simp [e0, wv, inner_add_right, EuclideanSpace.inner_single_left]

-- MF-13.1 and the corresponding-orbital theorem for the partially overlapping pair.
example : (orbitalOverlap (ℂ ∙ e0) (ℂ ∙ wv)).singularValues 0 ∈ Set.Icc (0 : ℝ) 1 :=
  orbitalOverlap_singularValues_mem_Icc _ _ 0

example : Nonempty (OrthonormalBasis (Fin (Module.finrank ℂ (ℂ ∙ wv))) ℂ (ℂ ∙ wv)) := by
  obtain ⟨-, -, b, -, -, -⟩ := exists_correspondingOrbitals (ℂ ∙ e0) (ℂ ∙ wv)
  exact ⟨b⟩

end CoelestisTest.MeanField
