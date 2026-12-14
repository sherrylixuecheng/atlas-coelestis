import Coelestis.Symmetry.PlanarPointGroups

/-!
# SY-01 · Tests for finite planar point groups

The identity group supplies a crystallographic witness. The reflection subgroup gives one
orientation-preserving element and two elements in total.
-/

namespace CoelestisTest.Symmetry

open Coelestis.Symmetry

example :
    Nat.card (planarRotations (⊥ : Subgroup PlanarOrthogonalGroup)) ∈
      ({1, 2, 3, 4, 6} : Set ℕ) :=
  planar_crystallographic_rotation_order _ 1 (fun _ _ _ => Subsingleton.elim _ _)

private noncomputable def reflectionHom : Multiplicative (ZMod 2) →* PlanarOrthogonalGroup :=
  SemidirectProduct.inr

private noncomputable def reflectionGroup : Subgroup PlanarOrthogonalGroup :=
  reflectionHom.range

private theorem reflectionGroup_finite : Finite reflectionGroup :=
  Finite.of_surjective reflectionHom.rangeRestrict reflectionHom.rangeRestrict_surjective

private theorem reflection_rotations_trivial : Nat.card (planarRotations reflectionGroup) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩, inferInstance⟩
  intro a b
  apply Subtype.ext
  apply Subtype.ext
  obtain ⟨i, hi⟩ := a.val.property
  obtain ⟨j, hj⟩ := b.val.property
  have ha : a.val.val.right = 1 := a.property
  have hb : b.val.val.right = 1 := b.property
  have hei : i = 1 := (congrArg SemidirectProduct.right hi).trans ha
  have hej : j = 1 := (congrArg SemidirectProduct.right hj).trans hb
  rw [← hi, ← hj, hei, hej]

example : Nonempty (reflectionGroup ≃* DihedralGroup 1) := by
  letI := reflectionGroup_finite
  have h : planarRotations reflectionGroup ≠ ⊤ := by
    intro htop
    let s : reflectionGroup := ⟨reflectionHom (Multiplicative.ofAdd 1), ⟨_, rfl⟩⟩
    have hs : s ∈ planarRotations reflectionGroup := htop ▸ Subgroup.mem_top s
    have hs' : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := hs
    exact (by decide : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1) hs'
  have hClassified := (planar_point_group_classification reflectionGroup).2.2 h
  change Nonempty (reflectionGroup ≃* DihedralGroup
    (Nat.card (planarRotations reflectionGroup))) at hClassified
  rw [reflection_rotations_trivial] at hClassified
  exact hClassified

end CoelestisTest.Symmetry
