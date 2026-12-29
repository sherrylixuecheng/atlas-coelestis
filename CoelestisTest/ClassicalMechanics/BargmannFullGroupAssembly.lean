import Coelestis.ClassicalMechanics.BargmannFullGroupAssembly

/-!
# CM-21 · A three-dimensional Galilean boost and translation

A boost of magnitude two and a spatial translation of magnitude three
along the same coordinate axis produce central coordinate thirty at mass five.
-/

set_option autoImplicit false

open Coelestis.ClassicalMechanics

private noncomputable def boostVelocity : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 2

private noncomputable def shiftVector : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 3

example :
    ∃ c : RealCentralCocycle (GalileanGroup 3), c.value = bargmannCochain 5 ∧
      let b : RealCocycleExtensionElement c := ⟨⟨1, boostVelocity, 0, 0⟩, 0⟩
      let t : RealCocycleExtensionElement c := ⟨GalileanGroup.ofSpaceTranslation shiftVector, 0⟩
      (b * t * b⁻¹ * t⁻¹).central = 30 := by
  obtain ⟨c, hc, _, _⟩ := bargmann_full_group_extension (d := 3) 5
  refine ⟨c, hc, ?_⟩
  have hPair : inner ℝ boostVelocity shiftVector = 6 := by
    norm_num [boostVelocity, shiftVector, EuclideanSpace.inner_single_right]
  have h := bargmann_full_group_boost_translation_commutator c hc boostVelocity shiftVector
  dsimp only at h ⊢
  rw [h]
  change 5 * inner ℝ boostVelocity shiftVector = 30
  rw [hPair] <;> norm_num
