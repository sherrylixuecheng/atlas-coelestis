import Coelestis.SoftMatter.HelfrichClosedAtlas

open Coelestis.SoftMatter

private noncomputable def flat : HelfrichPatch :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => Real.pi/2, fun _ => 0⟩

private def sides : (Fin 2 × Fin 2) ≃ (Unit × Fin 4) where
  toFun := fun z => ((), ⟨z.1.val + 2*z.2.val, by omega⟩)
  invFun := fun z => (⟨z.2.val % 2, by omega⟩, ⟨z.2.val / 2, by omega⟩)
  left_inv := by decide
  right_inv := by decide

example : sides (0,1) = ((),2) ∧ sides (1,1) = ((),3) := by decide

-- One square with opposite sides identified and a single vertex.
example (κ : ℝ) : (∑ _ : Unit, κ * flat.total) = 0 := by
  have hp : flat.Regular := by
    refine ⟨continuous_const, continuous_const, continuous_const, continuous_const,
      continuous_const, fun _ y => hasDerivAt_const y 0, fun x _ => hasDerivAt_const x 0,
      fun _ y => hasDerivAt_const y (Real.pi/2), ?_⟩
    intro x _ y _
    change 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
    constructor <;> linarith [Real.pi_pos]
  have h := helfrich_closed_patch_energy (fun _ : Unit => flat) (fun _ _ => ())
    sides (fun _ => hp) (by
      intro v
      cases v
      simp [Fin.sum_univ_four, HelfrichPatch.corner, flat]
      <;> ring) (by
      intro e t
      have hz (j : Fin 4) (x : ℝ) : flat.turn j x = 0 := by
        fin_cases j <;> simp [flat, HelfrichPatch.turn]
      simp [hz]) κ
  convert h using 1
  norm_num
